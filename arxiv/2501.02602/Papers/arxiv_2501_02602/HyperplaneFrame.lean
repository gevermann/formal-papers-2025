module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.ProbabilisticFrame
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Hyperplane Wasserstein Characterizations, Frame Matrices, and Projection Identities

Orthogonal-projection and hyperplane $p$-Wasserstein theory of probabilistic $p$-frames, frame
matrices, frame ellipsoids, eigen-decompositions, and Pythagorean identities on $\mathbb{R}^n$.

## Main declarations

- **Orthogonal projections**: `orthoProjCompl`, `orthoProjSpan`, `orthoProjCompl_add_orthoProjSpan`,
  `orthoProjCompl_apply_of_norm_eq_one`, `orthoProjSpan_apply_of_norm_eq_one`,
  `norm_sub_orthoProjCompl_of_norm_eq_one`, `norm_orthoProjSpan_of_norm_eq_one`,
  `orthoProjCompl_mem_orthogonal`, `abs_inner_le_norm_sub_of_mem_orthogonal`.
- **Probabilistic $p$-frames**: `HasProbPFrameBounds`, `IsProbPFrame`, `IsTightProbPFrame`,
  `IsParsevalProbPFrame`, `integrable_abs_inner_rpow`, `continuous_integral_abs_inner_rpow`,
  `hasProbPFrameBounds_two_iff`, `isProbPFrame_two_iff`, `isTightProbPFrame_two_iff`,
  `isParsevalProbPFrame_two_iff`.
- **Frame matrix & ellipsoid**: `probFrameMatrix`, `toEuclideanLin_probFrameMatrix`,
  `posSemidef_probFrameMatrix`, `isHermitian_probFrameMatrix`, `transpose_probFrameMatrix`,
  `dotProduct_probFrameMatrix_mulVec`, `probFrameMatrix_eq_secondMomentMatrix`,
  `trace_probFrameMatrix_eq_integral_norm_sq`, `probFrameMatrix_map_toEuclideanLin`,
  `posDef_probFrameMatrix_iff`, `frameEllipsoid`.
- **Hyperplane Wasserstein distance & characterizations**: `hyperplaneProbMeasures`,
  `map_orthoProjCompl_mem_hyperplaneProbMeasures`, `wassersteinEDist_orthoProjCompl_toReal_rpow`,
  `wassersteinEDist_orthoProjCompl_toReal`, `iInf_hyperplaneProbMeasures_wassersteinEDist`,
  `wassersteinEDist_orthoProjCompl_toReal_eq_sInf`,
  `isProbPFrame_iff_forall_sphere_wasserstein_pos`,
  `isTightProbPFrame_rpow_iff_forall_sphere_wasserstein_eq`,
  `exists_isTightProbPFrame_iff_exists_forall_sphere_wasserstein_eq`,
  `isParsevalProbPFrame_iff_forall_sphere_wasserstein_eq_one`.
- **Quadratic form, eigen-decomposition & Pythagoras**:
  `wasserstein_two_orthoProjCompl_sq_eq_quadForm`,
  `sum_orthonormalBasis_wasserstein_two_orthoProjCompl_sq_eq_trace`,
  `wasserstein_two_orthoProjCompl_sq_eq_sum_eigenbasis`,
  `sum_eigenbasis_inv_wasserstein_smul_eq_one`,
  `wassersteinEDist_orthoProjCompl_eq_orthoProjSpan_dirac_zero`,
  `wasserstein_two_dirac_zero_sq_eq_add_orthoProjSpan`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `113–448`, `667–677`):
- `117–123`: `HasProbPFrameBounds`, `IsProbPFrame`, `IsTightProbPFrame`, `IsParsevalProbPFrame`.
- `130–134`, `425–443` (`\label{Was_Hyperplane_Frame}`, `\label{p-dist-identity}`):
  `hyperplaneProbMeasures`, `wassersteinEDist_orthoProjCompl_toReal`,
  `iInf_hyperplaneProbMeasures_wassersteinEDist`, `wassersteinEDist_orthoProjCompl_toReal_eq_sInf`.
- `136–139`, `444–448` (`\label{Was_frame_formulation}`):
  `isProbPFrame_iff_forall_sphere_wasserstein_pos`,
  `isTightProbPFrame_rpow_iff_forall_sphere_wasserstein_eq`,
  `exists_isTightProbPFrame_iff_exists_forall_sphere_wasserstein_eq`,
  `isParsevalProbPFrame_iff_forall_sphere_wasserstein_eq_one`.
- `144–154`, `391–401`, `669–677` (`\label{int:Wasserstein_Frame}`, `\label{fop-transform}`):
  `probFrameMatrix`, `posDef_probFrameMatrix_iff`, `probFrameMatrix_map_toEuclideanLin`,
  `frameEllipsoid`, `wasserstein_two_orthoProjCompl_sq_eq_quadForm`,
  `sum_orthonormalBasis_wasserstein_two_orthoProjCompl_sq_eq_trace`.
- `266–272` (`\label{decomposition}`): `wasserstein_two_orthoProjCompl_sq_eq_sum_eigenbasis`,
  `sum_eigenbasis_inv_wasserstein_smul_eq_one`.
- `315–335` (`\label{delta-wasser}`): `wassersteinEDist_orthoProjCompl_eq_orthoProjSpan_dirac_zero`,
  `wasserstein_two_dirac_zero_sq_eq_add_orthoProjSpan`.

-/

@[expose] public section

noncomputable section

open Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Orthogonal projections onto a line and its orthogonal hyperplane -/

section OrthoProj
variable {n : ℕ}

/-- Orthogonal projection $\pi_{x^\perp}$ from `EuclideanSpace ℝ (Fin n)` onto `(ℝ ∙ x)ᗮ`. -/
def orthoProjCompl (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ x)ᗮ.starProjection

/-- Definitional equation for `MeasureTheory.orthoProjCompl`. -/
theorem orthoProjCompl_def (x : EuclideanSpace ℝ (Fin n)) :
    orthoProjCompl x = (ℝ ∙ x)ᗮ.starProjection := rfl

/-- Orthogonal projection $\pi_x$ from `EuclideanSpace ℝ (Fin n)` onto `ℝ ∙ x`. -/
def orthoProjSpan (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ x).starProjection

/-- Definitional equation for `MeasureTheory.orthoProjSpan`. -/
theorem orthoProjSpan_def (x : EuclideanSpace ℝ (Fin n)) :
    orthoProjSpan x = (ℝ ∙ x).starProjection := rfl

/-- Orthogonal decomposition `orthoProjCompl x v + orthoProjSpan x v = v`. -/
@[simp, grind =] theorem orthoProjCompl_add_orthoProjSpan (x v : EuclideanSpace ℝ (Fin n)) :
    orthoProjCompl x v + orthoProjSpan x v = v := by
  rw [add_comm, orthoProjSpan_def, orthoProjCompl_def]
  exact Submodule.starProjection_add_starProjection_orthogonal v

/-- For a unit vector `x`, `orthoProjSpan x v = ⟪x, v⟫_ℝ • x`. -/
theorem orthoProjSpan_apply_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : orthoProjSpan x v = ⟪x, v⟫_ℝ • x := by
  rw [orthoProjSpan_def, Submodule.starProjection_unit_singleton _ hx]

/-- For a unit vector `x`, `orthoProjCompl x v = v - ⟪x, v⟫_ℝ • x`. -/
theorem orthoProjCompl_apply_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : orthoProjCompl x v = v - ⟪x, v⟫_ℝ • x := by
  rw [eq_sub_iff_add_eq, ← orthoProjSpan_apply_of_norm_eq_one hx]
  exact orthoProjCompl_add_orthoProjSpan x v

/-- For a unit vector `x`, `‖v - orthoProjCompl x v‖ = |⟪x, v⟫_ℝ|`. -/
theorem norm_sub_orthoProjCompl_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : ‖v - orthoProjCompl x v‖ = |⟪x, v⟫_ℝ| := by
  simp [orthoProjCompl_apply_of_norm_eq_one hx, norm_smul, hx]

/-- For a unit vector `x`, `‖orthoProjSpan x v‖ = |⟪x, v⟫_ℝ|`. -/
theorem norm_orthoProjSpan_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : ‖orthoProjSpan x v‖ = |⟪x, v⟫_ℝ| := by
  simp [orthoProjSpan_apply_of_norm_eq_one hx, norm_smul, hx]

/-- Every image `orthoProjCompl x v` lies in `(ℝ ∙ x)ᗮ`. -/
theorem orthoProjCompl_mem_orthogonal (x v : EuclideanSpace ℝ (Fin n)) :
    orthoProjCompl x v ∈ (ℝ ∙ x)ᗮ := Submodule.starProjection_apply_mem (ℝ ∙ x)ᗮ v

/-- Every image `orthoProjSpan x v` lies in `ℝ ∙ x`. -/
theorem orthoProjSpan_mem_span (x v : EuclideanSpace ℝ (Fin n)) :
    orthoProjSpan x v ∈ ℝ ∙ x := Submodule.starProjection_apply_mem (ℝ ∙ x) v

/-- For a unit vector `x` and any `y ∈ (ℝ ∙ x)ᗮ`, `|⟪x, v⟫_ℝ| ≤ ‖v - y‖`. -/
theorem abs_inner_le_norm_sub_of_mem_orthogonal {x v y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : y ∈ (ℝ ∙ x)ᗮ) : |⟪x, v⟫_ℝ| ≤ ‖v - y‖ := by
  simpa [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, hx] using
    abs_real_inner_le_norm x (v - y)
end OrthoProj

/-! ### 2. Probabilistic $p$-frames -/

section ProbPFrame
variable {n : ℕ}

/-- A measure `μ` on `EuclideanSpace ℝ (Fin n)` has **probabilistic `p`-frame bounds** `(A, B)` if
`μ` is a probability measure with finite `p`-moment, `0 < A ≤ B`, and
`A * ‖x‖ ^ p ≤ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ≤ B * ‖x‖ ^ p` for every `x`. -/
def HasProbPFrameBounds (p A B : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ 0 < A ∧ A ≤ B ∧
    ∀ x, A * ‖x‖ ^ p ≤ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ∧ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ≤ B * ‖x‖ ^ p

/-- Definitional equation for `MeasureTheory.HasProbPFrameBounds`. -/
theorem hasProbPFrameBounds_def (p A B : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    HasProbPFrameBounds p A B μ = (IsProbabilityMeasure μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ 0 < A ∧ A ≤ B ∧
      ∀ x, A * ‖x‖ ^ p ≤ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ∧ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ≤ B * ‖x‖ ^ p) := rfl

@[simp, grind =] theorem hasProbPFrameBounds_iff (p A B : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : HasProbPFrameBounds p A B μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ 0 < A ∧ A ≤ B ∧
      ∀ x, A * ‖x‖ ^ p ≤ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ∧ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ≤ B * ‖x‖ ^ p := Iff.rfl

/-- A measure `μ` is a **probabilistic `p`-frame** if `HasProbPFrameBounds p A B μ` for some
`0 < A ≤ B`. -/
def IsProbPFrame (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ A B, HasProbPFrameBounds p A B μ

/-- Definitional equation for `MeasureTheory.IsProbPFrame`. -/
theorem isProbPFrame_def (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsProbPFrame p μ = (∃ A B, HasProbPFrameBounds p A B μ) := rfl

@[simp, grind =] theorem isProbPFrame_iff (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsProbPFrame p μ ↔ ∃ A B, HasProbPFrameBounds p A B μ := Iff.rfl

/-- A **tight probabilistic `p`-frame** with bound `A > 0` satisfies
`∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = A * ‖x‖ ^ p` for every `x`. -/
def IsTightProbPFrame (p A : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ 0 < A ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = A * ‖x‖ ^ p

/-- Definitional equation for `MeasureTheory.IsTightProbPFrame`. -/
theorem isTightProbPFrame_def (p A : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsTightProbPFrame p A μ = (IsProbabilityMeasure μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ 0 < A ∧
      ∀ x, ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = A * ‖x‖ ^ p) := rfl

@[simp, grind =] theorem isTightProbPFrame_iff (p A : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsTightProbPFrame p A μ ↔ IsProbabilityMeasure μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ 0 < A ∧
      ∀ x, ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = A * ‖x‖ ^ p := Iff.rfl

/-- A **Parseval probabilistic `p`-frame** satisfies `∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = ‖x‖ ^ p` for all `x`.
-/
def IsParsevalProbPFrame (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = ‖x‖ ^ p

/-- Definitional equation for `MeasureTheory.IsParsevalProbPFrame`. -/
theorem isParsevalProbPFrame_def (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsParsevalProbPFrame p μ = (IsProbabilityMeasure μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ ∀ x, ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = ‖x‖ ^ p) := rfl

@[simp, grind =] theorem isParsevalProbPFrame_iff (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsParsevalProbPFrame p μ ↔ IsProbabilityMeasure μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ∧ ∀ x, ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ = ‖x‖ ^ p :=
  Iff.rfl

section PredHelpers
variable {p A B : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}

/-- Probabilistic `p`-frame bounds are monotone under relaxing `[A, B]` to `[A', B']` (`0 < A'`). -/
theorem HasProbPFrameBounds.mono {A' B' : ℝ} (h : HasProbPFrameBounds p A B μ)
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') : HasProbPFrameBounds p A' B' μ :=
  ⟨h.1, h.2.1, hA', hAA'.trans (h.2.2.2.1.trans hBB'), fun x ↦
    ⟨(mul_le_mul_of_nonneg_right hAA' (Real.rpow_nonneg (norm_nonneg x) p)).trans (h.2.2.2.2 x).1,
     (h.2.2.2.2 x).2.trans (mul_le_mul_of_nonneg_right hBB' (Real.rpow_nonneg (norm_nonneg x) p))⟩⟩

/-- Every measure with probabilistic `p`-frame bounds is a probabilistic `p`-frame. -/
theorem HasProbPFrameBounds.isProbPFrame (h : HasProbPFrameBounds p A B μ) : IsProbPFrame p μ :=
  ⟨A, B, h⟩

/-- Every probabilistic `p`-frame is a probability measure. -/
theorem IsProbPFrame.isProbabilityMeasure (h : IsProbPFrame p μ) : IsProbabilityMeasure μ :=
  let ⟨_, _, hAB⟩ := h; hAB.1

/-- Every probabilistic `p`-frame has finite `p`-moment. -/
theorem IsProbPFrame.hasFiniteMoment (h : IsProbPFrame p μ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ := let ⟨_, _, hAB⟩ := h; hAB.2.1

theorem isTightProbPFrame_iff_hasProbPFrameBounds :
    IsTightProbPFrame p A μ ↔ HasProbPFrameBounds p A A μ :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, le_rfl, fun x ↦ ⟨(h.2.2.2 x).ge, (h.2.2.2 x).le⟩⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun x ↦ le_antisymm (h.2.2.2.2 x).2 (h.2.2.2.2 x).1⟩⟩

/-- A tight probabilistic `p`-frame with bound `A` has frame bounds `(A, A)`. -/
theorem IsTightProbPFrame.hasProbPFrameBounds (h : IsTightProbPFrame p A μ) :
    HasProbPFrameBounds p A A μ := isTightProbPFrame_iff_hasProbPFrameBounds.mp h

/-- Every tight probabilistic `p`-frame is a probabilistic `p`-frame. -/
theorem IsTightProbPFrame.isProbPFrame (h : IsTightProbPFrame p A μ) : IsProbPFrame p μ :=
  h.hasProbPFrameBounds.isProbPFrame

theorem isParsevalProbPFrame_iff_isTightProbPFrame_one :
    IsParsevalProbPFrame p μ ↔ IsTightProbPFrame p 1 μ := by simp [one_mul]

theorem isParsevalProbPFrame_iff_hasProbPFrameBounds_one :
    IsParsevalProbPFrame p μ ↔ HasProbPFrameBounds p 1 1 μ :=
  isParsevalProbPFrame_iff_isTightProbPFrame_one.trans isTightProbPFrame_iff_hasProbPFrameBounds

/-- Every Parseval probabilistic `p`-frame is a tight probabilistic `p`-frame with bound `1`. -/
theorem IsParsevalProbPFrame.isTightProbPFrame (h : IsParsevalProbPFrame p μ) :
    IsTightProbPFrame p 1 μ := isParsevalProbPFrame_iff_isTightProbPFrame_one.mp h

/-- Every Parseval probabilistic `p`-frame is a probabilistic `p`-frame. -/
theorem IsParsevalProbPFrame.isProbPFrame (h : IsParsevalProbPFrame p μ) : IsProbPFrame p μ :=
  h.isTightProbPFrame.isProbPFrame
end PredHelpers

@[simp high] theorem hasProbPFrameBounds_two_iff (A B : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    : HasProbPFrameBounds 2 A B μ ↔ HasProbFrameBounds A B μ := by simp [sq_abs]
@[simp high] theorem isProbPFrame_two_iff (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsProbPFrame 2 μ ↔ IsProbFrame μ := by simp
@[simp high] theorem isTightProbPFrame_two_iff (A : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsTightProbPFrame 2 A μ ↔ IsTightProbFrame A μ := by simp [sq_abs]
@[simp high] theorem isParsevalProbPFrame_two_iff (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsParsevalProbPFrame 2 μ ↔ IsParsevalProbFrame μ := by simp [sq_abs]

private lemma integrable_norm_rpow {p : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hp : 0 ≤ p) (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) μ := by
  simpa only [dist_zero_right] using integrable_dist_rpow_of_hasFiniteMoment hμ hp
    (by rw [ENNReal.toReal_ofReal hp]) (0 : EuclideanSpace ℝ (Fin n))

/-- Under `1 ≤ p` and `HasFiniteMoment (ofReal p) μ` on a finite measure, `|⟪x, ·⟫|^p` is
integrable. -/
theorem integrable_abs_inner_rpow {p : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hp : 1 ≤ p) (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ |⟪x, y⟫_ℝ| ^ p) μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine integrable_of_norm_le_one_add_dist_rpow hμ hp0 (by rw [ENNReal.toReal_ofReal hp0])
    (x₀ := 0) (C := ‖x‖ ^ p)
    (((innerSL ℝ x).continuous.abs).rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable fun y ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), dist_zero_right]
  calc |⟪x, y⟫_ℝ| ^ p
      ≤ (‖x‖ * ‖y‖) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm x y) hp0
    _ = ‖x‖ ^ p * ‖y‖ ^ p := Real.mul_rpow (norm_nonneg x) (norm_nonneg y)
    _ ≤ ‖x‖ ^ p * (1 + ‖y‖ ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (norm_nonneg x) p)

/-- Under `1 ≤ p` and `HasFiniteMoment (ofReal p) μ` on a finite measure, `x ↦ ∫ |⟪x, y⟫|^p dμ` is
continuous. -/
theorem continuous_integral_abs_inner_rpow {p : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hp : 1 ≤ p) (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ MeasureTheory.continuousAt_of_dominated
    (bound := fun y : EuclideanSpace ℝ (Fin n) ↦ (‖x₀‖ + 1) ^ p * ‖y‖ ^ p)
    (Eventually.of_forall fun x ↦
      (((innerSL ℝ x).continuous.abs).rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable) ?_
    ((integrable_norm_rpow hp0 hμ).const_mul ((‖x₀‖ + 1) ^ p))
    (ae_of_all μ fun y ↦
      (((continuous_id.inner continuous_const).abs).rpow_const fun _ ↦ Or.inr hp0).continuousAt)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
    ae_of_all μ fun y ↦ ?_
  have hnx : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have htri := norm_add_le (x - x₀) x₀
    have hlt : ‖x - x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [sub_add_cancel] at htri; linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  calc |⟪x, y⟫_ℝ| ^ p
      ≤ (‖x‖ * ‖y‖) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm x y) hp0
    _ ≤ ((‖x₀‖ + 1) * ‖y‖) ^ p :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hnx (norm_nonneg y)) hp0
    _ = (‖x₀‖ + 1) ^ p * ‖y‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg y)
end ProbPFrame

/-! ### 3. Matrix form of the frame operator and the frame ellipsoid -/

section FrameMatrix
variable {n : ℕ}

/-- Matrix representation $S_\mu \in M_n(\mathbb{R})$ of `probFrameOp μ` in the standard basis of
`EuclideanSpace ℝ (Fin n)`. -/
def probFrameMatrix (μ : Measure (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (probFrameOp μ).toLinearMap

/-- Definitional equation for `MeasureTheory.probFrameMatrix`. -/
theorem probFrameMatrix_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    probFrameMatrix μ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (probFrameOp μ).toLinearMap := rfl

/-- The Euclidean linear map of `probFrameMatrix μ` is `(probFrameOp μ).toLinearMap`. -/
@[simp, grind =] theorem toEuclideanLin_probFrameMatrix (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    (probFrameMatrix μ).toEuclideanLin = (probFrameOp μ).toLinearMap := by
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis = PiLp.basisFun 2 ℝ (Fin n) := by
    ext i j; simp [EuclideanSpace.basisFun_apply, PiLp.basisFun_apply, eq_comm]
  rw [probFrameMatrix_def, hb]
  exact Matrix.toLin_toMatrix (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin n)) _

/-- Bilinear identity `x.ofLp ⬝ᵥ (probFrameMatrix μ *ᵥ y.ofLp) = ⟪x, probFrameOp μ y⟫_ℝ`. -/
theorem dotProduct_probFrameMatrix_mulVec (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ (probFrameMatrix μ *ᵥ y.ofLp) = ⟪x, probFrameOp μ y⟫_ℝ := by
  have hy : probFrameMatrix μ *ᵥ y.ofLp = (probFrameOp μ y).ofLp := by
    change ((probFrameMatrix μ).toEuclideanLin y).ofLp = (probFrameOp μ y).ofLp
    rw [toEuclideanLin_probFrameMatrix]; rfl
  rw [hy, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma probFrameMatrix_apply_eq_inner (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) : probFrameMatrix μ i j =
      ⟪EuclideanSpace.basisFun (Fin n) ℝ i, probFrameOp μ (EuclideanSpace.basisFun (Fin n) ℝ j)⟫_ℝ
      := by
  rw [← dotProduct_probFrameMatrix_mulVec μ]
  simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]

/-- The frame matrix `probFrameMatrix μ` is symmetric. -/
@[simp] theorem transpose_probFrameMatrix (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    (probFrameMatrix μ)ᵀ = probFrameMatrix μ := by
  ext i j
  rw [Matrix.transpose_apply, probFrameMatrix_apply_eq_inner, probFrameMatrix_apply_eq_inner]
  have hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  dsimp only [ContinuousLinearMap.coe_coe] at hsym; rw [real_inner_comm, hsym]

/-- The frame matrix `probFrameMatrix μ` is Hermitian. -/
theorem isHermitian_probFrameMatrix (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    (probFrameMatrix μ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (transpose_probFrameMatrix μ)

/-- The frame matrix `probFrameMatrix μ` is positive semidefinite. -/
theorem posSemidef_probFrameMatrix (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    (probFrameMatrix μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_probFrameMatrix μ) fun u ↦ ?_
  simp only [star_trivial]
  let x : EuclideanSpace ℝ (Fin n) := toLp 2 u
  change x.ofLp ⬝ᵥ (probFrameMatrix μ *ᵥ x.ofLp) ≥ 0
  rw [dotProduct_probFrameMatrix_mulVec]
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp (probFrameOp_nonneg μ)).2 x
  rwa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm] at hpos

/-- Under finite second moment on a finite measure, `probFrameMatrix μ` agrees with
`ProbabilityTheory.secondMomentMatrix μ id`. -/
theorem probFrameMatrix_eq_secondMomentMatrix {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    probFrameMatrix μ = ProbabilityTheory.secondMomentMatrix μ id := by
  ext i j
  rw [probFrameMatrix_apply_eq_inner, inner_probFrameOp_right hμ,
    ProbabilityTheory.secondMomentMatrix_apply]
  exact integral_congr_ae (ae_of_all μ fun y ↦ by simp [PiLp.inner_apply,
    EuclideanSpace.basisFun_apply])

/-- Under finite second moment on a finite measure, `(probFrameMatrix μ).trace = ∫ v, ‖v‖ ^ 2 ∂μ`.
-/
theorem trace_probFrameMatrix_eq_integral_norm_sq {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    (probFrameMatrix μ).trace = ∫ v, ‖v‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_eq_trace_probFrameOp hμ,
    ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (probFrameOp μ)
      (EuclideanSpace.basisFun (Fin n) ℝ), Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ probFrameMatrix_apply_eq_inner μ i i

/-- Linear pushforward congruence `probFrameMatrix (μ.map T.toEuclideanLin) = T * S_μ * Tᵀ`. -/
theorem probFrameMatrix_map_toEuclideanLin {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (T : Matrix (Fin n) (Fin n) ℝ) :
    probFrameMatrix (μ.map T.toEuclideanLin) = T * probFrameMatrix μ * Tᵀ := by
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 μ := hμ.memLp_id
  have hmap := hasFiniteMoment_map_clm hμ T.toEuclideanLin.toContinuousLinearMap
  have hcoe : (⇑T.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      ⇑T.toEuclideanLin.toContinuousLinearMap := rfl
  have hfin : IsFiniteMeasure (μ.map T.toEuclideanLin) :=
    hcoe ▸ Measure.isFiniteMeasure_map μ T.toEuclideanLin.toContinuousLinearMap
  rw [probFrameMatrix_eq_secondMomentMatrix (hcoe ▸ hmap), probFrameMatrix_eq_secondMomentMatrix hμ]
  ext i j
  have hmeas_ij : AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (Fin n) ↦
      (id ω).ofLp i * (id ω).ofLp j) (μ.map T.toEuclideanLin) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable
  rw [ProbabilityTheory.secondMomentMatrix_apply,
    integral_map (hcoe ▸ T.toEuclideanLin.toContinuousLinearMap.continuous.aemeasurable) hmeas_ij]
  simp_rw [id_eq, show ∀ v : EuclideanSpace ℝ (Fin n),
    (T.toEuclideanLin v) i * (T.toEuclideanLin v) j =
      ((fun k ↦ T i k) ⬝ᵥ v.ofLp) * ((fun k ↦ T j k) ⬝ᵥ v.ofLp) from fun v ↦ by
        simp [Matrix.toLpLin_apply, Matrix.mulVec]]
  have hdot := ProbabilityTheory.dotProduct_crossSecondMomentMatrix_mulVec hmem hmem
    (fun k ↦ T i k) (fun k ↦ T j k)
  simp only [id_eq] at hdot
  rw [← hdot, ← ProbabilityTheory.secondMomentMatrix_eq_crossSecondMomentMatrix_self]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a probability measure `μ` with finite second moment, `probFrameMatrix μ` is positive
definite if and only if `μ` is a probabilistic frame. -/
theorem posDef_probFrameMatrix_iff {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : IsProbabilityMeasure μ) (hμ : TauCeti.HasFiniteMoment 2 μ) :
    (probFrameMatrix μ).PosDef ↔ IsProbFrame μ := by
  constructor
  · intro hpd
    refine isProbFrame_iff_span_support_eq_top.mpr ⟨hprob, hμ, ?_⟩
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx; by_contra hx0
    have hpos : 0 < x.ofLp ⬝ᵥ (probFrameMatrix μ *ᵥ x.ofLp) := by
      simpa only [star_trivial] using
        hpd.dotProduct_mulVec_pos (fun h0 ↦ hx0 ((WithLp.ofLp_eq_zero 2).mp h0))
    rw [dotProduct_probFrameMatrix_mulVec, inner_probFrameOp_self hμ] at hpos
    have hae : ∀ᵐ y ∂μ, ⟪x, y⟫_ℝ ^ 2 = 0 := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      rw [real_inner_comm, (Submodule.mem_orthogonal _ x).mp hx y (Submodule.subset_span hy),
        zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero] at hpos; exact lt_irrefl 0 hpos
  · rintro ⟨A, B, hAB⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_probFrameMatrix μ) fun u hu ↦ ?_
    simp only [star_trivial]
    let x : EuclideanSpace ℝ (Fin n) := toLp 2 u
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu (congrArg WithLp.ofLp h0))
    change 0 < x.ofLp ⬝ᵥ (probFrameMatrix μ *ᵥ x.ofLp)
    rw [dotProduct_probFrameMatrix_mulVec, inner_probFrameOp_self hμ]
    exact lt_of_lt_of_le (mul_pos hAB.lower_pos hsq) (hAB.lower_bound x)

/-- The **frame ellipsoid** $\mathcal{E}_\mu = \{S_\mu^{1/2} x : \|x\| = 1\}$ of `μ`. -/
def frameEllipsoid (μ : Measure (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    y = (CFC.sqrt (probFrameMatrix μ)).toEuclideanLin x}

/-- Definitional equation for `MeasureTheory.frameEllipsoid`. -/
theorem frameEllipsoid_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    frameEllipsoid μ = {y | ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      y = (CFC.sqrt (probFrameMatrix μ)).toEuclideanLin x} := rfl

@[simp, grind =] theorem mem_frameEllipsoid_iff (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : y ∈ frameEllipsoid μ ↔
      ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        y = (CFC.sqrt (probFrameMatrix μ)).toEuclideanLin x := Iff.rfl
end FrameMatrix

/-! ### 4. Hyperplane Wasserstein distance -/

section HyperplaneWasserstein
variable {n : ℕ}

private lemma map_starProjection_support_subset (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure.support (μ.map K.starProjection) ⊆ K := by
  refine Measure.support_subset_of_isClosed K.isClosed_of_finiteDimensional ?_
  rw [mem_ae_iff, Measure.map_apply K.starProjection.continuous.measurable
    K.isClosed_of_finiteDimensional.measurableSet.compl]
  have hpre : (K.starProjection) ⁻¹' ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = ∅ := by
    ext v; simp [Submodule.starProjection_apply_mem K v]
  rw [hpre, measure_empty]

private lemma integrable_norm_sub_starProjection_rpow {p : ℝ} (hp : 1 ≤ p)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v - K.starProjection v‖ ^ p) μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine integrable_of_norm_le_one_add_dist_rpow hμ hp0 (by rw [ENNReal.toReal_ofReal hp0])
    (x₀ := 0) (C := (1 + ‖K.starProjection‖) ^ p)
    (((continuous_id.sub K.starProjection.continuous).norm).rpow_const
      fun _ ↦ Or.inr hp0).aestronglyMeasurable fun v ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), dist_zero_right]
  have hle : ‖v - K.starProjection v‖ ≤ (1 + ‖K.starProjection‖) * ‖v‖ := by
    calc ‖v - K.starProjection v‖ ≤ ‖v‖ + ‖K.starProjection v‖ := norm_sub_le _ _
      _ ≤ 1 * ‖v‖ + ‖K.starProjection‖ * ‖v‖ := by
          rw [one_mul]; gcongr; exact K.starProjection.le_opNorm v
      _ = (1 + ‖K.starProjection‖) * ‖v‖ := by ring
  calc ‖v - K.starProjection v‖ ^ p
      ≤ ((1 + ‖K.starProjection‖) * ‖v‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle hp0
    _ = (1 + ‖K.starProjection‖) ^ p * ‖v‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg v)
    _ ≤ (1 + ‖K.starProjection‖) ^ p * (1 + ‖v‖ ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma ofReal_integral_norm_sub_starProjection_le_wassersteinEDist_rpow {p : ℝ} (hp : 1 ≤ p)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hsupp : Measure.support ν ⊆ K) :
    ENNReal.ofReal (∫ v, ‖v - K.starProjection v‖ ^ p ∂μ) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hc := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := ENNReal.ofReal p)
    measurable_edist hp0 ENNReal.ofReal_ne_top μ ν
  simp only [ENNReal.toReal_ofReal hp_pos.le] at hc; rw [hc]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hmeas_f : Measurable fun v : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖v - K.starProjection v‖ ^ p) := ENNReal.measurable_ofReal.comp
        (((continuous_id.sub K.starProjection.continuous).norm).rpow_const
          fun _ ↦ Or.inr hp_pos.le).measurable
  have hae_K : ∀ᵐ z ∂π, z.2 ∈ K := hπ.measurePreserving_snd.quasiMeasurePreserving.ae
    (by filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy using hsupp hy)
  calc ENNReal.ofReal (∫ v, ‖v - K.starProjection v‖ ^ p ∂μ)
      = ∫⁻ v, ENNReal.ofReal (‖v - K.starProjection v‖ ^ p) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal (integrable_norm_sub_starProjection_rpow hp K hμ)
          (ae_of_all μ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    _ = ∫⁻ z, ENNReal.ofReal (‖z.1 - K.starProjection z.1‖ ^ p) ∂π :=
        (hπ.measurePreserving_fst.lintegral_comp hmeas_f).symm
    _ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π := lintegral_mono_ae (hae_K.mono fun z hz ↦ by
        have horth : ⟪z.1 - K.starProjection z.1, K.starProjection z.1 - z.2⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _
            (K.sub_mem (Submodule.starProjection_apply_mem K z.1) hz)
        have hsq : ‖z.1 - K.starProjection z.1‖ * ‖z.1 - K.starProjection z.1‖ ≤
            ‖z.1 - z.2‖ * ‖z.1 - z.2‖ := by
          simp only [← sq]
          rw [show z.1 - z.2 = (z.1 - K.starProjection z.1) + (K.starProjection z.1 - z.2) by abel,
            norm_add_sq_real, horth, mul_zero, add_zero]
          linarith [sq_nonneg ‖K.starProjection z.1 - z.2‖]
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
          (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq) hp_pos.le))

private lemma wassersteinEDist_starProjection_rpow_eq {p : ℝ} (hp : 1 ≤ p)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map K.starProjection) ^ p =
      ENNReal.ofReal (∫ v, ‖v - K.starProjection v‖ ^ p ∂μ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmeas_disp : Measurable fun v : EuclideanSpace ℝ (Fin n) ↦
      edist v (K.starProjection v) := by fun_prop
  refine le_antisymm ?_ (ofReal_integral_norm_sub_starProjection_le_wassersteinEDist_rpow hp K hμ
    (map_starProjection_support_subset K μ))
  calc TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map K.starProjection) ^ p
      ≤ eLpNorm (fun v ↦ edist v (K.starProjection v)) (ENNReal.ofReal p) μ ^ p :=
        ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_map_le measurable_edist
          K.starProjection.continuous.aemeasurable (ENNReal.ofReal p)) hp_pos.le
    _ = ∫⁻ v, edist v (K.starProjection v) ^ p ∂μ := by
        simpa only [ENNReal.toReal_ofReal hp_pos.le] using TauCeti.eLpNorm_rpow_eq_lintegral
          (p := ENNReal.ofReal p) (μ := μ) hp0 ENNReal.ofReal_ne_top hmeas_disp.aemeasurable
    _ = ∫⁻ v, ENNReal.ofReal (‖v - K.starProjection v‖ ^ p) ∂μ := lintegral_congr fun v ↦ by
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    _ = ENNReal.ofReal (∫ v, ‖v - K.starProjection v‖ ^ p ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_norm_sub_starProjection_rpow hp K hμ)
          (ae_of_all μ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).symm

/-- The set $\mathcal{P}_p(x^\perp)$ of probability measures on `EuclideanSpace ℝ (Fin n)` with
finite `p`-moment whose topological support is contained in `(ℝ ∙ x)ᗮ`. -/
def hyperplaneProbMeasures (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {ν | IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν ∧
    Measure.support ν ⊆ (ℝ ∙ x)ᗮ}

/-- Definitional equation for `MeasureTheory.hyperplaneProbMeasures`. -/
theorem hyperplaneProbMeasures_def (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneProbMeasures p x = {ν | IsProbabilityMeasure ν ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν ∧ Measure.support ν ⊆ (ℝ ∙ x)ᗮ} := rfl

@[simp, grind =] theorem mem_hyperplaneProbMeasures_iff (p : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : ν ∈ hyperplaneProbMeasures p x ↔
      IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν ∧
        Measure.support ν ⊆ (ℝ ∙ x)ᗮ := Iff.rfl

/-- `hyperplaneProbMeasures p x` is always nonempty. -/
theorem hyperplaneProbMeasures_nonempty (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hyperplaneProbMeasures p x).Nonempty := by
  refine ⟨Measure.dirac 0, inferInstance, TauCeti.hasFiniteMoment_dirac (ENNReal.ofReal p) 0,
    Measure.support_subset_of_isClosed ((ℝ ∙ x)ᗮ.isClosed_of_finiteDimensional) ?_⟩
  rw [mem_ae_iff, Measure.dirac_apply' 0 (ℝ ∙ x)ᗮ.isClosed_of_finiteDimensional.measurableSet.compl]
  simp

section HyperplaneMoment
variable {p : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]

/-- Pushing a probability measure with finite `p`-moment forward along `orthoProjCompl x` yields a
measure in `hyperplaneProbMeasures p x`. -/
theorem map_orthoProjCompl_mem_hyperplaneProbMeasures
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) (x : EuclideanSpace ℝ (Fin n)) :
    μ.map (orthoProjCompl x) ∈ hyperplaneProbMeasures p x :=
  ⟨(Measure.isProbabilityMeasure_map_iff (orthoProjCompl x).continuous.aemeasurable).2
    inferInstance, hasFiniteMoment_map_clm hμ (orthoProjCompl x),
    map_starProjection_support_subset (ℝ ∙ x)ᗮ μ⟩

/-- Extended-real $p$-th power identity `W_p(μ, (π_{x^⊥})_# μ) ^ p = ofReal (∫ |⟪x, v⟫|^p dμ)` on
the unit sphere. -/
theorem wassersteinEDist_orthoProjCompl_rpow_eq_ofReal_integral (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x)) ^ p =
      ENNReal.ofReal (∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ) := by
  rw [orthoProjCompl_def, wassersteinEDist_starProjection_rpow_eq hp (ℝ ∙ x)ᗮ hμ]; congr 1
  exact integral_congr_ae (ae_of_all μ fun v ↦ by
    dsimp only; rw [← orthoProjCompl_def, norm_sub_orthoProjCompl_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp hx)])

/-- Real $p$-th power formula `(W_p(μ, (π_{x^⊥})_# μ)).toReal ^ p = ∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ` on the
unit sphere. -/
theorem wassersteinEDist_orthoProjCompl_toReal_rpow (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal ^ p =
      ∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ := by
  rw [ENNReal.toReal_rpow, wassersteinEDist_orthoProjCompl_rpow_eq_ofReal_integral hp hμ hx,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]

/-- Real hyperplane $p$-Wasserstein distance formula
`(W_p(μ, (π_{x^⊥})_# μ)).toReal = (∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p)` on the unit sphere. -/
theorem wassersteinEDist_orthoProjCompl_toReal (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal =
      (∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← wassersteinEDist_orthoProjCompl_toReal_rpow hp hμ hx,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Extended-real infimum `⨅ ν ∈ hyperplaneProbMeasures p x, W_p(μ, ν) = W_p(μ, (π_{x^⊥})_# μ)`. -/
theorem iInf_hyperplaneProbMeasures_wassersteinEDist (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ ν ∈ hyperplaneProbMeasures p x, TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν) =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine le_antisymm (biInf_le _ (map_orthoProjCompl_mem_hyperplaneProbMeasures hμ x))
    (le_iInf₂ fun ν hν ↦ ?_)
  have hpow : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x)) ^ p ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
    rw [orthoProjCompl_def, wassersteinEDist_starProjection_rpow_eq hp (ℝ ∙ x)ᗮ hμ]
    exact ofReal_integral_norm_sub_starProjection_le_wassersteinEDist_rpow hp (ℝ ∙ x)ᗮ hμ hν.2.2
  calc TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))
      = (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x)) ^ p) ^
          (1 / p) := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpow (by positivity)
    _ = TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Among `ν ∈ hyperplaneProbMeasures p x`, `μ.map (orthoProjCompl x)` minimizes `W_p(μ, ν)`. -/
theorem wassersteinEDist_orthoProjCompl_toReal_le_of_mem_hyperplaneProbMeasures
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) (x : EuclideanSpace ℝ (Fin n))
    (hν : ν ∈ hyperplaneProbMeasures p x) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := by
  have hprobν : IsProbabilityMeasure ν := hν.1
  refine ENNReal.toReal_mono
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).mp hν.2.1) ?_
  rw [← iInf_hyperplaneProbMeasures_wassersteinEDist hp hμ x]; exact biInf_le _ hν

/-- Real infimum `W_p(μ, (π_{x^⊥})_# μ).toReal = sInf {W_p(μ, ν).toReal | ν ∈ P_p(x^⊥)}`. -/
theorem wassersteinEDist_orthoProjCompl_toReal_eq_sInf (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal =
      sInf ((fun ν ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal) ''
        hyperplaneProbMeasures p x) := by
  have hleast : IsLeast ((fun ν ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal) ''
      hyperplaneProbMeasures p x)
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal :=
    ⟨⟨μ.map (orthoProjCompl x), map_orthoProjCompl_mem_hyperplaneProbMeasures hμ x, rfl⟩,
      fun _ ⟨_, hν, h⟩ ↦ h ▸
        wassersteinEDist_orthoProjCompl_toReal_le_of_mem_hyperplaneProbMeasures hp hμ x hν⟩
  exact hleast.csInf_eq.symm
end HyperplaneMoment
end HyperplaneWasserstein

/-! ### 5. Wasserstein characterizations of $p$-frames, tight frames, and Parseval frames -/

section FrameCharacterizations
variable {n : ℕ} {p : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}

private lemma inv_norm_smul_mem_sphere {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma integral_abs_inner_rpow_eq_norm_rpow_mul {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : ∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ = ‖x‖ ^ p * ∫ v, |⟪‖x‖⁻¹ • x, v⟫_ℝ| ^ p ∂μ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun v ↦ ?_)
  dsimp only; rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hnx),
    Real.mul_rpow (inv_nonneg.mpr hnx.le) (abs_nonneg _), Real.inv_rpow hnx.le,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hnx p).ne']

variable [IsProbabilityMeasure μ]

/-- `IsProbPFrame p μ` (`1 ≤ p`) holds iff `(W_p(μ, (π_{x^⊥})_# μ)).toReal > 0` on the sphere. -/
theorem isProbPFrame_iff_forall_sphere_wasserstein_pos (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    IsProbPFrame p μ ↔ ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  constructor
  · rintro ⟨A, B, hAB⟩ x hx
    have hlo := (hAB.2.2.2.2 x).1
    rw [mem_sphere_zero_iff_norm.mp hx, Real.one_rpow, mul_one] at hlo
    rw [wassersteinEDist_orthoProjCompl_toReal hp hμ hx]
    exact Real.rpow_pos_of_pos (hAB.2.2.1.trans_le hlo) (1 / p)
  · intro hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, 1, ⟨inferInstance, hμ, zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
      simp [Real.zero_rpow hp_pos.ne']
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
      have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one _)
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ
      have hF : ContinuousOn F (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        (continuous_integral_abs_inner_rpow hp hμ).continuousOn
      obtain ⟨xmin, hxmin, hmin⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn ⟨e₀, he₀⟩ hF
      obtain ⟨xmax, -, hmax⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn ⟨e₀, he₀⟩ hF
      have hA_pos : 0 < F xmin := by
        simpa only [F, ← wassersteinEDist_orthoProjCompl_toReal_rpow hp hμ hxmin] using
          Real.rpow_pos_of_pos (hw xmin hxmin) p
      refine ⟨F xmin, F xmax, ⟨inferInstance, hμ, hA_pos, (hmin he₀).trans (hmax he₀), fun x ↦ ?_⟩⟩
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.zero_rpow hp_pos.ne']
      · have hu := inv_norm_smul_mem_sphere hx0
        rw [integral_abs_inner_rpow_eq_norm_rpow_mul (μ := μ) hx0]
        exact ⟨by simpa only [mul_comm (F xmin)] using
            mul_le_mul_of_nonneg_left (hmin hu) (Real.rpow_nonneg (norm_nonneg x) p),
          by simpa only [mul_comm (F xmax)] using
            mul_le_mul_of_nonneg_left (hmax hu) (Real.rpow_nonneg (norm_nonneg x) p)⟩

/-- `IsTightProbPFrame p (C ^ p) μ` (`1 ≤ p`, `0 < C`) holds iff
`(W_p(μ, (π_{x^⊥})_# μ)).toReal = C` on the unit sphere. -/
theorem isTightProbPFrame_rpow_iff_forall_sphere_wasserstein_eq (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) {C : ℝ} (hC : 0 < C) :
    IsTightProbPFrame p (C ^ p) μ ↔ ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal = C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  constructor
  · intro hT x hx
    rw [wassersteinEDist_orthoProjCompl_toReal hp hμ hx, hT.2.2.2 x,
      mem_sphere_zero_iff_norm.mp hx, Real.one_rpow, mul_one, ← Real.rpow_mul hC.le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · intro hC_eq
    refine ⟨inferInstance, hμ, Real.rpow_pos_of_pos hC p, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow hp_pos.ne']
    · have hu := inv_norm_smul_mem_sphere hx0
      rw [integral_abs_inner_rpow_eq_norm_rpow_mul (μ := μ) hx0,
        ← wassersteinEDist_orthoProjCompl_toReal_rpow hp hμ hu, hC_eq _ hu, mul_comm]

/-- Tight `p`-frame characterization via constancy of `(W_p(μ, (π_{x^⊥})_# μ)).toReal` on $S^{n-1}$.
-/
theorem exists_isTightProbPFrame_iff_exists_forall_sphere_wasserstein_eq (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    (∃ A, IsTightProbPFrame p A μ) ↔ ∃ C > 0, ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal = C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  constructor
  · rintro ⟨A, hA⟩
    have hC : 0 < A ^ (1 / p) := Real.rpow_pos_of_pos hA.2.2.1 (1 / p)
    have hAp : (A ^ (1 / p)) ^ p = A := by
      rw [← Real.rpow_mul hA.2.2.1.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    exact ⟨A ^ (1 / p), hC,
      (isTightProbPFrame_rpow_iff_forall_sphere_wasserstein_eq hp hμ hC).mp (hAp.symm ▸ hA)⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C ^ p, (isTightProbPFrame_rpow_iff_forall_sphere_wasserstein_eq hp hμ hC).mpr h⟩

/-- `IsParsevalProbPFrame p μ` (`1 ≤ p`) holds iff `(W_p(μ, (π_{x^⊥})_# μ)).toReal = 1` on
$S^{n-1}$. -/
theorem isParsevalProbPFrame_iff_forall_sphere_wasserstein_eq_one (hp : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    IsParsevalProbPFrame p μ ↔ ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal = 1 := by
  have h := isTightProbPFrame_rpow_iff_forall_sphere_wasserstein_eq hp hμ (C := 1) zero_lt_one
  rw [Real.one_rpow] at h; exact isParsevalProbPFrame_iff_isTightProbPFrame_one.trans h
end FrameCharacterizations

/-! ### 6. Quadratic form, eigen-decomposition, and Wasserstein Pythagoras -/

section QuadraticAndPythagoras
variable {n : ℕ}

section QuadAndEigen
variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]

/-- At `p = 2`, `(W_2(μ, (π_{x^⊥})_# μ)).toReal ^ 2 = ⟪x, probFrameOp μ x⟫_ℝ` on $S^{n-1}$. -/
theorem wasserstein_two_orthoProjCompl_sq_eq_inner_probFrameOp (hμ : TauCeti.HasFiniteMoment 2 μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal ^ 2 = ⟪x, probFrameOp μ x⟫_ℝ
    := by
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hμ' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by rwa [hof2]
  have h := wassersteinEDist_orthoProjCompl_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2) hμ' hx
  simp only [hof2, Real.rpow_two, sq_abs] at h; rw [h, inner_probFrameOp_self hμ]

/-- Quadratic-form identity `(W_2(μ, (π_{x^⊥})_# μ)).toReal ^ 2 = xᵀ S_μ x` on $S^{n-1}$. -/
theorem wasserstein_two_orthoProjCompl_sq_eq_quadForm (hμ : TauCeti.HasFiniteMoment 2 μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal ^ 2 =
      x.ofLp ⬝ᵥ (probFrameMatrix μ *ᵥ x.ofLp) := by
  rw [wasserstein_two_orthoProjCompl_sq_eq_inner_probFrameOp hμ hx,
    dotProduct_probFrameMatrix_mulVec]

/-- For any orthonormal basis `e`, `∑ i, W_2(μ, (π_{(e i)^⊥})_# μ)^2 = (probFrameMatrix μ).trace`.
-/
theorem sum_orthonormalBasis_wasserstein_two_orthoProjCompl_sq_eq_trace
    (hμ : TauCeti.HasFiniteMoment 2 μ) (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ i : Fin n, (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2) =
      (probFrameMatrix μ).trace := by
  have hsum : (∑ i : Fin n,
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2) =
      ∑ i : Fin n, ⟪e i, probFrameOp μ (e i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ wasserstein_two_orthoProjCompl_sq_eq_inner_probFrameOp hμ
      (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))
  rw [hsum, ← ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (probFrameOp μ) e,
    ← integral_norm_sq_eq_trace_probFrameOp hμ, trace_probFrameMatrix_eq_integral_norm_sq hμ]

/-- If a unit vector `x` satisfies `probFrameOp μ x = c • x`, then `c = W_2(μ, (π_{x^⊥})_# μ)^2`. -/
theorem eigenvalue_eq_wasserstein_two_orthoProjCompl_sq (hμ : TauCeti.HasFiniteMoment 2 μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {c : ℝ} (hc : probFrameOp μ x = c • x) :
    c = (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal ^ 2 := by
  rw [wasserstein_two_orthoProjCompl_sq_eq_inner_probFrameOp hμ hx, hc, inner_smul_right,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow, mul_one]

/-- Eigen-coordinate expansion of `(W_2(μ, (π_{x^⊥})_# μ)).toReal ^ 2` along an eigenbasis `e`. -/
theorem wasserstein_two_orthoProjCompl_sq_eq_sum_eigenbasis (hμ : TauCeti.HasFiniteMoment 2 μ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (he : ∀ i : Fin n, ∃ c : ℝ, probFrameOp μ (e i) = c • e i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal ^ 2 =
      ∑ i : Fin n, ⟪x, e i⟫_ℝ ^ 2 *
        (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2 := by
  choose c hc using he
  have hci (i : Fin n) :
      c i = (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2 :=
    eigenvalue_eq_wasserstein_two_orthoProjCompl_sq hμ
      (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i)) (hc i)
  rw [wasserstein_two_orthoProjCompl_sq_eq_inner_probFrameOp hμ hx]
  have hrepr : probFrameOp μ x = ∑ i : Fin n, (⟪e i, x⟫_ℝ * c i) • e i := by
    conv_lhs => rw [← e.sum_repr' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.map_smul, hc i, smul_smul]
  rw [hrepr, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, real_inner_comm (e i) x, hci i]; ring
end QuadAndEigen

/-- For a probabilistic frame `μ` and `x ∈ S^{n-1}`, `y = (W_2(μ, (π_{x^⊥})_# μ).toReal)⁻¹ • x`
satisfies `∑ i, ⟪y, e i⟫_ℝ ^ 2 * W_2(μ, (π_{(e i)^⊥})_# μ) ^ 2 = 1`. -/
theorem sum_eigenbasis_inv_wasserstein_smul_eq_one {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (he : ∀ i : Fin n, ∃ c : ℝ, probFrameOp μ (e i) = c • e i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∑ i : Fin n,
      ⟪((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal)⁻¹ • x, e i⟫_ℝ ^ 2 *
        (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2) = 1 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmom : TauCeti.HasFiniteMoment 2 μ := hμ.hasFiniteMoment
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hmom' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by rwa [hof2]
  have hw_pos : 0 < (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal := by
    have h := (isProbPFrame_iff_forall_sphere_wasserstein_pos (by norm_num : (1 : ℝ) ≤ 2)
      hmom').mp ((isProbPFrame_two_iff μ).mpr hμ) x hx
    rwa [hof2] at h
  set w := (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal
  have hpull : (∑ i : Fin n, ⟪w⁻¹ • x, e i⟫_ℝ ^ 2 *
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2) =
      (w ^ 2)⁻¹ * ∑ i : Fin n, ⟪x, e i⟫_ℝ ^ 2 *
        (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]; ring
  rw [hpull, ← wasserstein_two_orthoProjCompl_sq_eq_sum_eigenbasis hmom e he hx,
    inv_mul_cancel₀ (pow_ne_zero 2 hw_pos.ne')]

private lemma wassersteinEDist_dirac_zero_toReal_rpow {p : ℝ} (hp : 1 ≤ p)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) ν (Measure.dirac 0)).toReal ^ p =
      ∫ y, ‖y‖ ^ p ∂ν := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hr := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p) (μ := ν)
    (f := fun y : EuclideanSpace ℝ (Fin n) ↦ edist y 0)
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top measurable_edist_left.aemeasurable
  simp only [ENNReal.toReal_ofReal hp_pos.le] at hr
  have hpow : TauCeti.wassersteinEDist (ENNReal.ofReal p) ν (Measure.dirac 0) ^ p =
      ENNReal.ofReal (∫ y, ‖y‖ ^ p ∂ν) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist, hr,
      ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow hp_pos.le hν)
        (ae_of_all ν fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun y ↦ by
      rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp_pos.le]
  rw [ENNReal.toReal_rpow, hpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

/-- For `x ∈ S^{n-1}` and `1 ≤ p`, `(W_p(μ, (π_{x^⊥})_# μ)).toReal = (W_p((π_x)_# μ, δ_0)).toReal`.
-/
theorem wassersteinEDist_orthoProjCompl_eq_orthoProjSpan_dirac_zero {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjSpan x))
        (Measure.dirac 0)).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hprob_span : IsProbabilityMeasure (μ.map (orthoProjSpan x)) :=
    (Measure.isProbabilityMeasure_map_iff (orthoProjSpan x).continuous.aemeasurable).2 inferInstance
  have hpow : (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjSpan x))
      (Measure.dirac 0)).toReal ^ p = ∫ v, |⟪x, v⟫_ℝ| ^ p ∂μ := by
    rw [wassersteinEDist_dirac_zero_toReal_rpow hp (hasFiniteMoment_map_clm hμ (orthoProjSpan x)),
      integral_map (orthoProjSpan x).continuous.aemeasurable
        (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ fun v ↦ by
      dsimp only; rw [norm_orthoProjSpan_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hx) v])
  rw [wassersteinEDist_orthoProjCompl_toReal hp hμ hx, ← hpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Wasserstein Pythagorean identity `W_2(μ, δ_0)^2 = W_2(μ, (π_x)_# μ)^2 + W_2((π_x)_# μ, δ_0)^2`.
-/
theorem wasserstein_two_dirac_zero_sq_eq_add_orthoProjSpan
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.wassersteinEDist 2 μ (Measure.dirac 0)).toReal ^ 2 =
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjSpan x))).toReal ^ 2 +
        (TauCeti.wassersteinEDist 2 (μ.map (orthoProjSpan x)) (Measure.dirac 0)).toReal ^ 2 := by
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hμ' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by rwa [hof2]
  have hprob_span : IsProbabilityMeasure (μ.map (orthoProjSpan x)) :=
    (Measure.isProbabilityMeasure_map_iff (orthoProjSpan x).continuous.aemeasurable).2 inferInstance
  have h1 : (TauCeti.wassersteinEDist 2 μ (Measure.dirac 0)).toReal ^ 2 = ∫ v, ‖v‖ ^ 2 ∂μ := by
    simpa only [hof2, Real.rpow_two] using
      wassersteinEDist_dirac_zero_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2) hμ'
  have h3 : (TauCeti.wassersteinEDist 2 (μ.map (orthoProjSpan x)) (Measure.dirac 0)).toReal ^ 2 =
      ∫ v, ‖orthoProjSpan x v‖ ^ 2 ∂μ := by
    have h := wassersteinEDist_dirac_zero_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (hasFiniteMoment_map_clm hμ' (orthoProjSpan x))
    have hmeas_sq : AEStronglyMeasurable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ 2)
        (μ.map (orthoProjSpan x)) := (by fun_prop : Continuous fun a : EuclideanSpace ℝ (Fin n) ↦
          ‖a‖ ^ 2).aestronglyMeasurable
    simp only [hof2, Real.rpow_two] at h
    rwa [integral_map (orthoProjSpan x).continuous.aemeasurable hmeas_sq] at h
  have h2 : (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjSpan x))).toReal ^ 2 =
      ∫ v, ‖v - orthoProjSpan x v‖ ^ 2 ∂μ := by
    have h := congrArg ENNReal.toReal (wassersteinEDist_starProjection_rpow_eq
      (by norm_num : (1 : ℝ) ≤ 2) (ℝ ∙ x) hμ')
    simp only [hof2, ← ENNReal.toReal_rpow, Real.rpow_two, ← orthoProjSpan_def] at h
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  have hint_sub : Integrable (fun v ↦ ‖v - orthoProjSpan x v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      (hμ.memLp_id.sub ((orthoProjSpan x).comp_memLp' hμ.memLp_id))
  have hint_span : Integrable (fun v ↦ ‖orthoProjSpan x v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp ((orthoProjSpan x).comp_memLp' hμ.memLp_id)
  rw [h1, h2, h3, ← integral_add hint_sub hint_span]
  refine integral_congr_ae (ae_of_all μ fun v ↦ ?_)
  have horth : ⟪v - orthoProjSpan x v, orthoProjSpan x v⟫_ℝ = 0 := by
    rw [orthoProjSpan_def, real_inner_comm]
    exact (Submodule.mem_orthogonal (ℝ ∙ x) _).mp (Submodule.sub_starProjection_mem_orthogonal v)
      _ (Submodule.starProjection_apply_mem (ℝ ∙ x) v)
  calc ‖v‖ ^ 2 = ‖(v - orthoProjSpan x v) + orthoProjSpan x v‖ ^ 2 := by rw [sub_add_cancel]
    _ = ‖v - orthoProjSpan x v‖ ^ 2 + ‖orthoProjSpan x v‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
end QuadraticAndPythagoras
end MeasureTheory

end Papers.arxiv_2501_02602

end

end
