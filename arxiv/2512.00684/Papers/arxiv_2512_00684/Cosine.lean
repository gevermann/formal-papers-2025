module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Duan, Dongmei Chen, "Cosine-Similarity
   Methods for Efficient Training and Sampling in High-Dimensional Latent Spaces",
   arXiv:2512.00684 (v1), https://arxiv.org/abs/2512.00684v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CosineSimilarity
public import PaperLib.Statistics.LinearModel.SphericalAngle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Cosine Similarity in Real Inner Product Spaces

Shared canonical definition and algebraic, geometric, and continuity properties of the cosine
similarity $\phi(x, y) = \cos(x, y) = \langle x, y \rangle / (\|x\|\,\|y\|)$ used across
Sections 3–5 and Appendix A of Xu Duan and Dongmei Chen, *Cosine-Similarity Methods for Efficient
Training and Sampling in High-Dimensional Latent Spaces* (`arXiv:2512.00684v1`).

Here `cosSimilarity` is defined as a transparent abbreviation for
`InnerProductSpace.cosineSimilarity` from `PaperLib.Analysis.InnerProductSpace.CosineSimilarity`,
recalling its core algebraic, bound, angle, scaling, and linear-isometry API alongside
`ProbabilityTheory.cosSqAngle`, continuity, and joint Borel measurability.

## Main declarations

- `cosSimilarity`, `cosSimilarity_def`, `cosSimilarity_eq_cos_angle`: cosine similarity in a real
  inner product space (abbreviating `InnerProductSpace.cosineSimilarity`) and its identification
  with `Real.cos (InnerProductGeometry.angle x y)`.
- `abs_cosSimilarity_le_one`, `cosSimilarity_mem_Icc`, `cosSimilarity_self`,
  `cosSimilarity_smul_left_of_pos`, `LinearIsometry.cosSimilarity_map`: boundedness, unit
  self-value, positive scaling, and linear isometry invariance.
- `continuousAt_cosSimilarity`, `measurable_cosSimilarity`: continuity away from `x = 0 ∨ y = 0`
  and joint Borel measurability.

## Source correspondence

- `main.tex` Section 4 (Eq. (9), Fig. 2(a)) and Section 5: `cosSimilarity`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_00684

open scoped RealInnerProductSpace

section CosineSimilarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine similarity between vectors `x` and `y` in a real inner product space, totalized to `0`
when either vector vanishes via Lean division by `0`. Abbreviation for
`InnerProductSpace.cosineSimilarity`. -/
noncomputable abbrev cosSimilarity (x y : E) : ℝ :=
  InnerProductSpace.cosineSimilarity x y

/-- Unfolding lemma for `cosSimilarity`. -/
theorem cosSimilarity_def (x y : E) :
    cosSimilarity x y = ⟪x, y⟫ / (‖x‖ * ‖y‖) :=
  InnerProductSpace.cosineSimilarity_def x y

/-- `cosSimilarity` agrees unconditionally with `Real.cos (InnerProductGeometry.angle x y)`. -/
theorem cosSimilarity_eq_cos_angle (x y : E) :
    cosSimilarity x y = Real.cos (InnerProductGeometry.angle x y) :=
  InnerProductSpace.cosineSimilarity_eq_cos_angle x y

/-- Symmetry of cosine similarity. -/
theorem cosSimilarity_comm (x y : E) : cosSimilarity x y = cosSimilarity y x :=
  InnerProductSpace.cosineSimilarity_symm x y

/-- Cosine similarity vanishes when the left argument is zero. -/
theorem cosSimilarity_zero_left (y : E) : cosSimilarity (0 : E) y = 0 :=
  InnerProductSpace.cosineSimilarity_zero_left y

/-- Cosine similarity vanishes when the right argument is zero. -/
theorem cosSimilarity_zero_right (x : E) : cosSimilarity x (0 : E) = 0 :=
  InnerProductSpace.cosineSimilarity_zero_right x

/-- Cauchy–Schwarz bound: `|cosSimilarity x y| ≤ 1`. -/
theorem abs_cosSimilarity_le_one (x y : E) : |cosSimilarity x y| ≤ 1 :=
  InnerProductSpace.abs_cosineSimilarity_le_one x y

/-- Cosine similarity lies in `[-1, 1]`. -/
theorem cosSimilarity_mem_Icc (x y : E) : cosSimilarity x y ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨InnerProductSpace.neg_one_le_cosineSimilarity x y,
    InnerProductSpace.cosineSimilarity_le_one x y⟩

/-- Lower bound `cosSimilarity x y ≥ -1`. -/
theorem neg_one_le_cosSimilarity (x y : E) : (-1 : ℝ) ≤ cosSimilarity x y :=
  InnerProductSpace.neg_one_le_cosineSimilarity x y

/-- Upper bound `cosSimilarity x y ≤ 1`. -/
theorem cosSimilarity_le_one (x y : E) : cosSimilarity x y ≤ 1 :=
  InnerProductSpace.cosineSimilarity_le_one x y

/-- Any nonzero vector has cosine similarity `1` with itself. -/
theorem cosSimilarity_self {x : E} (hx : x ≠ 0) : cosSimilarity x x = 1 :=
  InnerProductSpace.cosineSimilarity_self_of_ne_zero hx

/-- Negating the left argument negates `cosSimilarity`. -/
theorem cosSimilarity_neg_left (x y : E) : cosSimilarity (-x) y = -cosSimilarity x y :=
  InnerProductSpace.cosineSimilarity_neg_left x y

/-- Negating the right argument negates `cosSimilarity`. -/
theorem cosSimilarity_neg_right (x y : E) : cosSimilarity x (-y) = -cosSimilarity x y :=
  InnerProductSpace.cosineSimilarity_neg_right x y

/-- Positive scalar invariance in the left argument. -/
theorem cosSimilarity_smul_left_of_pos {c : ℝ} (hc : 0 < c) (x y : E) :
    cosSimilarity (c • x) y = cosSimilarity x y :=
  InnerProductSpace.cosineSimilarity_smul_left_of_pos hc x y

/-- Positive scalar invariance in the right argument. -/
theorem cosSimilarity_smul_right_of_pos {c : ℝ} (hc : 0 < c) (x y : E) :
    cosSimilarity x (c • y) = cosSimilarity x y :=
  InnerProductSpace.cosineSimilarity_smul_right_of_pos hc x y

/-- A linear isometry preserves `cosSimilarity`. -/
theorem LinearIsometry.cosSimilarity_map {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (x y : E) :
    cosSimilarity (f x) (f y) = cosSimilarity x y :=
  InnerProductSpace.cosineSimilarity_map_isometry f x y

/-- Relation to `ProbabilityTheory.cosSqAngle`: `(cosSimilarity x y) ^ 2 = cosSqAngle x y`. -/
theorem cosSimilarity_sq_eq_cosSqAngle (x y : E) :
    cosSimilarity x y ^ 2 = ProbabilityTheory.cosSqAngle x y := by
  rw [cosSimilarity_def, ProbabilityTheory.cosSqAngle_def, div_pow, mul_pow]

/-- Joint continuity of `cosSimilarity` away from `x = 0 ∨ y = 0`. -/
theorem continuousAt_cosSimilarity {p : E × E} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    ContinuousAt (fun q : E × E => cosSimilarity q.1 q.2) p := by
  simp only [cosSimilarity_def]
  refine ContinuousAt.div (continuous_fst.inner continuous_snd).continuousAt ?_ ?_
  · exact ((continuous_norm.comp continuous_fst).mul
      (continuous_norm.comp continuous_snd)).continuousAt
  · exact mul_ne_zero (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)

/-- Joint measurability of `cosSimilarity` on `E × E` when `E` is second-countable Borel. -/
theorem measurable_cosSimilarity [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] :
    Measurable (fun p : E × E => cosSimilarity p.1 p.2) := by
  simp only [cosSimilarity_def]
  refine Measurable.div (continuous_fst.inner continuous_snd).measurable ?_
  exact ((continuous_norm.comp continuous_fst).mul
    (continuous_norm.comp continuous_snd)).measurable

end CosineSimilarity

end Papers.arxiv_2512_00684
