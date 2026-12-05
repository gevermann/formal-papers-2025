module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxin Li, Shuibing He, Jiahao Guo,
   Xuechen Zhang, Xian-He Sun, Gang Chen, "CRouting: Reducing Expensive Distance Calls in
   Graph-Based Approximate Nearest Neighbor Search", arXiv:2509.00365,
   https://arxiv.org/abs/2509.00365. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CRouting Geometric Distance Estimators and Metric Transformations

This module formalizes the Euclidean, inner-product, and cosine geometry underlying
*CRouting: Reducing Expensive Distance Calls in Graph-Based Approximate Nearest Neighbor Search*
(`arXiv:2509.00365`), Sections 2.3, 3.2, 3.3, 4.2, 4.3, 5.1, and 5.4 (`main.tex`).

## Main definitions

* `Papers.arxiv_2509_00365.projOnto`, `Papers.arxiv_2509_00365.resFrom`:
  orthogonal projection onto `span {c}` and orthogonal residual (Section 2.3, Eq. 1).
* `Papers.arxiv_2509_00365.cosineEstSq`, `Papers.arxiv_2509_00365.cosineEst`:
  CRouting's Law-of-Cosines squared and unsquared distance estimators parameterized by the
  threshold angle `θ` (Sections 3.3 and 4.2).
* `Papers.arxiv_2509_00365.ipDist`, `Papers.arxiv_2509_00365.cosineDist`:
  inner-product distance and cosine distance (Section 4.3, Eq. 4).
* `Papers.arxiv_2509_00365.recallAtK`, `Papers.arxiv_2509_00365.relativeError`:
  accuracy evaluation metrics `Recall@K` and relative estimation error (Sections 5.1 and 5.4).

## Main results

* `Papers.arxiv_2509_00365.finger_dist_sq_decomp`: FINGER orthogonal residual distance
  decomposition (Section 2.3, Eq. 1, `main.tex:600-603`).
* `Papers.arxiv_2509_00365.reverse_triangle_lower_bound`,
  `Papers.arxiv_2509_00365.triangle_pruning_sound`: naive triangle-inequality lower bound
  and soundness of triangle pruning (Section 3.2, Eq. 2, `main.tex:697-702`).
* `Papers.arxiv_2509_00365.dist_eq_cosineEst_true_angle`,
  `Papers.arxiv_2509_00365.cosineEst_zero`,
  `Papers.arxiv_2509_00365.cosineEst_mono_angle`,
  `Papers.arxiv_2509_00365.cosineEst_le_dist_iff`,
  `Papers.arxiv_2509_00365.false_negative_implies_angle_lt`:
  exactness at the true angle, specialization to the triangle inequality at `θ = 0`,
  monotonicity of pruning in `θ ∈ [0, π]`, and exact characterization of false-negative pruning
  errors (`∠ n c q < θ`, Sections 3.3 and 4.2, `main.tex:710-713, 801-834`).
* `Papers.arxiv_2509_00365.dist_sq_eq_of_ipDist`,
  `Papers.arxiv_2509_00365.cosineDist_eq_ipDist_of_norm_eq_one`,
  `Papers.arxiv_2509_00365.dist_le_iff_cosineDist_le_of_norm_eq_one`,
  `Papers.arxiv_2509_00365.cosineEst_via_ipDist`:
  exact transformation between Euclidean, inner-product, and cosine distances (Section 4.3,
  Eq. 4, `main.tex:902-921`).
-/

public section

namespace Papers.arxiv_2509_00365

open Real
open scoped RealInnerProductSpace

section PseudoMetricGeometry

variable {E : Type*} [PseudoMetricSpace E]

/-! ### Naive Triangle-Inequality Lower Bound (Section 3.2, Eq. 2) -/

/-- Equation (2) (`main.tex:697-699`, Section 3.2): the reverse triangle inequality gives the
naive lower bound `|dist c n - dist c q| ≤ dist n q` in `△ c n q`. -/
theorem reverse_triangle_lower_bound (c n q : E) :
    |dist c n - dist c q| ≤ dist n q := by
  simpa [dist_comm c n, dist_comm c q] using abs_dist_sub_le n q c

/-- Soundness of triangle-inequality pruning (`main.tex:701-702`, Section 3.2): whenever the
reverse triangle lower bound is at least `ub`, the exact distance `dist n q` is not strictly
less than `ub`. -/
theorem triangle_pruning_sound {c n q : E} {ub : ℝ}
    (h : ub ≤ |dist c n - dist c q|) : ¬ dist n q < ub := by
  have hle : ub ≤ dist n q := h.trans (reverse_triangle_lower_bound c n q)
  exact not_lt.mpr hle

/-- Strict-inequality variant of triangle-inequality pruning (`main.tex:701-702`): if
`|dist c n - dist c q| > ub`, then `dist n q > ub`. -/
theorem triangle_pruning_sound_strict {c n q : E} {ub : ℝ}
    (h : ub < |dist c n - dist c q|) : ub < dist n q :=
  lt_of_lt_of_le h (reverse_triangle_lower_bound c n q)

/-! ### Cosine Theorem Distance Estimator (Sections 3.3 and 4.2) -/

/-- Squared distance estimate in `△ c n q` produced by the Law of Cosines with representative
angle `θ` (`main.tex:710-713, 753-755, 801-810`). -/
noncomputable def cosineEstSq (θ : ℝ) (c n q : E) : ℝ :=
  dist c n ^ 2 + dist c q ^ 2 - 2 * dist c n * dist c q * Real.cos θ

/-- CRouting's Law-of-Cosines distance estimate `appx_dist(n, q)` using pre-stored `dist c n`,
computed `dist c q`, and representative angle `θ` (`main.tex:710-713, 801-810, 883`). -/
noncomputable def cosineEst (θ : ℝ) (c n q : E) : ℝ :=
  Real.sqrt (cosineEstSq θ c n q)

/-- The squared cosine estimate is always at least `(dist c n - dist c q) ^ 2`. -/
theorem sq_sub_le_cosineEstSq (θ : ℝ) (c n q : E) :
    (dist c n - dist c q) ^ 2 ≤ cosineEstSq θ c n q := by
  unfold cosineEstSq
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hnn : 0 ≤ 2 * dist c n * dist c q := by positivity
  nlinarith

/-- The squared cosine estimate is always at most `(dist c n + dist c q) ^ 2`. -/
theorem cosineEstSq_le_sq_add (θ : ℝ) (c n q : E) :
    cosineEstSq θ c n q ≤ (dist c n + dist c q) ^ 2 := by
  unfold cosineEstSq
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hnn : 0 ≤ 2 * dist c n * dist c q := by positivity
  nlinarith

/-- Non-negativity of the radicand `cosineEstSq θ c n q` (ensuring `Real.sqrt` is never
evaluated on a negative input). -/
theorem cosineEstSq_nonneg (θ : ℝ) (c n q : E) : 0 ≤ cosineEstSq θ c n q :=
  (sq_nonneg (dist c n - dist c q)).trans (sq_sub_le_cosineEstSq θ c n q)

/-- Non-negativity of CRouting's cosine distance estimate. -/
theorem cosineEst_nonneg (θ : ℝ) (c n q : E) : 0 ≤ cosineEst θ c n q :=
  Real.sqrt_nonneg _

/-- Squaring `cosineEst` recovers `cosineEstSq` identically. -/
theorem sq_cosineEst (θ : ℝ) (c n q : E) : cosineEst θ c n q ^ 2 = cosineEstSq θ c n q :=
  Real.sq_sqrt (cosineEstSq_nonneg θ c n q)

/-- At `θ = 0`, CRouting's cosine estimator reduces identically to the naive triangle-inequality
lower bound `|dist c n - dist c q|` (Equation 2, `main.tex:697-699`). -/
theorem cosineEst_zero (c n q : E) :
    cosineEst 0 c n q = |dist c n - dist c q| := by
  unfold cosineEst cosineEstSq
  have hsq : dist c n ^ 2 + dist c q ^ 2 - 2 * dist c n * dist c q * Real.cos 0 =
      (dist c n - dist c q) ^ 2 := by
    rw [Real.cos_zero]
    ring
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- At orthogonality `θ = π / 2`, CRouting's cosine estimator equals the Pythagorean estimate
`√(dist c n ^ 2 + dist c q ^ 2)` (`main.tex:727`). -/
theorem cosineEst_pi_div_two (c n q : E) :
    cosineEst (Real.pi / 2) c n q = Real.sqrt (dist c n ^ 2 + dist c q ^ 2) := by
  unfold cosineEst cosineEstSq
  rw [Real.cos_pi_div_two]
  ring_nf

/-- At `θ = π`, CRouting's cosine estimator equals the triangle-inequality upper bound
`dist c n + dist c q`. -/
theorem cosineEst_pi (c n q : E) :
    cosineEst Real.pi c n q = dist c n + dist c q := by
  unfold cosineEst cosineEstSq
  have hsq : dist c n ^ 2 + dist c q ^ 2 - 2 * dist c n * dist c q * Real.cos Real.pi =
      (dist c n + dist c q) ^ 2 := by
    rw [Real.cos_pi]
    ring
  rw [hsq, Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)]

/-- Universal lower bound: CRouting's cosine estimator is always at least as tight as the naive
triangle-inequality lower bound (Sections 3.2–3.3, `main.tex:705-712`). -/
theorem abs_sub_le_cosineEst (θ : ℝ) (c n q : E) :
    |dist c n - dist c q| ≤ cosineEst θ c n q := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_sub_le_cosineEstSq θ c n q)

/-- Universal upper bound: CRouting's cosine estimator never exceeds `dist c n + dist c q`. -/
theorem cosineEst_le_add (θ : ℝ) (c n q : E) :
    cosineEst θ c n q ≤ dist c n + dist c q := by
  rw [← Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)]
  exact Real.sqrt_le_sqrt (cosineEstSq_le_sq_add θ c n q)

/-- Monotonicity of CRouting's distance estimator in the pruning threshold `θ ∈ [0, π]`
(`main.tex:808-810`, Section 4.2): larger threshold angles yield larger estimated distances. -/
theorem cosineEst_mono_angle {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ Real.pi)
    (c n q : E) : cosineEst θ₁ c n q ≤ cosineEst θ₂ c n q := by
  apply Real.sqrt_le_sqrt
  unfold cosineEstSq
  have hcos : Real.cos θ₂ ≤ Real.cos θ₁ :=
    Real.strictAntiOn_cos.antitoneOn ⟨h₁, h₁₂.trans h₂⟩ ⟨h₁.trans h₁₂, h₂⟩ h₁₂
  have hnn : 0 ≤ 2 * dist c n * dist c q := by positivity
  nlinarith

/-- Monotonicity of the pruning region (`main.tex:808-810`): any neighbor pruned under threshold
`θ₁` is also pruned under any larger threshold `θ₂ ∈ [θ₁, π]`. -/
theorem pruning_region_mono {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ Real.pi)
    {c n q : E} {ub : ℝ} (hprune : ub ≤ cosineEst θ₁ c n q) :
    ub ≤ cosineEst θ₂ c n q :=
  hprune.trans (cosineEst_mono_angle h₁ h₁₂ h₂ c n q)

end PseudoMetricGeometry

section MetricGeometry

variable {E : Type*} [MetricSpace E]

/-- Strict monotonicity of CRouting's distance estimator in `θ ∈ [0, π]` for non-degenerate
triangles (`n ≠ c` and `q ≠ c`). -/
theorem cosineEst_strictMono_angle {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₁₂ : θ₁ < θ₂) (h₂ : θ₂ ≤ Real.pi)
    {c n q : E} (hn : n ≠ c) (hq : q ≠ c) :
    cosineEst θ₁ c n q < cosineEst θ₂ c n q := by
  apply Real.sqrt_lt_sqrt (cosineEstSq_nonneg θ₁ c n q)
  unfold cosineEstSq
  have hcos : Real.cos θ₂ < Real.cos θ₁ :=
    Real.strictAntiOn_cos ⟨h₁, h₁₂.le.trans h₂⟩ ⟨h₁.trans h₁₂.le, h₂⟩ h₁₂
  have hdn : 0 < dist c n := dist_pos.mpr hn.symm
  have hdq : 0 < dist c q := dist_pos.mpr hq.symm
  have hpos : 0 < 2 * dist c n * dist c q := by positivity
  nlinarith

end MetricGeometry

section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Orthogonal Projection Decomposition (FINGER, Section 2.3, Eq. 1) -/

/-- Orthogonal projection of `x` onto the line spanned by `c` (Section 2.3, `main.tex:599-603`). -/
noncomputable def projOnto (c x : E) : E :=
  (ℝ ∙ c).starProjection x

/-- Orthogonal residual `x - projOnto c x` of `x` relative to `c`
(Section 2.3, `main.tex:599-603`). -/
noncomputable def resFrom (c x : E) : E :=
  x - projOnto c x

/-- Signed projection coefficient `⟪c, x⟫ / ‖c‖ ^ 2` along `c`. -/
noncomputable def projCoeff (c x : E) : ℝ :=
  ⟪c, x⟫ / ‖c‖ ^ 2

/-- Closed-form formula `projOnto c x = (⟪c, x⟫ / ‖c‖ ^ 2) • c`. -/
theorem projOnto_eq_smul (c x : E) : projOnto c x = projCoeff c x • c := by
  simpa [projOnto, projCoeff] using Submodule.starProjection_singleton (𝕜 := ℝ) (v := c) x

/-- Every vector decomposes as `x = projOnto c x + resFrom c x`. -/
theorem projOnto_add_resFrom (c x : E) : projOnto c x + resFrom c x = x := by
  simp [resFrom]

/-- The orthogonal residual `resFrom c x` is orthogonal to `projOnto c y`. -/
theorem inner_projOnto_resFrom (c x y : E) : ⟪projOnto c x, resFrom c y⟫ = 0 := by
  have hmem : projOnto c x ∈ (ℝ ∙ c) := by
    rw [projOnto_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c)
  have horth : resFrom c y ∈ (ℝ ∙ c)ᗮ := by
    rw [resFrom]
    exact Submodule.sub_starProjection_mem_orthogonal y
  exact (Submodule.mem_orthogonal (ℝ ∙ c) (resFrom c y)).mp horth (projOnto c x) hmem

/-- Norm ratio formula for the projection coefficient (`main.tex:605`): for `c ≠ 0`,
`‖projOnto c n‖ / ‖c‖ = |projCoeff c n|`. -/
theorem norm_projOnto_div_norm {c : E} (hc : c ≠ 0) (n : E) :
    ‖projOnto c n‖ / ‖c‖ = |projCoeff c n| := by
  rw [projOnto_eq_smul, norm_smul, Real.norm_eq_abs]
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp [hcn]

/-- Equation (1) (`main.tex:600-603`, Section 2.3): FINGER orthogonal decomposition of the squared
Euclidean distance between query `q` and neighbor `n` relative to current node `c`:
`‖q - n‖ ^ 2 = ‖q_proj - n_proj‖ ^ 2 + ‖q_res‖ ^ 2 + ‖n_res‖ ^ 2 - 2 * ⟪q_res, n_res⟫`. -/
theorem finger_dist_sq_decomp (c n q : E) :
    ‖q - n‖ ^ 2 =
      ‖projOnto c q - projOnto c n‖ ^ 2 + ‖resFrom c q‖ ^ 2 + ‖resFrom c n‖ ^ 2 -
        2 * ⟪resFrom c q, resFrom c n⟫ := by
  have hsplit : q - n = (projOnto c q - projOnto c n) + (resFrom c q - resFrom c n) := by
    simp only [resFrom]
    abel
  have horth : ⟪projOnto c q - projOnto c n, resFrom c q - resFrom c n⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_projOnto_resFrom, inner_projOnto_resFrom,
      inner_projOnto_resFrom, inner_projOnto_resFrom]
    ring
  calc
    ‖q - n‖ ^ 2
        = ‖(projOnto c q - projOnto c n) + (resFrom c q - resFrom c n)‖ ^ 2 := by rw [hsplit]
    _ = ‖projOnto c q - projOnto c n‖ ^ 2 + ‖resFrom c q - resFrom c n‖ ^ 2 := by
        rw [norm_add_sq_real, horth]
        ring
    _ = ‖projOnto c q - projOnto c n‖ ^ 2 +
          (‖resFrom c q‖ ^ 2 - 2 * ⟪resFrom c q, resFrom c n⟫ + ‖resFrom c n‖ ^ 2) := by
        rw [norm_sub_sq_real (resFrom c q) (resFrom c n)]
    _ = ‖projOnto c q - projOnto c n‖ ^ 2 + ‖resFrom c q‖ ^ 2 + ‖resFrom c n‖ ^ 2 -
          2 * ⟪resFrom c q, resFrom c n⟫ := by ring

/-! ### Exact Law of Cosines, Pruning Soundness, and False-Negative Characterization -/

/-- Exact Law of Cosines in `△ c n q` (`main.tex:711-712`): evaluating `cosineEstSq` at the true
angle `InnerProductGeometry.angle (n - c) (q - c)` recovers `dist n q ^ 2` exactly. -/
theorem dist_sq_eq_cosineEstSq_true_angle (c n q : E) :
    dist n q ^ 2 = cosineEstSq (InnerProductGeometry.angle (n - c) (q - c)) c n q := by
  have h :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle n c q
  have hangle : EuclideanGeometry.angle n c q = InnerProductGeometry.angle (n - c) (q - c) := rfl
  rw [hangle, dist_comm n c, dist_comm q c] at h
  unfold cosineEstSq
  linarith [sq (dist n q), sq (dist c n), sq (dist c q)]

/-- Evaluating CRouting's cosine estimator at the true angle `∠ n c q` recovers `dist n q`
exactly (`main.tex:711-712`). -/
theorem dist_eq_cosineEst_true_angle (c n q : E) :
    dist n q = cosineEst (InnerProductGeometry.angle (n - c) (q - c)) c n q := by
  unfold cosineEst
  rw [← dist_sq_eq_cosineEstSq_true_angle c n q, Real.sqrt_sq dist_nonneg]

/-- Exact characterization of when `cosineEst θ c n q` is a valid lower bound on `dist n q`
(`main.tex:808-810, 826-834`): for `n ≠ c`, `q ≠ c`, and `θ ∈ [0, π]`,
`cosineEst θ c n q ≤ dist n q ↔ θ ≤ ∠ n c q`. -/
theorem cosineEst_le_dist_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {c n q : E} (hn : n ≠ c) (hq : q ≠ c) :
    cosineEst θ c n q ≤ dist n q ↔ θ ≤ InnerProductGeometry.angle (n - c) (q - c) := by
  set φ := InnerProductGeometry.angle (n - c) (q - c)
  have hφ0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg _ _
  have hφpi : φ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hdn : 0 < dist c n := dist_pos.mpr hn.symm
  have hdq : 0 < dist c q := dist_pos.mpr hq.symm
  have hpos : 0 < 2 * dist c n * dist c q := by positivity
  have hsq_iff : cosineEst θ c n q ≤ dist n q ↔ cosineEstSq θ c n q ≤ dist n q ^ 2 := by
    constructor
    · intro h
      rw [← sq_cosineEst]
      exact pow_le_pow_left₀ (cosineEst_nonneg _ _ _ _) h 2
    · intro h
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt h
  rw [hsq_iff, dist_sq_eq_cosineEstSq_true_angle c n q]
  unfold cosineEstSq
  have hcos_iff :
      dist c n ^ 2 + dist c q ^ 2 - 2 * dist c n * dist c q * Real.cos θ ≤
        dist c n ^ 2 + dist c q ^ 2 - 2 * dist c n * dist c q * Real.cos φ ↔
      Real.cos φ ≤ Real.cos θ := by
    constructor <;> intro h <;> nlinarith
  rw [hcos_iff]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hφ0, hφpi⟩ ⟨hθ0, hθpi⟩

/-- Soundness of cosine pruning whenever the true angle is at least the threshold `θ`:
no positive node (`dist n q < ub`) can be pruned (`main.tex:804-810`). -/
theorem cosine_pruning_sound_of_angle_ge {θ : ℝ} (hθ0 : 0 ≤ θ)
    {c n q : E} {ub : ℝ}
    (hangle : θ ≤ InnerProductGeometry.angle (n - c) (q - c))
    (hprune : ub ≤ cosineEst θ c n q) :
    ub ≤ dist n q := by
  have hle : cosineEst θ c n q ≤ dist n q := by
    rw [dist_eq_cosineEst_true_angle c n q]
    exact cosineEst_mono_angle hθ0 hangle (InnerProductGeometry.angle_le_pi _ _) c n q
  exact hprune.trans hle

/-- Characterization of false-negative pruning errors (Section 4.2, Figure `fig:corrective`,
`main.tex:826-834`): if CRouting prunes a neighbor `n` (`ub ≤ cosineEst θ c n q`) whose true
distance is strictly below `ub` (`dist n q < ub`), then necessarily `∠ n c q < θ` (the neighbor
lies closely aligned with the query direction). -/
theorem false_negative_implies_angle_lt {θ : ℝ} (hθ0 : 0 ≤ θ)
    {c n q : E} {ub : ℝ}
    (hprune : ub ≤ cosineEst θ c n q) (hpos : dist n q < ub) :
    InnerProductGeometry.angle (n - c) (q - c) < θ := by
  by_contra hge
  push Not at hge
  have hle : ub ≤ dist n q := cosine_pruning_sound_of_angle_ge hθ0 hge hprune
  exact not_lt.mpr hle hpos

/-- Exact squared-distance estimation error of CRouting's cosine estimator
(`main.tex:808-810, 834`). -/
theorem cosineEst_sq_error_eq (θ : ℝ) (c n q : E) :
    |cosineEst θ c n q ^ 2 - dist n q ^ 2| =
      2 * dist c n * dist c q *
        |Real.cos (InnerProductGeometry.angle (n - c) (q - c)) - Real.cos θ| := by
  rw [sq_cosineEst, dist_sq_eq_cosineEstSq_true_angle c n q]
  unfold cosineEstSq
  have hdiff :
      dist c n ^ 2 + dist c q ^ 2 - 2 * dist c n * dist c q * Real.cos θ -
        (dist c n ^ 2 + dist c q ^ 2 -
          2 * dist c n * dist c q *
            Real.cos (InnerProductGeometry.angle (n - c) (q - c))) =
      (2 * dist c n * dist c q) *
        (Real.cos (InnerProductGeometry.angle (n - c) (q - c)) - Real.cos θ) := by
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]

/-- For a neighbor with true angle `∠ n c q ≤ θ₁ ≤ θ₂ ≤ π`, the overestimation error
`cosineEst θ - dist n q` is monotonically non-decreasing in the threshold angle `θ`
(`main.tex:809-810`). -/
theorem overestimation_error_mono {θ₁ θ₂ : ℝ} {c n q : E}
    (hφ : InnerProductGeometry.angle (n - c) (q - c) ≤ θ₁)
    (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ Real.pi) :
    cosineEst θ₁ c n q - dist n q ≤ cosineEst θ₂ c n q - dist n q := by
  have h₁ : 0 ≤ θ₁ := (InnerProductGeometry.angle_nonneg _ _).trans hφ
  linarith [cosineEst_mono_angle h₁ h₁₂ h₂ c n q]

/-! ### Inner-Product and Cosine Distance Transformations (Section 4.3, Eq. 4) -/

/-- Inner-product distance `IPDist(c, q) = 1 - ⟪c, q⟫` (Section 4.3, `main.tex:906`). -/
noncomputable def ipDist (c q : E) : ℝ :=
  1 - ⟪c, q⟫

/-- Cosine distance `CosineDist(c, q) = 1 - cos(angle c q)` (Section 4.3, `main.tex:920`). -/
noncomputable def cosineDist (c q : E) : ℝ :=
  1 - Real.cos (InnerProductGeometry.angle c q)

/-- Geometric expression `IPDist(c, q) = 1 - ‖c‖ ‖q‖ cos(angle c q)` (`main.tex:906`). -/
theorem ipDist_eq_one_sub_mul_cos (c q : E) :
    ipDist c q = 1 - ‖c‖ * ‖q‖ * Real.cos (InnerProductGeometry.angle c q) := by
  unfold ipDist
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm c q
  linarith

/-- Equation (4) (`main.tex:908-914`, Section 4.3): exact transformation between squared
Euclidean distance and inner-product distance:
`dist c q ^ 2 = ‖c‖ ^ 2 + ‖q‖ ^ 2 + 2 * ipDist c q - 2`. -/
theorem dist_sq_eq_of_ipDist (c q : E) :
    dist c q ^ 2 = ‖c‖ ^ 2 + ‖q‖ ^ 2 + 2 * ipDist c q - 2 := by
  unfold ipDist
  rw [dist_eq_norm, norm_sub_sq_real]
  ring

/-- Squared Euclidean distance in terms of norms and cosine of the angle (`main.tex:910`). -/
theorem dist_sq_eq_norm_sq_sub_two_mul_cos (c q : E) :
    dist c q ^ 2 =
      ‖c‖ ^ 2 + ‖q‖ ^ 2 - 2 * ‖c‖ * ‖q‖ * Real.cos (InnerProductGeometry.angle c q) := by
  rw [dist_sq_eq_of_ipDist, ipDist_eq_one_sub_mul_cos]
  ring

/-- On unit-normalized vectors (`‖c‖ = 1`, `‖q‖ = 1`), cosine distance coincides with
inner-product distance (`main.tex:920`). -/
theorem cosineDist_eq_ipDist_of_norm_eq_one {c q : E} (hc : ‖c‖ = 1) (hq : ‖q‖ = 1) :
    cosineDist c q = ipDist c q := by
  rw [ipDist_eq_one_sub_mul_cos, hc, hq]
  unfold cosineDist
  ring

/-- On unit-normalized vectors (`‖c‖ = 1`, `‖q‖ = 1`), squared Euclidean distance equals
`2 * cosineDist c q` (`main.tex:920`). -/
theorem dist_sq_eq_two_mul_cosineDist_of_norm_eq_one {c q : E} (hc : ‖c‖ = 1) (hq : ‖q‖ = 1) :
    dist c q ^ 2 = 2 * cosineDist c q := by
  rw [dist_sq_eq_of_ipDist, ← cosineDist_eq_ipDist_of_norm_eq_one hc hq, hc, hq]
  ring

/-- On unit-normalized vectors (`‖c‖ = 1`, `‖q‖ = 1`), squared Euclidean distance equals
`2 * ipDist c q`. -/
theorem dist_sq_eq_two_mul_ipDist_of_norm_eq_one {c q : E} (hc : ‖c‖ = 1) (hq : ‖q‖ = 1) :
    dist c q ^ 2 = 2 * ipDist c q := by
  rw [dist_sq_eq_of_ipDist, hc, hq]
  ring

/-- Order equivalence of Euclidean distance and cosine distance on unit-normalized vectors
(`main.tex:920`). -/
theorem dist_le_iff_cosineDist_le_of_norm_eq_one {x y q : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) :
    dist x q ≤ dist y q ↔ cosineDist x q ≤ cosineDist y q := by
  have hsq : dist x q ≤ dist y q ↔ dist x q ^ 2 ≤ dist y q ^ 2 := by
    constructor
    · intro h
      exact pow_le_pow_left₀ dist_nonneg h 2
    · intro h
      have h' := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h'
  rw [hsq, dist_sq_eq_two_mul_cosineDist_of_norm_eq_one hx hq,
    dist_sq_eq_two_mul_cosineDist_of_norm_eq_one hy hq]
  constructor <;> intro h <;> linarith

/-- Order equivalence of Euclidean distance and inner-product distance on unit-normalized vectors
(`main.tex:920`). -/
theorem dist_le_iff_ipDist_le_of_norm_eq_one {x y q : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) :
    dist x q ≤ dist y q ↔ ipDist x q ≤ ipDist y q := by
  rw [dist_le_iff_cosineDist_le_of_norm_eq_one hx hy hq,
    cosineDist_eq_ipDist_of_norm_eq_one hx hq,
    cosineDist_eq_ipDist_of_norm_eq_one hy hq]

/-- Exact recovery of CRouting's Euclidean cosine estimator from precomputed norms `‖c‖, ‖n‖`,
one-time query norm `‖q‖`, and inner-product distances `ipDist c n`, `ipDist c q`
(Section 4.3, `main.tex:904-919`). -/
theorem cosineEst_via_ipDist (θ : ℝ) (c n q : E) :
    cosineEst θ c n q =
      Real.sqrt
        ((‖c‖ ^ 2 + ‖n‖ ^ 2 + 2 * ipDist c n - 2) +
          (‖c‖ ^ 2 + ‖q‖ ^ 2 + 2 * ipDist c q - 2) -
          2 * Real.sqrt (‖c‖ ^ 2 + ‖n‖ ^ 2 + 2 * ipDist c n - 2) *
            Real.sqrt (‖c‖ ^ 2 + ‖q‖ ^ 2 + 2 * ipDist c q - 2) * Real.cos θ) := by
  unfold cosineEst cosineEstSq
  rw [← dist_sq_eq_of_ipDist c n, ← dist_sq_eq_of_ipDist c q,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]

end InnerProductGeometry

section EvaluationMetrics

/-! ### Evaluation Metrics (Sections 5.1 and 5.4) -/

/-- `Recall@K = |T ∩ R| / K` comparing approximate result set `T` against true `K`-nearest
neighbor set `R` (Section 5.1, `main.tex:996-998`). -/
noncomputable def recallAtK {V : Type*} [DecidableEq V] (K : ℕ) (T R : Finset V) : ℝ :=
  ((T ∩ R).card : ℝ) / K

/-- `Recall@K` is always non-negative. -/
theorem recallAtK_nonneg {V : Type*} [DecidableEq V] (K : ℕ) (T R : Finset V) :
    0 ≤ recallAtK K T R := by
  unfold recallAtK
  positivity

/-- Whenever `T` and `R` are disjoint, `Recall@K = 0`. -/
theorem recallAtK_eq_zero_of_disjoint {V : Type*} [DecidableEq V] (K : ℕ)
    {T R : Finset V} (h : Disjoint T R) : recallAtK K T R = 0 := by
  unfold recallAtK
  rw [Finset.disjoint_iff_inter_eq_empty.mp h]
  simp

/-- Whenever `|R| = K` and `0 < K`, `Recall@K ≤ 1`. -/
theorem recallAtK_le_one {V : Type*} [DecidableEq V] {K : ℕ} (hK : 0 < K)
    (T R : Finset V) (hR : R.card = K) : recallAtK K T R ≤ 1 := by
  unfold recallAtK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [div_le_one hKpos]
  have hcard : (T ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
  rw [hR] at hcard
  exact_mod_cast hcard

/-- Whenever `|R| = K` and `0 < K`, `Recall@K = 1` if and only if `R ⊆ T`. -/
theorem recallAtK_eq_one_iff {V : Type*} [DecidableEq V] {K : ℕ} (hK : 0 < K)
    (T R : Finset V) (hR : R.card = K) :
    recallAtK K T R = 1 ↔ R ⊆ T := by
  unfold recallAtK
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK)
  rw [div_eq_one_iff_eq hKne]
  constructor
  · intro h
    have hcard : (T ∩ R).card = R.card := by
      rw [hR]
      exact_mod_cast h
    have heq : T ∩ R = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_inter.mp hx).1
  · intro hsub
    have heq : T ∩ R = R := Finset.inter_eq_right.mpr hsub
    rw [heq, hR]

/-- Relative distance estimation error `e = |D_true - D_estimated| / D_true`
(Section 5.4, `main.tex:1141`). -/
noncomputable def relativeError (dTrue dEst : ℝ) : ℝ :=
  |dTrue - dEst| / dTrue

/-- Relative error is non-negative whenever `0 ≤ dTrue`. -/
theorem relativeError_nonneg {dTrue : ℝ} (h : 0 ≤ dTrue) (dEst : ℝ) :
    0 ≤ relativeError dTrue dEst := by
  unfold relativeError
  exact div_nonneg (abs_nonneg _) h

/-- Exact formula for the relative estimation error of CRouting's cosine estimator in terms of
the cosine discrepancy `|cos (∠ n c q) - cos θ|` (`main.tex:1141`). -/
theorem relativeError_cosineEst_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : ℝ) {c n q : E} (hnq : n ≠ q) :
    relativeError (dist n q) (cosineEst θ c n q) =
      (2 * dist c n * dist c q *
        |Real.cos (InnerProductGeometry.angle (n - c) (q - c)) - Real.cos θ|) /
        (dist n q * (dist n q + cosineEst θ c n q)) := by
  unfold relativeError
  have hdnq : 0 < dist n q := dist_pos.mpr hnq
  have hsum : 0 < dist n q + cosineEst θ c n q :=
    add_pos_of_pos_of_nonneg hdnq (cosineEst_nonneg θ c n q)
  have hdiff :
      |dist n q - cosineEst θ c n q| * (dist n q + cosineEst θ c n q) =
        |cosineEst θ c n q ^ 2 - dist n q ^ 2| := by
    rw [← abs_of_pos hsum, ← abs_mul]
    have hmul :
        (dist n q - cosineEst θ c n q) * (dist n q + cosineEst θ c n q) =
          -(cosineEst θ c n q ^ 2 - dist n q ^ 2) := by
      ring
    rw [hmul, abs_neg]
  rw [← cosineEst_sq_error_eq θ c n q, ← hdiff]
  have hsum_ne : dist n q + cosineEst θ c n q ≠ 0 := hsum.ne'
  have hdnq_ne : dist n q ≠ 0 := hdnq.ne'
  field_simp [hsum_ne, hdnq_ne]

end EvaluationMetrics

end Papers.arxiv_2509_00365

end
