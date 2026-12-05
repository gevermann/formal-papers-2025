module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh R. Agrawal, Haejoon Lee, Dimitra
   Panagou, "Reformulations of Quadratic Programs for Lipschitz Continuity", arXiv:2508.18530v1,
   https://arxiv.org/abs/2508.18530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed-Form Euclidean Ball Projection and Parametric Lipschitz Regularity

Closed-form metric projection onto closed balls in real inner product spaces, quadratic variational
optimality and uniqueness on origin-centered and translated balls, nonexpansiveness in the target
vector and $1$-Lipschitz dependence on the radius, and parametric Lipschitz and local Lipschitz
regularity of state-dependent ball-constrained quadratic programs, formalizing the closed-form
second-order cone reformulation and Appendix Lemma 2 of Devansh R. Agrawal, Haejoon Lee, and
Dimitra Panagou, *"Reformulations of Quadratic Programs for Lipschitz Continuity"*
(`arXiv:2508.18530v1`) under standard Lean axioms.

## Main declarations

- **Closed-form origin-ball projection**:
  - `Papers.arxiv_2508_18530.ballProj`, `Papers.arxiv_2508_18530.ballProj_def`,
    `Papers.arxiv_2508_18530.ballProj_zero_right`,
    `Papers.arxiv_2508_18530.ballProj_zero_left`.
  - `Papers.arxiv_2508_18530.ballProj_eq_self_of_norm_le`,
    `Papers.arxiv_2508_18530.ballProj_eq_smul_of_lt_norm`,
    `Papers.arxiv_2508_18530.ballProj_eq_ite`.
  - `Papers.arxiv_2508_18530.norm_ballProj_eq_min`,
    `Papers.arxiv_2508_18530.norm_ballProj_le`,
    `Papers.arxiv_2508_18530.ballProj_mem_closedBall`.
- **Variational optimality and uniqueness**:
  - `Papers.arxiv_2508_18530.inner_sub_ballProj_nonpos`,
    `Papers.arxiv_2508_18530.norm_sub_sq_ge_ballProj`,
    `Papers.arxiv_2508_18530.norm_ballProj_sub_sq_le`,
    `Papers.arxiv_2508_18530.eq_ballProj_of_norm_sub_sq_le`.
  - `Papers.arxiv_2508_18530.isBallMinimizer_iff_eq_ballProj`,
    `Papers.arxiv_2508_18530.existsUnique_ballMinimizer`,
    `Papers.arxiv_2508_18530.isShiftedBallMinimizer_iff_eq`.
- **Nonexpansiveness, radius Lipschitzness, and parametric Lipschitz continuity**:
  - `Papers.arxiv_2508_18530.norm_ballProj_sub_ballProj_le`,
    `Papers.arxiv_2508_18530.norm_ballProj_sub_ballProj_radius_le`,
    `Papers.arxiv_2508_18530.norm_ballProj_sub_le_add`.
  - `Papers.arxiv_2508_18530.lipschitzOnWith_ballProj`,
    `Papers.arxiv_2508_18530.ballProj_unique_minimizer_and_lipschitz`,
    `Papers.arxiv_2508_18530.locallyLipschitzOn_ballProj`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.18530v1`):

- `\label{eqn:socp_r}`, `\label{eq:analytic_sol}`:
  `Papers.arxiv_2508_18530.ballProj`,
  `Papers.arxiv_2508_18530.ballProj_eq_self_of_norm_le`,
  `Papers.arxiv_2508_18530.ballProj_eq_smul_of_lt_norm`,
  `Papers.arxiv_2508_18530.ballProj_eq_ite`,
  `Papers.arxiv_2508_18530.isBallMinimizer_iff_eq_ballProj`,
  `Papers.arxiv_2508_18530.existsUnique_ballMinimizer`,
  `Papers.arxiv_2508_18530.isShiftedBallMinimizer_iff_eq`.
- `\label{lemma:projection_1}`, `\label{eqn:vx}`:
  `Papers.arxiv_2508_18530.norm_ballProj_eq_min`,
  `Papers.arxiv_2508_18530.norm_ballProj_le`,
  `Papers.arxiv_2508_18530.ballProj_mem_closedBall`,
  `Papers.arxiv_2508_18530.inner_sub_ballProj_nonpos`,
  `Papers.arxiv_2508_18530.norm_sub_sq_ge_ballProj`,
  `Papers.arxiv_2508_18530.norm_ballProj_sub_ballProj_le`,
  `Papers.arxiv_2508_18530.norm_ballProj_sub_ballProj_radius_le`,
  `Papers.arxiv_2508_18530.norm_ballProj_sub_le_add`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_ballProj`,
  `Papers.arxiv_2508_18530.ballProj_unique_minimizer_and_lipschitz`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_ballProj`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open scoped NNReal Topology

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Closed-form origin-ball projection -/

/-- Closed-form radial projection of `v : E` onto the origin-centered closed ball of radius `r`,
defined by $\min(r, \|v\|)\,(\|v\|^{-1} v)$ with the convention $0^{-1} \cdot 0 = 0$ at $v = 0$. -/
@[expose] noncomputable def ballProj (r : ℝ) (v : E) : E :=
  min r ‖v‖ • (‖v‖⁻¹ • v)

/-- Definitional expansion of `ballProj`. -/
theorem ballProj_def (r : ℝ) (v : E) :
    ballProj r v = min r ‖v‖ • (‖v‖⁻¹ • v) :=
  rfl

/-- Projecting the zero vector onto any origin-centered ball yields `0`. -/
@[simp, grind =]
theorem ballProj_zero_right (r : ℝ) : ballProj r (0 : E) = 0 := by
  simp [ballProj]

/-- Projecting onto the closed ball of radius `0` around the origin yields `0`. -/
@[simp, grind =]
theorem ballProj_zero_left (v : E) : ballProj 0 v = 0 := by
  simp [ballProj]

/-- When `‖v‖ ≤ r`, `ballProj r v` fixes `v`. -/
theorem ballProj_eq_self_of_norm_le {r : ℝ} {v : E} (hv : ‖v‖ ≤ r) :
    ballProj r v = v := by
  rw [ballProj_def, min_eq_right hv, smul_smul]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]

/-- When `r < ‖v‖`, `ballProj r v` rescales `v` radially to `(r / ‖v‖) • v`. -/
theorem ballProj_eq_smul_of_lt_norm {r : ℝ} {v : E} (hr : r < ‖v‖) :
    ballProj r v = (r / ‖v‖) • v := by
  rw [ballProj_def, min_eq_left hr.le, smul_smul, div_eq_mul_inv]

/-- Piecewise form of `ballProj r v` depending on whether `‖v‖ ≤ r`. -/
theorem ballProj_eq_ite {r : ℝ} {v : E} :
    ballProj r v = if ‖v‖ ≤ r then v else (r / ‖v‖) • v := by
  split_ifs with h
  · exact ballProj_eq_self_of_norm_le h
  · exact ballProj_eq_smul_of_lt_norm (lt_of_not_ge h)

/-- For `0 ≤ r`, the norm of `ballProj r v` equals `min r ‖v‖`. -/
theorem norm_ballProj_eq_min {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ‖ballProj r v‖ = min r ‖v‖ := by
  rcases le_or_gt ‖v‖ r with hv | hrv
  · rw [ballProj_eq_self_of_norm_le hv, min_eq_right hv]
  · have hv_pos : 0 < ‖v‖ := hr.trans_lt hrv
    rw [ballProj_eq_smul_of_lt_norm hrv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hv_pos.le), div_mul_cancel₀ r hv_pos.ne',
      min_eq_left hrv.le]

/-- For `0 ≤ r`, `ballProj r v` has norm at most `r`. -/
theorem norm_ballProj_le {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ‖ballProj r v‖ ≤ r := by
  rw [norm_ballProj_eq_min hr]
  exact min_le_left r ‖v‖

/-- For `0 ≤ r`, `ballProj r v` lies in the origin-centered closed ball of radius `r`. -/
theorem ballProj_mem_closedBall {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ballProj r v ∈ Metric.closedBall (0 : E) r := by
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_ballProj_le hr v

/-! ### Variational optimality and uniqueness -/

/-- Variational inequality for `ballProj`: for `0 ≤ r` and every `w` in the closed ball of radius
`r` around the origin, `⟪v - ballProj r v, w - ballProj r v⟫_ℝ ≤ 0`. -/
theorem inner_sub_ballProj_nonpos {r : ℝ} (hr : 0 ≤ r) (v : E) {w : E}
    (hw : w ∈ Metric.closedBall (0 : E) r) :
    inner ℝ (v - ballProj r v) (w - ballProj r v) ≤ 0 := by
  have hw_norm : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  rcases le_or_gt ‖v‖ r with hv | hrv
  · rw [ballProj_eq_self_of_norm_le hv, sub_self, inner_zero_left]
  · have hv_pos : 0 < ‖v‖ := hr.trans_lt hrv
    have hsub : v - ballProj r v = (1 - r / ‖v‖) • v := by
      rw [ballProj_eq_smul_of_lt_norm hrv, sub_smul, one_smul]
    have hvp : inner ℝ v (ballProj r v) = r * ‖v‖ := by
      rw [ballProj_eq_smul_of_lt_norm hrv, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, div_mul_cancel₀ r hv_pos.ne']
    have hvw : inner ℝ v w ≤ r * ‖v‖ :=
      (real_inner_le_norm v w).trans
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hw_norm hv_pos.le)
    have hcoef : 0 ≤ 1 - r / ‖v‖ := sub_nonneg.mpr ((div_le_one hv_pos).mpr hrv.le)
    rw [hsub, real_inner_smul_left, inner_sub_right, hvp]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef (sub_nonpos.mpr hvw)

/-- Strong convexity quadratic margin inequality for `ballProj` on the closed ball of radius
`0 ≤ r` centered at the origin. -/
theorem norm_sub_sq_ge_ballProj {r : ℝ} (hr : 0 ≤ r) (v : E) {w : E}
    (hw : w ∈ Metric.closedBall (0 : E) r) :
    ‖ballProj r v - v‖ ^ 2 + ‖w - ballProj r v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
  have hinner := inner_sub_ballProj_nonpos hr v hw
  have hexpand :
      ‖w - v‖ ^ 2 =
        ‖w - ballProj r v‖ ^ 2 -
          2 * inner ℝ (v - ballProj r v) (w - ballProj r v) +
          ‖ballProj r v - v‖ ^ 2 := by
    calc
      ‖w - v‖ ^ 2 = ‖(w - ballProj r v) - (v - ballProj r v)‖ ^ 2 := by
        rw [sub_sub_sub_cancel_right]
      _ = ‖w - ballProj r v‖ ^ 2 -
            2 * inner ℝ (w - ballProj r v) (v - ballProj r v) +
            ‖v - ballProj r v‖ ^ 2 := norm_sub_sq_real _ _
      _ = ‖w - ballProj r v‖ ^ 2 -
            2 * inner ℝ (v - ballProj r v) (w - ballProj r v) +
            ‖ballProj r v - v‖ ^ 2 := by
        rw [real_inner_comm, norm_sub_rev v (ballProj r v)]
  linarith

/-- For `0 ≤ r`, `ballProj r v` minimizes squared Euclidean distance to `v` over the
origin-centered closed ball of radius `r`. -/
theorem norm_ballProj_sub_sq_le {r : ℝ} (hr : 0 ≤ r) (v : E) {w : E}
    (hw : w ∈ Metric.closedBall (0 : E) r) :
    ‖ballProj r v - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
  have hmargin := norm_sub_sq_ge_ballProj hr v hw
  have hsq : 0 ≤ ‖w - ballProj r v‖ ^ 2 := sq_nonneg _
  linarith

/-- Uniqueness of the ball-constrained squared-distance minimizer: any `w` in the closed ball of
radius `0 ≤ r` with `‖w - v‖ ^ 2 ≤ ‖ballProj r v - v‖ ^ 2` equals `ballProj r v`. -/
theorem eq_ballProj_of_norm_sub_sq_le {r : ℝ} (hr : 0 ≤ r) {v w : E}
    (hw : w ∈ Metric.closedBall (0 : E) r)
    (hle : ‖w - v‖ ^ 2 ≤ ‖ballProj r v - v‖ ^ 2) :
    w = ballProj r v := by
  have hmargin := norm_sub_sq_ge_ballProj hr v hw
  have hnonneg : 0 ≤ ‖w - ballProj r v‖ ^ 2 := sq_nonneg _
  have hzero : ‖w - ballProj r v‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Characterization of the minimizer of `w ↦ ‖w - v‖ ^ 2` over `Metric.closedBall 0 r` for
`0 ≤ r` as `ballProj r v`. -/
theorem isBallMinimizer_iff_eq_ballProj {r : ℝ} (hr : 0 ≤ r) {v u : E} :
    (u ∈ Metric.closedBall (0 : E) r ∧
      ∀ w ∈ Metric.closedBall (0 : E) r, ‖u - v‖ ^ 2 ≤ ‖w - v‖ ^ 2) ↔
      u = ballProj r v := by
  constructor
  · rintro ⟨hu_mem, hu_min⟩
    exact eq_ballProj_of_norm_sub_sq_le hr hu_mem
      (hu_min (ballProj r v) (ballProj_mem_closedBall hr v))
  · rintro rfl
    exact ⟨ballProj_mem_closedBall hr v, fun w hw ↦ norm_ballProj_sub_sq_le hr v hw⟩

/-- Existence and uniqueness of the minimizer of `w ↦ ‖w - v‖ ^ 2` over `Metric.closedBall 0 r`
for `0 ≤ r`. -/
theorem existsUnique_ballMinimizer {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ∃! u : E,
      u ∈ Metric.closedBall (0 : E) r ∧
        ∀ w ∈ Metric.closedBall (0 : E) r, ‖u - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 :=
  ⟨ballProj r v, (isBallMinimizer_iff_eq_ballProj hr).mpr rfl,
    fun _ hu ↦ (isBallMinimizer_iff_eq_ballProj hr).mp hu⟩

/-- Shift-of-variables characterization for minimizing `w ↦ ‖w - u_des‖ ^ 2` over the closed ball
`Metric.closedBall c r` of radius `0 ≤ r` centered at `c`. -/
theorem isShiftedBallMinimizer_iff_eq {r : ℝ} (hr : 0 ≤ r) (c u_des u : E) :
    (u ∈ Metric.closedBall c r ∧
      ∀ w ∈ Metric.closedBall c r, ‖u - u_des‖ ^ 2 ≤ ‖w - u_des‖ ^ 2) ↔
      u = c + ballProj r (u_des - c) := by
  constructor
  · rintro ⟨hu_mem, hu_min⟩
    suffices hsub : u - c = ballProj r (u_des - c) by
      rw [← hsub]
      abel
    refine (isBallMinimizer_iff_eq_ballProj hr).mp ⟨?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hu_mem
    · intro w' hw'
      have hw_mem : c + w' ∈ Metric.closedBall c r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
      have h1 : (u - c) - (u_des - c) = u - u_des := sub_sub_sub_cancel_right u u_des c
      have h2 : w' - (u_des - c) = (c + w') - u_des := by abel
      rw [h1, h2]
      exact hu_min (c + w') hw_mem
  · rintro rfl
    obtain ⟨hp_mem, hp_min⟩ :=
      (isBallMinimizer_iff_eq_ballProj hr (v := u_des - c) (u := ballProj r (u_des - c))).mpr rfl
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hp_mem
    · intro w hw
      have hw'_mem : w - c ∈ Metric.closedBall (0 : E) r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have h1 :
          c + ballProj r (u_des - c) - u_des = ballProj r (u_des - c) - (u_des - c) := by
        abel
      have h2 : w - u_des = (w - c) - (u_des - c) := (sub_sub_sub_cancel_right w u_des c).symm
      rw [h1, h2]
      exact hp_min (w - c) hw'_mem

/-! ### Nonexpansiveness, radius Lipschitzness, and parametric Lipschitz continuity -/

/-- Nonexpansiveness ($1$-Lipschitz continuity) of `ballProj r` for fixed nonnegative radius
`0 ≤ r`. -/
theorem norm_ballProj_sub_ballProj_le {r : ℝ} (hr : 0 ≤ r) (v₁ v₂ : E) :
    ‖ballProj r v₁ - ballProj r v₂‖ ≤ ‖v₁ - v₂‖ := by
  set p₁ := ballProj r v₁
  set p₂ := ballProj r v₂
  have h₁ : inner ℝ (v₁ - p₁) (p₂ - p₁) ≤ 0 :=
    inner_sub_ballProj_nonpos hr v₁ (ballProj_mem_closedBall hr v₂)
  have h₂ : inner ℝ (v₂ - p₂) (p₁ - p₂) ≤ 0 :=
    inner_sub_ballProj_nonpos hr v₂ (ballProj_mem_closedBall hr v₁)
  have hinner_nonneg : 0 ≤ inner ℝ (p₁ - p₂) ((v₁ - p₁) - (v₂ - p₂)) := by
    have h₁' : inner ℝ (p₁ - p₂) (v₁ - p₁) = -inner ℝ (v₁ - p₁) (p₂ - p₁) := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    have h₂' : inner ℝ (p₁ - p₂) (v₂ - p₂) = inner ℝ (v₂ - p₂) (p₁ - p₂) :=
      real_inner_comm _ _
    rw [inner_sub_right, h₁', h₂']
    linarith
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    have hsplit : v₁ - v₂ = (p₁ - p₂) + ((v₁ - p₁) - (v₂ - p₂)) := by abel
    have hexpand :
        ‖v₁ - v₂‖ ^ 2 =
          ‖p₁ - p₂‖ ^ 2 +
            2 * inner ℝ (p₁ - p₂) ((v₁ - p₁) - (v₂ - p₂)) +
            ‖(v₁ - p₁) - (v₂ - p₂)‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
    have hrem : 0 ≤ ‖(v₁ - p₁) - (v₂ - p₂)‖ ^ 2 := sq_nonneg _
    linarith
  simpa only [abs_norm] using sq_le_sq.mp hsq

/-- $1$-Lipschitz dependence of `ballProj r v` on the nonnegative radius `r`. -/
theorem norm_ballProj_sub_ballProj_radius_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (v : E) :
    ‖ballProj r₁ v - ballProj r₂ v‖ ≤ |r₁ - r₂| := by
  have h₁ : ballProj r₁ v = ‖ballProj r₁ v‖ • (‖v‖⁻¹ • v) := by
    rw [norm_ballProj_eq_min hr₁, ballProj_def]
  have h₂ : ballProj r₂ v = ‖ballProj r₂ v‖ • (‖v‖⁻¹ • v) := by
    rw [norm_ballProj_eq_min hr₂, ballProj_def]
  have hu_le : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hmin_diff : |‖ballProj r₁ v‖ - ‖ballProj r₂ v‖| ≤ |r₁ - r₂| := by
    rw [norm_ballProj_eq_min hr₁, norm_ballProj_eq_min hr₂]
    refine (abs_min_sub_min_le_max r₁ ‖v‖ r₂ ‖v‖).trans ?_
    simp
  calc
    ‖ballProj r₁ v - ballProj r₂ v‖
      = ‖(‖ballProj r₁ v‖ - ‖ballProj r₂ v‖) • (‖v‖⁻¹ • v)‖ := by
        conv_lhs => rw [h₁, h₂, ← sub_smul]
    _ = |‖ballProj r₁ v‖ - ‖ballProj r₂ v‖| * ‖‖v‖⁻¹ • v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |‖ballProj r₁ v‖ - ‖ballProj r₂ v‖| * 1 :=
        mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
    _ ≤ |r₁ - r₂| := by
        simpa using hmin_diff

/-- Joint Lipschitz bound for `ballProj` in both the target vector and the nonnegative radius. -/
theorem norm_ballProj_sub_le_add {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (v₁ v₂ : E) :
    ‖ballProj r₁ v₁ - ballProj r₂ v₂‖ ≤ ‖v₁ - v₂‖ + |r₁ - r₂| := by
  calc
    ‖ballProj r₁ v₁ - ballProj r₂ v₂‖
      ≤ ‖ballProj r₁ v₁ - ballProj r₁ v₂‖ + ‖ballProj r₁ v₂ - ballProj r₂ v₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖v₁ - v₂‖ + |r₁ - r₂| :=
        add_le_add (norm_ballProj_sub_ballProj_le hr₁ v₁ v₂)
          (norm_ballProj_sub_ballProj_radius_le hr₁ hr₂ v₂)

/-- If `v_d : X → E` is `L_v`-Lipschitz on `𝒳` and the nonnegative radius `r : X → ℝ` is
`L_r`-Lipschitz on `𝒳`, then `x ↦ ballProj (r x) (v_d x)` is `(L_v + L_r)`-Lipschitz on `𝒳`. -/
theorem lipschitzOnWith_ballProj {X : Type*} [PseudoMetricSpace X] {𝒳 : Set X}
    {v_d : X → E} {r : X → ℝ} {L_v L_r : ℝ≥0}
    (hr_nonneg : ∀ x ∈ 𝒳, 0 ≤ r x)
    (hv : LipschitzOnWith L_v v_d 𝒳)
    (hr : LipschitzOnWith L_r r 𝒳) :
    LipschitzOnWith (L_v + L_r) (fun x ↦ ballProj (r x) (v_d x)) 𝒳 := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hv_xy : ‖v_d x - v_d y‖ ≤ L_v * dist x y := by
    simpa only [dist_eq_norm] using hv.dist_le_mul x hx y hy
  have hr_xy : |r x - r y| ≤ L_r * dist x y := by
    simpa only [Real.dist_eq] using hr.dist_le_mul x hx y hy
  rw [dist_eq_norm, NNReal.coe_add, add_mul]
  exact (norm_ballProj_sub_le_add (hr_nonneg x hx) (hr_nonneg y hy) (v_d x) (v_d y)).trans
    (add_le_add hv_xy hr_xy)

/-- Local Lipschitz continuity on `𝒳` of `x ↦ ballProj (r x) (v_d x)` for locally Lipschitz target
`v_d` and locally Lipschitz nonnegative radius `r`. -/
theorem locallyLipschitzOn_ballProj {X : Type*} [PseudoMetricSpace X] {𝒳 : Set X}
    {v_d : X → E} {r : X → ℝ}
    (hr_nonneg : ∀ x ∈ 𝒳, 0 ≤ r x)
    (hv : LocallyLipschitzOn 𝒳 v_d)
    (hr : LocallyLipschitzOn 𝒳 r) :
    LocallyLipschitzOn 𝒳 (fun x ↦ ballProj (r x) (v_d x)) := by
  intro x hx
  obtain ⟨L_v, t_v, htv, hv_lip⟩ := hv hx
  obtain ⟨L_r, t_r, htr, hr_lip⟩ := hr hx
  refine ⟨L_v + L_r, 𝒳 ∩ (t_v ∩ t_r),
    Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem htv htr), ?_⟩
  exact lipschitzOnWith_ballProj
    (fun y hy ↦ hr_nonneg y hy.1)
    (hv_lip.mono (Set.inter_subset_right.trans Set.inter_subset_left))
    (hr_lip.mono (Set.inter_subset_right.trans Set.inter_subset_right))

end InnerProductSpace

/-- Unique origin-ball squared-distance minimizer characterization and `(L_v + L_r)`-Lipschitz
continuity on `𝒳 ⊆ EuclideanSpace ℝ (Fin n)` for `v_d : ℝ^n → ℝ^m` and nonnegative radius `r`. -/
theorem ballProj_unique_minimizer_and_lipschitz {n m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {v_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {L_v L_r : ℝ}
    (hLv : 0 ≤ L_v) (hLr : 0 ≤ L_r)
    (hr_nonneg : ∀ x ∈ 𝒳, 0 ≤ r x)
    (hv : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖v_d x - v_d y‖ ≤ L_v * ‖x - y‖)
    (hr : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, |r x - r y| ≤ L_r * ‖x - y‖) :
    (∀ x ∈ 𝒳, ∀ u : EuclideanSpace ℝ (Fin m),
      (u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (r x) ∧
        ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (r x),
          ‖u - v_d x‖ ^ 2 ≤ ‖w - v_d x‖ ^ 2) ↔
        u = ballProj (r x) (v_d x)) ∧
      ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
        ‖ballProj (r x) (v_d x) - ballProj (r y) (v_d y)‖ ≤ (L_v + L_r) * ‖x - y‖ := by
  refine ⟨fun x hx u ↦ isBallMinimizer_iff_eq_ballProj (hr_nonneg x hx), ?_⟩
  have hv_lip : LipschitzOnWith ⟨L_v, hLv⟩ v_d 𝒳 :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hv x hx y hy
  have hr_lip : LipschitzOnWith ⟨L_r, hLr⟩ r 𝒳 :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hr x hx y hy
  have hproj := lipschitzOnWith_ballProj hr_nonneg hv_lip hr_lip
  intro x hx y hy
  have h := hproj.dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

end Papers.arxiv_2508_18530
