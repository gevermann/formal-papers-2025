module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhibin Yan, "When Tangent Plane = Limit of
   Secant Plane", arXiv:2502.10484 (v1), https://arxiv.org/abs/2502.10484v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10484.Defs
public import Papers.arxiv_2502_10484.SecantPlane

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexample: Differentiability Without Secant Plane Convergence

Formalization of the introductory counterexample in Zhibin Yan, *"When Tangent Plane = Limit of
Secant Plane"* (`arXiv:2502.10484v1`), showing that total differentiability of
$f(x, y) = x^2 + y^2$ at $P = (0, 0)$ does not imply convergence of secant planes when the angle
$\theta_k = \angle(A_k - P, B_k - P)$ tends to $0$.

## Main declarations

- `Papers.arxiv_2502_10484.paraboloid`: the smooth function $f(x, y) = x^2 + y^2$.
- `Papers.arxiv_2502_10484.counterexampleA`, `counterexampleB`, `counterexampleC`: the three
  point sequences $A_k$, $B_k$, $C_k$ converging to $P = (0, 0)$.
- `Papers.arxiv_2502_10484.secantPlaneEval_paraboloid_AB`: the secant plane through
  $(P, f(P)), (A_k, f(A_k)), (B_k, f(B_k))$ has equation
  $z = (\sin \frac{1}{k}) x + (2 - \cos \frac{1}{k}) y$.
- `Papers.arxiv_2502_10484.secantPlaneEval_paraboloid_AC`: the secant plane through
  $(P, f(P)), (A_k, f(A_k)), (C_k, f(C_k))$ has equation
  $z = (\sin \frac{1}{k}) x + (3 - \cos \frac{1}{k}) y$.
- `Papers.arxiv_2502_10484.tendsto_secantSlopeMatrix_paraboloid_AB` and
  `tendsto_secantSlopeMatrix_paraboloid_AC`: the two secant plane families converge to $z = y$
  and $z = 2y$ respectively.
- `Papers.arxiv_2502_10484.hasFDerivAt_paraboloid_zero`: `paraboloid` is totally differentiable
  at $(0, 0)$ with tangent plane $z = 0$.
- `Papers.arxiv_2502_10484.tendsto_sin_angle_counterexampleAB`: $\sin \angle(A_k, B_k) \to 0$.

## Source correspondence

- `TangentPlane.tex`, lines 69–108: introductory counterexample with $f(x, y) = x^2 + y^2$ and
  sequences $A_k, B_k, C_k$ for $k = 1, 2, \dots$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_10484

open Filter Topology InnerProductGeometry

public section

/-- The paraboloid $f(x, y) = x^2 + y^2$ on $\mathbb{R}^2$. -/
def paraboloid (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2

theorem paraboloid_def (p : EuclideanSpace ℝ (Fin 2)) :
    paraboloid p = (p 0) ^ 2 + (p 1) ^ 2 := by
  unfold paraboloid
  rfl

@[simp]
theorem paraboloid_zero : paraboloid 0 = 0 := by
  simp [paraboloid]

/-- The point sequence $A_k = (\sin(1/k), 0)$ for $k \ge 1$. -/
noncomputable def counterexampleA (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin (1 / (k : ℝ)), 0]

/-- The point sequence $B_k = (2\sin(1/k)\cos(1/k), 2\sin^2(1/k))$ for $k \ge 1$. -/
noncomputable def counterexampleB (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.sin (1 / (k : ℝ)) * Real.cos (1 / (k : ℝ)), 2 * (Real.sin (1 / (k : ℝ))) ^ 2]

/-- The point sequence $C_k = (3\sin(1/k)\cos(1/k), 3\sin^2(1/k))$ for $k \ge 1$. -/
noncomputable def counterexampleC (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 * Real.sin (1 / (k : ℝ)) * Real.cos (1 / (k : ℝ)), 3 * (Real.sin (1 / (k : ℝ))) ^ 2]

@[simp]
theorem counterexampleA_zero (k : ℕ) : counterexampleA k 0 = Real.sin (1 / (k : ℝ)) := by
  unfold counterexampleA
  rfl

@[simp]
theorem counterexampleA_one (k : ℕ) : counterexampleA k 1 = 0 := by
  unfold counterexampleA
  rfl

@[simp]
theorem counterexampleB_zero (k : ℕ) :
    counterexampleB k 0 = 2 * Real.sin (1 / (k : ℝ)) * Real.cos (1 / (k : ℝ)) := by
  unfold counterexampleB
  rfl

@[simp]
theorem counterexampleB_one (k : ℕ) :
    counterexampleB k 1 = 2 * (Real.sin (1 / (k : ℝ))) ^ 2 := by
  unfold counterexampleB
  rfl

@[simp]
theorem counterexampleC_zero (k : ℕ) :
    counterexampleC k 0 = 3 * Real.sin (1 / (k : ℝ)) * Real.cos (1 / (k : ℝ)) := by
  unfold counterexampleC
  rfl

@[simp]
theorem counterexampleC_one (k : ℕ) :
    counterexampleC k 1 = 3 * (Real.sin (1 / (k : ℝ))) ^ 2 := by
  unfold counterexampleC
  rfl

/-- For every $k \ge 1$, $\sin(1/k) > 0$. -/
theorem sin_one_div_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.sin (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1 : 0 < 1 / (k : ℝ) := one_div_pos.mpr hkpos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h2 : 1 / (k : ℝ) < Real.pi := by
    have hle : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 hkpos.le
    linarith [Real.two_le_pi]
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

theorem paraboloid_counterexampleA (k : ℕ) :
    paraboloid (counterexampleA k) = (Real.sin (1 / (k : ℝ))) ^ 2 := by
  rw [paraboloid_def]
  simp

theorem paraboloid_counterexampleB (k : ℕ) :
    paraboloid (counterexampleB k) = 4 * (Real.sin (1 / (k : ℝ))) ^ 2 := by
  rw [paraboloid_def]
  simp only [counterexampleB_zero, counterexampleB_one]
  have hsc := Real.sin_sq_add_cos_sq (1 / (k : ℝ))
  linear_combination 4 * (Real.sin (1 / (k : ℝ))) ^ 2 * hsc

theorem paraboloid_counterexampleC (k : ℕ) :
    paraboloid (counterexampleC k) = 9 * (Real.sin (1 / (k : ℝ))) ^ 2 := by
  rw [paraboloid_def]
  simp only [counterexampleC_zero, counterexampleC_one]
  have hsc := Real.sin_sq_add_cos_sq (1 / (k : ℝ))
  linear_combination 9 * (Real.sin (1 / (k : ℝ))) ^ 2 * hsc

/-- Determinant of the increment matrix for $(0, A_k, B_k)$ equals $2\sin^3(1/k) \ne 0$. -/
theorem det_secantIncrementMatrix_counterexampleAB (k : ℕ) :
    (secantIncrementMatrix 0 (counterexampleA k) (counterexampleB k)).det =
      2 * (Real.sin (1 / (k : ℝ))) ^ 3 := by
  rw [det_secantIncrementMatrix]
  simp only [PiLp.zero_apply, sub_zero, counterexampleA_zero, counterexampleA_one,
    counterexampleB_zero, counterexampleB_one]
  ring

theorem det_secantIncrementMatrix_counterexampleAB_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (secantIncrementMatrix 0 (counterexampleA k) (counterexampleB k)).det ≠ 0 := by
  rw [det_secantIncrementMatrix_counterexampleAB]
  exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (sin_one_div_pos hk).ne')

/-- Determinant of the increment matrix for $(0, A_k, C_k)$ equals $3\sin^3(1/k) \ne 0$. -/
theorem det_secantIncrementMatrix_counterexampleAC (k : ℕ) :
    (secantIncrementMatrix 0 (counterexampleA k) (counterexampleC k)).det =
      3 * (Real.sin (1 / (k : ℝ))) ^ 3 := by
  rw [det_secantIncrementMatrix]
  simp only [PiLp.zero_apply, sub_zero, counterexampleA_zero, counterexampleA_one,
    counterexampleC_zero, counterexampleC_one]
  ring

theorem det_secantIncrementMatrix_counterexampleAC_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (secantIncrementMatrix 0 (counterexampleA k) (counterexampleC k)).det ≠ 0 := by
  rw [det_secantIncrementMatrix_counterexampleAC]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (sin_one_div_pos hk).ne')

/-- For $k \ge 1$, the secant slope matrix for $(P, f(P)), (A_k, f(A_k)), (B_k, f(B_k))$ is
$[\sin(1/k) \quad 2 - \cos(1/k)]$. -/
theorem secantSlopeMatrix_paraboloid_AB {k : ℕ} (hk : 1 ≤ k) :
    secantSlopeMatrix paraboloid 0 (counterexampleA k) (counterexampleB k) =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then Real.sin (1 / (k : ℝ)) else 2 - Real.cos (1 / (k : ℝ)) := by
  have hdet := det_secantIncrementMatrix_counterexampleAB_ne_zero hk
  have huniq := secantPlaneEval_unique paraboloid hdet
    (c := 0) (α := Real.sin (1 / (k : ℝ))) (β := 2 - Real.cos (1 / (k : ℝ)))
    (by simp)
    (by
      rw [paraboloid_counterexampleA]
      simp only [PiLp.zero_apply, sub_zero, counterexampleA_zero, counterexampleA_one]
      ring)
    (by
      rw [paraboloid_counterexampleB]
      simp only [PiLp.zero_apply, sub_zero, counterexampleB_zero, counterexampleB_one]
      ring)
  ext i j
  fin_cases i
  fin_cases j
  · exact huniq.2.1.symm
  · exact huniq.2.2.symm

/-- For $k \ge 1$, the secant plane through $(P, f(P)), (A_k, f(A_k)), (B_k, f(B_k))$ has the
equation $z = (\sin \frac{1}{k}) x + (2 - \cos \frac{1}{k}) y$. -/
theorem secantPlaneEval_paraboloid_AB {k : ℕ} (hk : 1 ≤ k) (Q : EuclideanSpace ℝ (Fin 2)) :
    secantPlaneEval paraboloid 0 (counterexampleA k) (counterexampleB k) Q =
      Real.sin (1 / (k : ℝ)) * Q 0 + (2 - Real.cos (1 / (k : ℝ))) * Q 1 := by
  rw [secantPlaneEval_def, secantSlopeMatrix_paraboloid_AB hk]
  simp

/-- For $k \ge 1$, the secant slope matrix for $(P, f(P)), (A_k, f(A_k)), (C_k, f(C_k))$ is
$[\sin(1/k) \quad 3 - \cos(1/k)]$. -/
theorem secantSlopeMatrix_paraboloid_AC {k : ℕ} (hk : 1 ≤ k) :
    secantSlopeMatrix paraboloid 0 (counterexampleA k) (counterexampleC k) =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then Real.sin (1 / (k : ℝ)) else 3 - Real.cos (1 / (k : ℝ)) := by
  have hdet := det_secantIncrementMatrix_counterexampleAC_ne_zero hk
  have huniq := secantPlaneEval_unique paraboloid hdet
    (c := 0) (α := Real.sin (1 / (k : ℝ))) (β := 3 - Real.cos (1 / (k : ℝ)))
    (by simp)
    (by
      rw [paraboloid_counterexampleA]
      simp only [PiLp.zero_apply, sub_zero, counterexampleA_zero, counterexampleA_one]
      ring)
    (by
      rw [paraboloid_counterexampleC]
      simp only [PiLp.zero_apply, sub_zero, counterexampleC_zero, counterexampleC_one]
      ring)
  ext i j
  fin_cases i
  fin_cases j
  · exact huniq.2.1.symm
  · exact huniq.2.2.symm

/-- For $k \ge 1$, the secant plane through $(P, f(P)), (A_k, f(A_k)), (C_k, f(C_k))$ has the
equation $z = (\sin \frac{1}{k}) x + (3 - \cos \frac{1}{k}) y$. -/
theorem secantPlaneEval_paraboloid_AC {k : ℕ} (hk : 1 ≤ k) (Q : EuclideanSpace ℝ (Fin 2)) :
    secantPlaneEval paraboloid 0 (counterexampleA k) (counterexampleC k) Q =
      Real.sin (1 / (k : ℝ)) * Q 0 + (3 - Real.cos (1 / (k : ℝ))) * Q 1 := by
  rw [secantPlaneEval_def, secantSlopeMatrix_paraboloid_AC hk]
  simp

private theorem tendsto_one_div_nat :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private theorem tendsto_sin_one_div :
    Tendsto (fun k : ℕ ↦ Real.sin (1 / (k : ℝ))) atTop (𝓝 0) := by
  rw [← Real.sin_zero]
  exact (Real.continuous_sin.tendsto 0).comp tendsto_one_div_nat

private theorem tendsto_cos_one_div :
    Tendsto (fun k : ℕ ↦ Real.cos (1 / (k : ℝ))) atTop (𝓝 1) := by
  have h := (Real.continuous_cos.tendsto 0).comp tendsto_one_div_nat
  rwa [Real.cos_zero] at h

private theorem norm_counterexampleA_sub_zero {k : ℕ} (hk : 1 ≤ k) :
    ‖counterexampleA k - 0‖ = Real.sin (1 / (k : ℝ)) := by
  have hsin := sin_one_div_pos hk
  simp only [one_div] at hsin
  simp only [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, counterexampleA_zero,
    counterexampleA_one, Real.norm_eq_abs, sq_abs]
  simp [Real.sqrt_sq hsin.le]

private theorem norm_counterexampleB_sub_zero {k : ℕ} (hk : 1 ≤ k) :
    ‖counterexampleB k - 0‖ = 2 * Real.sin (1 / (k : ℝ)) := by
  have hsin := sin_one_div_pos hk
  simp only [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, counterexampleB_zero,
    counterexampleB_one, Real.norm_eq_abs, sq_abs]
  have hid :
      (2 * Real.sin (1 / (k : ℝ)) * Real.cos (1 / (k : ℝ))) ^ 2 +
        (2 * (Real.sin (1 / (k : ℝ))) ^ 2) ^ 2 = (2 * Real.sin (1 / (k : ℝ))) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (1 / (k : ℝ))
    linear_combination 4 * (Real.sin (1 / (k : ℝ))) ^ 2 * hsc
  rw [hid, Real.sqrt_sq (by positivity)]

private theorem norm_counterexampleC_sub_zero {k : ℕ} (hk : 1 ≤ k) :
    ‖counterexampleC k - 0‖ = 3 * Real.sin (1 / (k : ℝ)) := by
  have hsin := sin_one_div_pos hk
  simp only [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, counterexampleC_zero,
    counterexampleC_one, Real.norm_eq_abs, sq_abs]
  have hid :
      (3 * Real.sin (1 / (k : ℝ)) * Real.cos (1 / (k : ℝ))) ^ 2 +
        (3 * (Real.sin (1 / (k : ℝ))) ^ 2) ^ 2 = (3 * Real.sin (1 / (k : ℝ))) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (1 / (k : ℝ))
    linear_combination 9 * (Real.sin (1 / (k : ℝ))) ^ 2 * hsc
  rw [hid, Real.sqrt_sq (by positivity)]

/-- The sequence $A_k$ tends to $P = (0, 0)$ as $k \to \infty$. -/
theorem tendsto_counterexampleA : Tendsto counterexampleA atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Tendsto.congr' ?_ tendsto_sin_one_div
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (norm_counterexampleA_sub_zero hk).symm

/-- The sequence $B_k$ tends to $P = (0, 0)$ as $k \to \infty$. -/
theorem tendsto_counterexampleB : Tendsto counterexampleB atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ 2 * Real.sin (1 / (k : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_sin_one_div
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (norm_counterexampleB_sub_zero hk).symm

/-- The sequence $C_k$ tends to $P = (0, 0)$ as $k \to \infty$. -/
theorem tendsto_counterexampleC : Tendsto counterexampleC atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ 3 * Real.sin (1 / (k : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_sin_one_div
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (norm_counterexampleC_sub_zero hk).symm

/-- The secant planes for $(P, A_k, B_k)$ converge to the plane $z = y$, i.e. slope matrix
$[0 \quad 1]$. -/
theorem tendsto_secantSlopeMatrix_paraboloid_AB :
    Tendsto (fun k ↦ secantSlopeMatrix paraboloid 0 (counterexampleA k) (counterexampleB k))
      atTop (𝓝 (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 0 else 1)) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i
  fin_cases j
  · refine Tendsto.congr' ?_ tendsto_sin_one_div
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [secantSlopeMatrix_paraboloid_AB hk]
    simp
  · have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    refine Tendsto.congr' ?_
      (by simpa [h2] using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_cos_one_div)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [secantSlopeMatrix_paraboloid_AB hk]
    simp

/-- The secant planes for $(P, A_k, C_k)$ converge to the plane $z = 2y$, i.e. slope matrix
$[0 \quad 2]$. -/
theorem tendsto_secantSlopeMatrix_paraboloid_AC :
    Tendsto (fun k ↦ secantSlopeMatrix paraboloid 0 (counterexampleA k) (counterexampleC k))
      atTop (𝓝 (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 0 else 2)) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i
  fin_cases j
  · refine Tendsto.congr' ?_ tendsto_sin_one_div
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [secantSlopeMatrix_paraboloid_AC hk]
    simp
  · have h : (3 : ℝ) - 1 = 2 := by norm_num
    refine Tendsto.congr' ?_
      (by simpa [h] using (tendsto_const_nhds (x := (3 : ℝ))).sub tendsto_cos_one_div)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [secantSlopeMatrix_paraboloid_AC hk]
    simp

/-- The paraboloid $f(x, y) = x^2 + y^2$ is totally differentiable at $P = (0, 0)$ with
tangent plane $z = 0$ (zero Jacobian matrix). -/
theorem hasFDerivAt_paraboloid_zero : HasFDerivAt paraboloid (jacobianCLM 0) 0 := by
  rw [hasFDerivAt_jacobianCLM_iff]
  have hle : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      |paraboloid (0 + Δ) - paraboloid 0 - (0 * Δ 0 + 0 * Δ 1)| / ‖Δ‖ ≤ ‖Δ‖ := by
    intro Δ
    by_cases hΔ : Δ = 0
    · subst hΔ
      simp
    · have hnorm : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
      have hval : |paraboloid (0 + Δ) - paraboloid 0 - (0 * Δ 0 + 0 * Δ 1)| = ‖Δ‖ ^ 2 := by
        simp only [zero_add, paraboloid_def, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, sub_zero, zero_mul, EuclideanSpace.norm_eq,
          Real.norm_eq_abs, Fin.sum_univ_two, sq_abs]
        have hnonneg : 0 ≤ (Δ 0) ^ 2 + (Δ 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [Real.sq_sqrt hnonneg, abs_of_nonneg hnonneg]
      rw [hval, sq, mul_div_cancel_right₀ _ hnorm.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_norm_zero.mono_left nhdsWithin_le_nhds) (fun Δ ↦ by positivity) hle

/-- In the counterexample, $\sin \angle(A_k - P, B_k - P) = \sin(1/k) \to 0$ as $k \to \infty$,
explaining why the uniform angle bound $\sin \theta_k \ge p > 0$ fails. -/
theorem tendsto_sin_angle_counterexampleAB :
    Tendsto (fun k ↦ Real.sin (angle (counterexampleA k - 0) (counterexampleB k - 0)))
      atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ tendsto_sin_one_div
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hsin := sin_one_div_pos hk
  have hnormA := norm_counterexampleA_sub_zero hk
  have hnormB := norm_counterexampleB_sub_zero hk
  have heq := sin_angle_mul_norm_mul_norm_eq_abs_det 0 (counterexampleA k) (counterexampleB k)
  rw [det_secantIncrementMatrix_counterexampleAB, abs_of_pos (by positivity), hnormA, hnormB] at heq
  have hpos : Real.sin (1 / (k : ℝ)) * (2 * Real.sin (1 / (k : ℝ))) ≠ 0 := by positivity
  apply mul_right_cancel₀ hpos
  linarith [show Real.sin (1 / (k : ℝ)) * (Real.sin (1 / (k : ℝ)) * (2 * Real.sin (1 / (k : ℝ)))) =
    2 * (Real.sin (1 / (k : ℝ))) ^ 3 by ring]

end

end Papers.arxiv_2502_10484
