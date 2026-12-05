module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Shira Tanny, "On the
   (Dis)connection between growth and primitive periodic points", arXiv:2503.20034,
   https://arxiv.org/abs/2503.20034, DOI: https://doi.org/10.1112/blms.70287. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20034.Basic
public import Papers.arxiv_2503_20034.CornalbaShiffman
public import Papers.arxiv_2503_20034.InfiniteProduct

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Combined Rotation-Dispatcher Map, Observations 1--3, and Scaling Conjugacy

This module constructs the dispatcher-driven rotation coefficient `rotCoeff`, the combined
bivariate entire map `combinedMap`, and its `8 * ·` scaling conjugate `scaledCombinedMap` for
Adi Glücksam and Shira Tanny, *On the (Dis)connection Between Growth and Primitive Periodic
Points* (`arXiv:2503.20034`, `P-periodic-points.tex`), and proves
Observations 1--3 (exact rotation orbits, upper-triangular Jacobian isolation, uniform growth
bounds, order zero, and transcendence).

## Main declarations

- **Telescoping reciprocal-squares convergence & dispatcher rotation coefficient**:
  - `Papers.arxiv_2503_20034.summable_inv_add_two_sq`,
    `Papers.arxiv_2503_20034.tsum_inv_add_two_sq_le_one`.
  - `Papers.arxiv_2503_20034.rotCoeff`, `Papers.arxiv_2503_20034.rotCoeff_def`,
    `Papers.arxiv_2503_20034.summable_rotCoeff_term`,
    `Papers.arxiv_2503_20034.norm_rotCoeff_le`,
    `Papers.arxiv_2503_20034.differentiable_rotCoeff`,
    `Papers.arxiv_2503_20034.rotCoeff_two_pow`.
  - `Papers.arxiv_2503_20034.combinedMap`, `Papers.arxiv_2503_20034.combinedMap_def`,
    `Papers.arxiv_2503_20034.combinedMap_apply_zero`,
    `Papers.arxiv_2503_20034.combinedMap_apply_one`,
    `Papers.arxiv_2503_20034.differentiable_combinedMap`.
- **Observation 1 (exact rotation dynamics on `symmZeroLayer`)**:
  - `Papers.arxiv_2503_20034.combinedMap_apply_two_pow_of_csMap_eq_zero`,
    `Papers.arxiv_2503_20034.combinedMap_apply_symmZeroLayer`,
    `Papers.arxiv_2503_20034.combinedMap_iterate_symmZeroLayer`,
    `Papers.arxiv_2503_20034.isPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer`.
- **Cyclotomic identity & Observation 2 (upper-triangular Jacobian isolation)**:
  - `Papers.arxiv_2503_20034.prod_one_add_rootOfUnity_eq`,
    `Papers.arxiv_2503_20034.prod_one_add_rootOfUnity_sign_erratum_counterexample`.
  - `Papers.arxiv_2503_20034.fderiv_combinedMap_single_zero`,
    `Papers.arxiv_2503_20034.fderiv_combinedMap_single_one`,
    `Papers.arxiv_2503_20034.fderiv_combinedMap_iterate_symmZeroLayer`,
    `Papers.arxiv_2503_20034.isIsolatedPeriodicPt_combinedMap_of_mem_symmZeroLayer`,
    `Papers.arxiv_2503_20034.isIsolatedPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer`.
- **Observation 3 (growth bound), `8 * ·` scaling conjugacy, and transcendence**:
  - `Papers.arxiv_2503_20034.one_le_maxModulus_combinedMap`,
    `Papers.arxiv_2503_20034.norm_combinedMap_le`,
    `Papers.arxiv_2503_20034.maxModulus_combinedMap_le`,
    `Papers.arxiv_2503_20034.isOrderZero_combinedMap`.
  - `Papers.arxiv_2503_20034.scaledCombinedMap`,
    `Papers.arxiv_2503_20034.scaledCombinedMap_def`,
    `Papers.arxiv_2503_20034.scaledCombinedMap_apply`,
    `Papers.arxiv_2503_20034.differentiable_scaledCombinedMap`,
    `Papers.arxiv_2503_20034.isOrderZero_scaledCombinedMap`,
    `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount_scaledCombinedMap_ge`,
    `Papers.arxiv_2503_20034.log_maxModulus_scaledCombinedMap_le`.
  - `Papers.arxiv_2503_20034.not_isBigO_pow_combinedMap`,
    `Papers.arxiv_2503_20034.not_isBigO_pow_scaledCombinedMap`.

## Source correspondence

In `P-periodic-points.tex` (`arXiv:2503.20034`):

- Section 3.2 (`\label{thm:PPP_all_rate}`, lines 277--283, 399--503):
  - Dispatcher rotation sum & combined map (`rotCoeff`, `combinedMap`,
    `differentiable_combinedMap`).
  - Observation 1 (`combinedMap_iterate_symmZeroLayer`,
    `isPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer`).
  - Observation 2 (`prod_one_add_rootOfUnity_eq`, `fderiv_combinedMap_iterate_symmZeroLayer`,
    `isIsolatedPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer`).
  - Observation 3 (`maxModulus_combinedMap_le`, `isOrderZero_combinedMap`,
    `log_maxModulus_scaledCombinedMap_le`).
  - Index-shift / ball-radius reduction from `2^(n+2) + 1` to `2^n` via `8 * ·` scaling
    (`scaledCombinedMap`, `isolatedPrimitivePeriodicCount_scaledCombinedMap_ge`).

## Formalization Notes

In the proof of Observation 2 of `\label{thm:PPP_all_rate}` (line 485 of
`P-periodic-points.tex`), the cyclotomic product evaluation is
written as $\prod_{k=0}^{p_n-1} (1 + a e^{2\pi i k/p_n}) = \prod_{k=0}^{p_n-1} (1 - a \varphi^k)
= 1 - a^{p_n}$, dropping the sign on $a$. The correct identity is $1 - (-a)^{p_n}$, proved in
`Papers.arxiv_2503_20034.prod_one_add_rootOfUnity_eq`; the stated formula $1 - a^{p_n}$ fails for
odd $p_n$, refuted at `p = 3`, `a = 1` in
`Papers.arxiv_2503_20034.prod_one_add_rootOfUnity_sign_erratum_counterexample`.
Note that nondegeneracy $|(1 - (-a)^{p_n}) - 1| = |a|^{p_n} > 0$ still holds whenever $a \neq 0$,
leaving Observation 2 and the main theorem intact.
-/

@[expose] public section

open Asymptotics Bornology Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2503_20034

/-! ### Telescoping series, `rotCoeff`, and `combinedMap` -/

section RotCoeff

private lemma sq_log_add_one_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Real.log (a + 1)) ^ 2 ≤ (Real.log (b + 1)) ^ 2 :=
  sq_le_sq'
    (by linarith [Real.log_nonneg (show 1 ≤ a + 1 by linarith),
      Real.log_nonneg (show 1 ≤ b + 1 by linarith)])
    (Real.log_le_log (by linarith) (by linarith))

private lemma inv_add_two_sq_le (k : ℕ) :
    ((k + 2 : ℝ) ^ 2)⁻¹ ≤ (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ := by
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  have hsub : (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ = ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by
    field_simp [hk1.ne', hk2.ne']; ring
  rw [hsub]
  exact inv_anti₀ (mul_pos hk1 hk2) (by nlinarith)

private lemma sum_range_sub_inv (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) = 1 - (N + 1 : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_inv_add_two_sq_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 2 : ℝ) ^ 2)⁻¹ ≤ 1 := by
  calc ∑ k ∈ Finset.range N, ((k + 2 : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ inv_add_two_sq_le k
    _ = 1 - (N + 1 : ℝ)⁻¹ := sum_range_sub_inv N
    _ ≤ 1 := sub_le_self _ (by positivity)

/-- The series `∑ k, ((k + 2 : ℝ) ^ 2)⁻¹` converges. -/
theorem summable_inv_add_two_sq : Summable (fun k : ℕ ↦ ((k + 2 : ℝ) ^ 2)⁻¹) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_inv_add_two_sq_le_one

/-- The series `∑' k, ((k + 2 : ℝ) ^ 2)⁻¹` is at most `1`. -/
theorem tsum_inv_add_two_sq_le_one : ∑' k : ℕ, ((k + 2 : ℝ) ^ 2)⁻¹ ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) sum_range_inv_add_two_sq_le_one

/-- Dispatcher-driven rotation coefficient `∑' k, (k + 2)⁻² * D (k + 2) w * exp (2πi / p (k + 2))`.
-/
noncomputable def rotCoeff (D : ℕ → ℂ → ℂ) (p : ℕ → ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, ((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
    Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ))

/-- Unfolding identity for `Papers.arxiv_2503_20034.rotCoeff`. -/
theorem rotCoeff_def (D : ℕ → ℂ → ℂ) (p : ℕ → ℕ) (w : ℂ) :
    rotCoeff D p w = ∑' k : ℕ, ((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
      Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ)) :=
  rfl

private lemma norm_exp_two_pi_I_div (q : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))‖ = 1 := by
  have harg : (2 * Real.pi * Complex.I / (q : ℂ)) =
      ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_rotCoeff_term (D : ℕ → ℂ → ℂ) (p : ℕ → ℕ) (w : ℂ) (k : ℕ) :
    ‖((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
        Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ))‖ =
      ((k + 2 : ℝ) ^ 2)⁻¹ * ‖D (k + 2) w‖ := by
  rw [norm_mul, norm_mul, norm_exp_two_pi_I_div, mul_one, norm_inv, norm_pow]
  have hnorm : ‖(k + 2 : ℂ)‖ = (k + 2 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using Complex.norm_natCast (k + 2)
  rw [hnorm]

private lemma nonneg_of_dispatcher_bound {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ, ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2)) :
    0 ≤ C_D := by
  have h0 := hD_bound 2 (le_refl 2) 0
  simp only [norm_zero, zero_add, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg (D 2 0)).trans h0

/-- The series defining `rotCoeff D p w` is summable at every `w : ℂ` under a uniform dispatcher
growth bound. -/
theorem summable_rotCoeff_term {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (p : ℕ → ℕ) (w : ℂ) :
    Summable fun k : ℕ ↦ ((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
      Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ)) := by
  refine Summable.of_norm ?_
  refine (summable_inv_add_two_sq.mul_right
    (C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_rotCoeff_term]
  exact mul_le_mul_of_nonneg_left (hD_bound (k + 2) (by omega) w) (by positivity)

/-- Pointwise growth bound on `rotCoeff D p w` matching the uniform dispatcher bound. -/
theorem norm_rotCoeff_le {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (p : ℕ → ℕ) (w : ℂ) :
    ‖rotCoeff D p w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2) := by
  rw [rotCoeff_def]
  set B : ℝ := C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2)
  have hB : 0 ≤ B := mul_nonneg (nonneg_of_dispatcher_bound hD_bound) (Real.exp_nonneg _)
  have hnorm_sum := (summable_rotCoeff_term hD_bound p w).norm
  calc ‖∑' k : ℕ, ((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
        Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ))‖
      ≤ ∑' k : ℕ, ‖((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
          Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ((k + 2 : ℝ) ^ 2)⁻¹ * B := by
        refine hnorm_sum.tsum_le_tsum (fun k ↦ ?_) (summable_inv_add_two_sq.mul_right B)
        rw [norm_rotCoeff_term]
        exact mul_le_mul_of_nonneg_left (hD_bound (k + 2) (by omega) w) (by positivity)
    _ = (∑' k : ℕ, ((k + 2 : ℝ) ^ 2)⁻¹) * B := tsum_mul_right
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right tsum_inv_add_two_sq_le_one hB
    _ = B := one_mul B

/-- `rotCoeff D p` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_rotCoeff {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (p : ℕ → ℕ) : Differentiable ℂ (rotCoeff D p) := by
  intro w₀
  have hC_D : 0 ≤ C_D := nonneg_of_dispatcher_bound hD_bound
  let R : ℝ := ‖w₀‖ + 1
  let f : ℕ → ℂ → ℂ := fun k w ↦
    ((k + 2 : ℂ) ^ 2)⁻¹ * D (k + 2) w *
      Complex.exp (2 * Real.pi * Complex.I / (p (k + 2) : ℂ))
  let M : ℝ := C_D * Real.exp (C_D * (Real.log (R + 1)) ^ 2)
  have hbound : ∀ k (w : ℂ), w ∈ ball (0 : ℂ) R → ‖f k w‖ ≤ ((k + 2 : ℝ) ^ 2)⁻¹ * M :=
    fun k w hw ↦ by
      have hsq := sq_log_add_one_le (norm_nonneg w) (mem_ball_zero_iff.1 hw).le
      have hDw : ‖D (k + 2) w‖ ≤ M := (hD_bound (k + 2) (by omega) w).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsq hC_D)) hC_D
      dsimp only [f]; rw [norm_rotCoeff_term]
      exact mul_le_mul_of_nonneg_left hDw (by positivity)
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (w : ℂ) ↦ ∑ k ∈ s, f k w)
      (fun w ↦ ∑' k, f k w) atTop (ball 0 R) :=
    tendstoUniformlyOn_tsum (summable_inv_add_two_sq.mul_right M) hbound
  have hdiffOn : DifferentiableOn ℂ (rotCoeff D p) (ball 0 R) := by
    rw [show rotCoeff D p = fun w ↦ ∑' k, f k w from funext (rotCoeff_def D p)]
    exact hunif.differentiableOn
      (Eventually.of_forall fun s ↦ (Differentiable.fun_sum fun k _ ↦
        ((differentiable_const _).mul (hD_diff (k + 2) (by omega))).mul
          (differentiable_const _)).differentiableOn) isOpen_ball
  exact hdiffOn.differentiableAt (isOpen_ball.mem_nhds (by simp [R]))

/-- On `w = 2 ^ n` with `2 ≤ n`, `rotCoeff D p (2 ^ n)` collapses to `exp (2πi / p n)`. -/
theorem rotCoeff_two_pow {D : ℕ → ℂ → ℂ}
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    (p : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    rotCoeff D p ((2 : ℂ) ^ n) = Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ)) := by
  rw [rotCoeff_def, tsum_eq_single (n - 2)]
  · have hcast : ((n - 2 : ℕ) : ℂ) + 2 = n := by norm_cast; exact Nat.sub_add_cancel hn
    rw [show n - 2 + 2 = n from Nat.sub_add_cancel hn, hcast, hD_eval n hn n hn,
      ite_eq_left rfl, inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (by omega))), one_mul]
  · intro k hk
    rw [hD_eval (k + 2) (by omega) n hn, ite_eq_right (by omega : n ≠ k + 2), mul_zero, zero_mul]

/-- The combined bivariate entire map `F(z, w) = csMap p m (z, w) + (rotCoeff D p w * z, w)`. -/
noncomputable def combinedMap (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ)
    (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  csMap p m x + WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1]

/-- Unfolding identity for `Papers.arxiv_2503_20034.combinedMap`. -/
theorem combinedMap_def (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    combinedMap D p m x = csMap p m x + WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1] :=
  rfl

/-- First coordinate evaluation of `Papers.arxiv_2503_20034.combinedMap`. -/
@[simp, grind =]
theorem combinedMap_apply_zero (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    combinedMap D p m x 0 = csFirst p m (x 0) (x 1) + rotCoeff D p (x 1) * x 0 := by
  simp [combinedMap_def]

/-- Second coordinate evaluation of `Papers.arxiv_2503_20034.combinedMap`. -/
@[simp, grind =]
theorem combinedMap_apply_one (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    combinedMap D p m x 1 = csSecond (x 1) + x 1 := by
  simp [combinedMap_def]

/-- `combinedMap D p m` is entire holomorphic on `ℂ²`. -/
theorem differentiable_combinedMap {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) :
    Differentiable ℂ (combinedMap D p m) := by
  have hrot : Differentiable ℂ
      (fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1]) := by
    rw [differentiable_piLp]
    intro i; fin_cases i
    · exact ((differentiable_rotCoeff hD_diff hD_bound p).comp
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).differentiable).mul
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0).differentiable
    · exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).differentiable
  rw [show combinedMap D p m =
      fun x ↦ csMap p m x + WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1] from
    funext (combinedMap_def D p m)]
  exact (differentiable_csMap hp).add hrot

end RotCoeff

/-! ### Observation 1: Exact rotation action and primitive periodicity on `symmZeroLayer` -/

section Observation1

/-- On `w = 2 ^ n` (`2 ≤ n`), at any zero of `csMap p m`, `combinedMap D p m` acts as
`(planeRot (p n) z, 2 ^ n)`. -/
theorem combinedMap_apply_two_pow_of_csMap_eq_zero {D : ℕ → ℂ → ℂ}
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    (p m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hcs : csMap p m (WithLp.toLp 2 ![z, (2 : ℂ) ^ n]) = 0) :
    combinedMap D p m (WithLp.toLp 2 ![z, (2 : ℂ) ^ n]) =
      WithLp.toLp 2 ![planeRot (p n) z, (2 : ℂ) ^ n] := by
  rw [combinedMap_def, hcs, zero_add]
  ext i; fin_cases i
  · simp [rotCoeff_two_pow hD_eval p hn, planeRot_apply]
  · simp

/-- On every point `x ∈ symmZeroLayer (p n) (m n) n` (`2 ≤ n`), `combinedMap D p m` acts by
`planeRot (p n)` on the first coordinate while fixing the second coordinate `2 ^ n`. -/
theorem combinedMap_apply_symmZeroLayer {D : ℕ → ℂ → ℂ}
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    (p m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ symmZeroLayer (p n) (m n) n) :
    combinedMap D p m x = WithLp.toLp 2 ![planeRot (p n) (x 0), (2 : ℂ) ^ n] := by
  rw [mem_symmZeroLayer_iff] at hx
  obtain ⟨j, hj1, hjm, l, _, rfl⟩ := hx
  exact combinedMap_apply_two_pow_of_csMap_eq_zero hD_eval p m hn
    (csMap_root p m (by omega : 1 ≤ n) hj1 hjm l)

/-- Every iterate `(combinedMap D p m)^[k]` of a point `x ∈ symmZeroLayer (p n) (m n) n`
(`2 ≤ n`) equals `WithLp.toLp 2 ![(planeRot (p n))^[k] (x 0), (2 : ℂ) ^ n]`. -/
theorem combinedMap_iterate_symmZeroLayer {D : ℕ → ℂ → ℂ}
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    (p m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ symmZeroLayer (p n) (m n) n) (k : ℕ) :
    (combinedMap D p m)^[k] x =
      WithLp.toLp 2 ![(planeRot (p n))^[k] (x 0), (2 : ℂ) ^ n] := by
  rw [mem_symmZeroLayer_iff] at hx
  obtain ⟨j, hj1, hjm, l, _, rfl⟩ := hx
  induction k with
  | zero => ext i; fin_cases i <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hrot : (planeRot (p n))^[k]
        (WithLp.toLp 2 ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) /
          (j : ℂ), (2 : ℂ) ^ n] 0) =
        Complex.exp (2 * Real.pi * Complex.I * ((l + k : ℕ) : ℂ) / (p n : ℂ)) /
          (j : ℂ) := by
      simp only [Matrix.cons_val_zero, planeRot_iterate, Nat.cast_add]
      rw [mul_div_assoc', ← Complex.exp_add]
      congr 2; ring
    have hcs : csMap p m (WithLp.toLp 2
        ![(planeRot (p n))^[k] (WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
            (2 : ℂ) ^ n] 0), (2 : ℂ) ^ n]) = 0 := by
      rw [hrot]
      exact csMap_root p m (by omega : 1 ≤ n) hj1 hjm (l + k)
    exact combinedMap_apply_two_pow_of_csMap_eq_zero hD_eval p m hn hcs

/-- Every point `x ∈ symmZeroLayer (p n) (m n) n` (`2 ≤ n`, `1 ≤ p n`) is a `(p n)`-primitive
periodic point of `combinedMap D p m`. -/
theorem isPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer {D : ℕ → ℂ → ℂ}
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    (p m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p n) {x : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ symmZeroLayer (p n) (m n) n) :
    IsPrimitivePeriodicPt (combinedMap D p m) (p n) x := by
  have hx' := hx
  rw [mem_symmZeroLayer_iff] at hx'
  obtain ⟨j, hj1, _, l, _, rfl⟩ := hx'
  have hx0 : (WithLp.toLp 2
      ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
        (2 : ℂ) ^ n] : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (Nat.cast_ne_zero.2 (by omega))
  rw [isPrimitivePeriodicPt_iff_iterate]
  refine ⟨hp, ?_, fun r hr1 hrp heq ↦ ?_⟩
  · rw [combinedMap_iterate_symmZeroLayer hD_eval p m hn hx (p n), planeRot_iterate_self]
    ext i; fin_cases i <;> rfl
  · rw [combinedMap_iterate_symmZeroLayer hD_eval p m hn hx r] at heq
    have h0 : (planeRot (p n))^[r] (WithLp.toLp 2
        ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
          (2 : ℂ) ^ n] 0) =
        WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
            (2 : ℂ) ^ n] 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
    exact (isPrimitivePeriodicPt_planeRot_of_ne_zero hp hx0).iterate_ne hr1 hrp h0

end Observation1

/-! ### Cyclotomic product identity and Observation 2 (Jacobian isolation) -/

section Observation2

/-- Cyclotomic product identity: for `1 ≤ p` and any `a : ℂ`,
`∏ l ∈ Finset.range p, (1 + a * exp (2πi l / p)) = 1 - (-a) ^ p`. -/
theorem prod_one_add_rootOfUnity_eq (p : ℕ) (hp : 1 ≤ p) (a : ℂ) :
    ∏ l ∈ Finset.range p, (1 + a * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ))) =
      1 - (-a) ^ p := by
  have : NeZero p := ⟨by omega⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  have hpow := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (-a) (by omega)
  rw [one_pow] at hpow
  rw [hpow]
  refine Finset.prod_nbij (fun l : ℕ ↦ ζ ^ l) (fun l _ ↦ ?_) (fun u hu v hv huv ↦ ?_)
    (fun μ hμ ↦ ?_) (fun l _ ↦ ?_)
  · rw [Polynomial.mem_nthRootsFinset (by omega : 0 < p), ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow]
  · exact hζ.pow_inj (Finset.mem_range.1 hu) (Finset.mem_range.1 hv) huv
  · rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega : 0 < p)] at hμ
    obtain ⟨l, hlt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨l, Finset.mem_coe.2 (Finset.mem_range.2 hlt), rfl⟩
  · have hζl : ζ ^ l = Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hζl]; ring

/-- Counterexample refuting the sign error `1 - a ^ p` in the cyclotomic product identity: at
`p = 3` and `a = 1`, the product evaluates to `2`, whereas `1 - (1 : ℂ) ^ 3 = 0`. -/
theorem prod_one_add_rootOfUnity_sign_erratum_counterexample :
    (∏ l ∈ Finset.range 3,
        (1 + (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (3 : ℂ))) = 2) ∧
      ((1 : ℂ) - (1 : ℂ) ^ 3 = 0) ∧
      ((2 : ℂ) ≠ (1 : ℂ) - (1 : ℂ) ^ 3) := by
  have hprod : ∏ l ∈ Finset.range 3,
      (1 + (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (3 : ℂ))) = 2 := by
    simpa using (prod_one_add_rootOfUnity_eq 3 (by norm_num) 1).trans (by norm_num)
  exact ⟨hprod, by norm_num, by norm_num⟩

private lemma differentiable_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → E} (hf : Differentiable ℂ f) (k : ℕ) : Differentiable ℂ (f^[k]) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih => simpa only [Function.iterate_succ] using ih.comp hf

private noncomputable def rotTermMap (D : ℕ → ℂ → ℂ) (p : ℕ → ℕ)
    (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1]

private lemma differentiable_rotTermMap {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (p : ℕ → ℕ) : Differentiable ℂ (rotTermMap D p) := by
  rw [differentiable_piLp]
  intro i; fin_cases i
  · exact ((differentiable_rotCoeff hD_diff hD_bound p).comp
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).differentiable).mul
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0).differentiable
  · exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).differentiable

private lemma fderiv_rotTermMap_single_zero {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (p : ℕ → ℕ) (y : EuclideanSpace ℂ (Fin 2)) :
    fderiv ℂ (rotTermMap D p) y (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      rotCoeff D p (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  let γ : ℂ → EuclideanSpace ℂ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z, y 1]
  have hγ_eq : γ = fun z ↦ y + (z - y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
    ext z i; fin_cases i <;> simp [γ, EuclideanSpace.single]
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (y 0) := by
    rw [hγ_eq]
    simpa only [one_smul] using
      (((hasDerivAt_id' (y 0)).sub_const (y 0)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).const_add y
  have hγ_val : γ (y 0) = y := by ext i; fin_cases i <;> rfl
  have hF : HasFDerivAt (rotTermMap D p) (fderiv ℂ (rotTermMap D p) y) (γ (y 0)) :=
    hγ_val.symm ▸ ((differentiable_rotTermMap hD_diff hD_bound p) y).hasFDerivAt
  have hcomp_eq : rotTermMap D p ∘ γ =
      fun z ↦ WithLp.toLp 2 ![0, y 1] +
        (rotCoeff D p (y 1) * z) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
    ext z i; fin_cases i <;> simp [rotTermMap, γ, EuclideanSpace.single]
  have hcomp2 : HasDerivAt (rotTermMap D p ∘ γ)
      (rotCoeff D p (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (y 0) := by
    rw [hcomp_eq]
    have hmul : HasDerivAt (fun z : ℂ ↦ rotCoeff D p (y 1) * z) (rotCoeff D p (y 1)) (y 0) := by
      simpa only [mul_one] using (hasDerivAt_id' (y 0)).const_mul (rotCoeff D p (y 1))
    exact (hmul.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).const_add
      (WithLp.toLp 2 ![0, y 1])
  exact (hF.comp_hasDerivAt (y 0) hγ_deriv).unique hcomp2

private lemma fderiv_rotTermMap_single_one_apply_one {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (p : ℕ → ℕ) (y : EuclideanSpace ℂ (Fin 2)) :
    (fderiv ℂ (rotTermMap D p) y (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) 1 = 1 := by
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ rotTermMap D p x 1)
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).comp (fderiv ℂ (rotTermMap D p) y)) y :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 (rotTermMap D p y) 1).comp y
      ((differentiable_rotTermMap hD_diff hD_bound p) y).hasFDerivAt
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ rotTermMap D p x 1)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1) y :=
    PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 y 1
  have heq := DFunLike.congr_fun (hcomp.unique hproj) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  simpa [EuclideanSpace.single] using heq

/-- Action of `fderiv ℂ (combinedMap D p m) y` on the first basis vector `e₀`:
it scales `e₀` by `∂_z g₁(y) + rotCoeff D p (y 1)`. -/
theorem fderiv_combinedMap_single_zero {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) (y : EuclideanSpace ℂ (Fin 2)) :
    fderiv ℂ (combinedMap D p m) y (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      (deriv (fun z ↦ csFirst p m z (y 1)) (y 0) + rotCoeff D p (y 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  have hfun : combinedMap D p m = csMap p m + rotTermMap D p :=
    funext (combinedMap_def D p m)
  have hadd := ((differentiable_csMap (m := m) hp) y).hasFDerivAt.add
    ((differentiable_rotTermMap hD_diff hD_bound p) y).hasFDerivAt
  rw [hfun, hadd.fderiv, add_apply, fderiv_csMap_single_zero hp y,
    fderiv_rotTermMap_single_zero hD_diff hD_bound p y, add_smul]
  congr 1; ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Action of `fderiv ℂ (combinedMap D p m) y` on the second basis vector `e₁`:
it has upper-triangular form `b • e₀ + (1 + Q'(y 1)) • e₁`. -/
theorem fderiv_combinedMap_single_one {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) (y : EuclideanSpace ℂ (Fin 2)) :
    ∃ b : ℂ,
      fderiv ℂ (combinedMap D p m) y (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        b • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          (1 + deriv dyadicProd (y 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  have hfun : combinedMap D p m = csMap p m + rotTermMap D p :=
    funext (combinedMap_def D p m)
  have hadd := ((differentiable_csMap (m := m) hp) y).hasFDerivAt.add
    ((differentiable_rotTermMap hD_diff hD_bound p) y).hasFDerivAt
  have h1 : (fderiv ℂ (combinedMap D p m) y (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) 1 =
      1 + deriv dyadicProd (y 1) := by
    rw [hfun, hadd.fderiv, add_apply, PiLp.add_apply,
      fderiv_csMap_single_one_apply_one hp y,
      fderiv_rotTermMap_single_one_apply_one hD_diff hD_bound p y, add_comm]
  refine ⟨(fderiv ℂ (combinedMap D p m) y (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) 0, ?_⟩
  ext i; fin_cases i <;> simp [h1, EuclideanSpace.single]

/-- Upper-triangular chain rule for the `k`-th iterate of `combinedMap D p m` at any point
`x ∈ symmZeroLayer (p n) (m n) n` (`2 ≤ n`). -/
theorem fderiv_combinedMap_iterate_symmZeroLayer {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ symmZeroLayer (p n) (m n) n) (k : ℕ) :
    (fderiv ℂ ((combinedMap D p m)^[k]) x (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
        (∏ r ∈ Finset.range k,
          (deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (((combinedMap D p m)^[r] x) 0) +
            Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ)))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∧
      ∃ b : ℂ, fderiv ℂ ((combinedMap D p m)^[k]) x (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        b • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          ((1 + deriv dyadicProd ((2 : ℂ) ^ n)) ^ k) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  have hF_diff := differentiable_combinedMap hD_diff hD_bound hp m
  induction k with
  | zero => exact ⟨by simp, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨ih0, b_k, ih1⟩
    set y_k : EuclideanSpace ℂ (Fin 2) := (combinedMap D p m)^[k] x
    have hyk_1 : y_k 1 = (2 : ℂ) ^ n := by
      simp [y_k, combinedMap_iterate_symmZeroLayer hD_eval p m hn hx k]
    have hcomp : fderiv ℂ ((combinedMap D p m)^[k + 1]) x =
        (fderiv ℂ (combinedMap D p m) y_k).comp (fderiv ℂ ((combinedMap D p m)^[k]) x) := by
      rw [Function.iterate_succ' (combinedMap D p m) k]
      exact fderiv_comp x (hF_diff y_k) ((differentiable_iterate hF_diff k) x)
    have hFy0 : fderiv ℂ (combinedMap D p m) y_k (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
        (deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (y_k 0) +
          Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      rw [fderiv_combinedMap_single_zero hD_diff hD_bound hp m y_k, hyk_1,
        rotCoeff_two_pow hD_eval p hn]
    obtain ⟨b', hFy1⟩ := fderiv_combinedMap_single_one hD_diff hD_bound hp m y_k
    rw [hyk_1] at hFy1
    set α_k : ℂ := deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (y_k 0) +
      Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))
    constructor
    · rw [hcomp, ContinuousLinearMap.comp_apply, ih0, map_smul, hFy0, smul_smul,
        Finset.prod_range_succ, mul_comm]
    · refine ⟨b_k * α_k + (1 + deriv dyadicProd ((2 : ℂ) ^ n)) ^ k * b', ?_⟩
      rw [hcomp, ContinuousLinearMap.comp_apply, ih1, map_add, map_smul, map_smul, hFy0, hFy1]
      simp only [smul_smul, smul_add, α_k]; rw [pow_succ']; module

private lemma prod_orbit_diag_eq {D : ℕ → ℂ → ℂ}
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    (p m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p n)
    {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ symmZeroLayer (p n) (m n) n) :
    let a : ℂ := deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (x 0)
    a ≠ 0 ∧
      (∏ r ∈ Finset.range (p n),
        (deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (((combinedMap D p m)^[r] x) 0) +
          Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ)))) =
        1 - (-a) ^ (p n) := by
  intro a
  have ha_ne : a ≠ 0 := by
    have hx' := hx; rw [mem_symmZeroLayer_iff] at hx'
    obtain ⟨j, hj1, hjm, l, _, rfl⟩ := hx'
    simpa [a] using deriv_csFirst_z_ne_zero (by omega : 1 ≤ n) hp hj1 hjm l
  refine ⟨ha_ne, ?_⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))
  have hζ_pow : ζ ^ (p n) = 1 := by
    rw [← Complex.exp_nat_mul]
    have hpn_ne : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show (p n : ℂ) * (2 * Real.pi * Complex.I / (p n : ℂ)) = 2 * Real.pi * Complex.I from by
      field_simp [hpn_ne], Complex.exp_two_pi_mul_I]
  have hfactor : ∀ r ∈ Finset.range (p n),
      deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (((combinedMap D p m)^[r] x) 0) + ζ =
        ζ * (1 + a * Complex.exp (2 * Real.pi * Complex.I * ((p n - 1 - r : ℕ) : ℂ) /
          (p n : ℂ))) := fun r hr ↦ by
    have hr_lt : r < p n := Finset.mem_range.1 hr
    have hiter0 : ((combinedMap D p m)^[r] x) 0 =
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (p n : ℂ)) * x 0 := by
      simp [combinedMap_iterate_symmZeroLayer hD_eval p m hn hx r, planeRot_iterate]
    have hderiv_r : deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n))
        (((combinedMap D p m)^[r] x) 0) =
        Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ) / (p n : ℂ))) * a := by
      rw [hiter0]; exact deriv_csFirst_z_rot_equivariant p m (by omega : 1 ≤ n) r (x 0)
    have hexp_eq : ζ * Complex.exp (2 * Real.pi * Complex.I * ((p n - 1 - r : ℕ) : ℂ) /
        (p n : ℂ)) = Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ) / (p n : ℂ))) := by
      dsimp only [ζ]; rw [← Complex.exp_add]
      have hpn_ne : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hcast : ((p n - 1 - r : ℕ) : ℂ) + 1 = (p n : ℂ) - (r : ℂ) := by
        have h := congrArg (Nat.cast (R := ℂ)) (by omega : (p n - 1 - r : ℕ) + 1 + r = p n)
        push_cast at h; linear_combination h
      have harg : 2 * Real.pi * Complex.I / (p n : ℂ) +
          2 * Real.pi * Complex.I * ((p n - 1 - r : ℕ) : ℂ) / (p n : ℂ) =
          2 * Real.pi * Complex.I + -(2 * Real.pi * Complex.I * (r : ℂ) / (p n : ℂ)) := by
        calc 2 * Real.pi * Complex.I / (p n : ℂ) +
              2 * Real.pi * Complex.I * ((p n - 1 - r : ℕ) : ℂ) / (p n : ℂ)
            = 2 * Real.pi * Complex.I * (((p n - 1 - r : ℕ) : ℂ) + 1) / (p n : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * ((p n : ℂ) - (r : ℂ)) / (p n : ℂ) := by rw [hcast]
          _ = 2 * Real.pi * Complex.I + -(2 * Real.pi * Complex.I * (r : ℂ) / (p n : ℂ)) := by
              field_simp [hpn_ne]; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rw [hderiv_r, mul_add, mul_one, mul_left_comm ζ a _, hexp_eq]; ring
  calc ∏ r ∈ Finset.range (p n),
        (deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (((combinedMap D p m)^[r] x) 0) + ζ)
      = ∏ r ∈ Finset.range (p n), (ζ * (1 + a *
          Complex.exp (2 * Real.pi * Complex.I * ((p n - 1 - r : ℕ) : ℂ) / (p n : ℂ)))) :=
        Finset.prod_congr rfl hfactor
    _ = (∏ _r ∈ Finset.range (p n), ζ) * (∏ r ∈ Finset.range (p n), (1 + a *
          Complex.exp (2 * Real.pi * Complex.I * ((p n - 1 - r : ℕ) : ℂ) / (p n : ℂ)))) :=
        Finset.prod_mul_distrib
    _ = 1 * ∏ u ∈ Finset.range (p n),
          (1 + a * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / (p n : ℂ))) := by
        rw [Finset.prod_const, Finset.card_range, hζ_pow]
        congr 1
        exact Finset.prod_range_reflect
          (fun u ↦ 1 + a * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / (p n : ℂ))) (p n)
    _ = 1 - (-a) ^ (p n) := by rw [one_mul, prod_one_add_rootOfUnity_eq (p n) hp a]

/-- Every point `x ∈ symmZeroLayer (p n) (m n) n` (`2 ≤ n`, `1 ≤ p n`) is an isolated
`(p n)`-periodic point of `combinedMap D p m`. -/
theorem isIsolatedPeriodicPt_combinedMap_of_mem_symmZeroLayer {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ symmZeroLayer (p n) (m n) n) :
    IsIsolatedPeriodicPt (combinedMap D p m) (p n) x := by
  have hF_diff := differentiable_combinedMap hD_diff hD_bound hp m
  have hfix : (combinedMap D p m)^[p n] x = x :=
    (isPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer hD_eval p m hn (hp n) hx).iterate_eq
  obtain ⟨hf0, b, hf1⟩ :=
    fderiv_combinedMap_iterate_symmZeroLayer hD_diff hD_bound hD_eval hp m hn hx (p n)
  obtain ⟨ha_ne, hprod_eq⟩ := prod_orbit_diag_eq hD_eval p m hn (hp n) hx
  set a : ℂ := deriv (fun z ↦ csFirst p m z ((2 : ℂ) ^ n)) (x 0)
  have hdiag0 : (1 - (-a) ^ (p n)) - 1 ≠ 0 := by
    rw [sub_sub_cancel_left, neg_ne_zero]; exact pow_ne_zero _ (neg_ne_zero.2 ha_ne)
  have hdiag1 : (1 + deriv dyadicProd ((2 : ℂ) ^ n)) ^ (p n) - 1 ≠ 0 :=
    sub_ne_zero.2 (one_add_deriv_dyadicProd_two_pow_pow_ne_one (by omega : 1 ≤ n) (hp n))
  refine isIsolatedPeriodicPt_of_upperTriangular_fderiv hF_diff hfix (b := b) hdiag0 hdiag1 ?_ ?_
  · rw [sub_apply, ContinuousLinearMap.id_apply, hf0, hprod_eq]; module
  · rw [sub_apply, ContinuousLinearMap.id_apply, hf1]; module

/-- Every point `x ∈ symmZeroLayer (p n) (m n) n` (`2 ≤ n`, `1 ≤ p n`) is an isolated
`(p n)`-primitive periodic point of `combinedMap D p m`. -/
theorem isIsolatedPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ symmZeroLayer (p n) (m n) n) :
    IsIsolatedPrimitivePeriodicPt (combinedMap D p m) (p n) x :=
  ⟨isPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer hD_eval p m hn (hp n) hx,
    isIsolatedPeriodicPt_combinedMap_of_mem_symmZeroLayer hD_diff hD_bound hD_eval hp m hn hx⟩

end Observation2

/-! ### Observation 3: Uniform growth bound, order zero, `8 * ·` scaling, and transcendence -/

section Observation3AndScaling

/-- Uniform lower bound `1 ≤ maxModulus (combinedMap D p m) r` for all `0 ≤ r`. -/
theorem one_le_maxModulus_combinedMap {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ maxModulus (combinedMap D p m) r := by
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Metric.closedBall 0 r := by
    simpa [mem_closedBall_zero_iff] using hr
  calc (1 : ℝ) = ‖combinedMap D p m 0 1‖ := by simp [csSecond_def, dyadicProd_zero]
    _ ≤ ‖combinedMap D p m 0‖ := PiLp.norm_apply_le (combinedMap D p m 0) 1
    _ ≤ maxModulus (combinedMap D p m) r :=
      norm_le_maxModulus (differentiable_combinedMap hD_diff hD_bound hp m).continuous h0

private lemma norm_toLp_fin2_le (u v : ℂ) : ‖WithLp.toLp 2 ![u, v]‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 ![u, v]‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [norm_nonneg u, norm_nonneg v]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v]), norm_nonneg u, norm_nonneg v]

/-- Uniform pointwise growth bound for `combinedMap D p m` depending only on `C_D`. -/
theorem norm_combinedMap_le {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖combinedMap D p m x‖ ≤
      (Real.exp 5 + 2 * max C_D 1 * Real.exp 1) *
        Real.exp ((max C_D 1 + 2) * (Real.log (‖x‖ + 1)) ^ 2) := by
  set C₀ : ℝ := max C_D 1
  set L : ℝ := Real.log (‖x‖ + 1)
  have hC₀_ge : 1 ≤ C₀ := le_max_right C_D 1
  have hCD_le : C_D ≤ C₀ := le_max_left C_D 1
  have hCD_nn : 0 ≤ C_D := nonneg_of_dispatcher_bound hD_bound
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [norm_nonneg x])
  have hx_exp : ‖x‖ + 1 ≤ Real.exp (L ^ 2 + 1) := by
    calc ‖x‖ + 1 = Real.exp L := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (L ^ 2 + 1) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (L - 1 / 2)])
  have hL1_sq := sq_log_add_one_le (norm_nonneg (x 1)) (PiLp.norm_apply_le x 1)
  have hcs : ‖csMap p m x‖ ≤ Real.exp 5 * Real.exp ((C₀ + 2) * L ^ 2) := by
    calc ‖csMap p m x‖ ≤ Real.exp (2 * L ^ 2 + 5) := norm_csMap_le hp x
      _ = Real.exp 5 * Real.exp (2 * L ^ 2) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp 5 * Real.exp ((C₀ + 2) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg L]))
          (Real.exp_nonneg _)
  have hrot0 : ‖rotCoeff D p (x 1) * x 0‖ ≤ C₀ * Real.exp 1 * Real.exp ((C₀ + 2) * L ^ 2) := by
    have hcoeff : ‖rotCoeff D p (x 1)‖ ≤ C₀ * Real.exp (C₀ * L ^ 2) :=
      (norm_rotCoeff_le hD_bound p (x 1)).trans <|
        mul_le_mul hCD_le (Real.exp_le_exp.2 (mul_le_mul hCD_le hL1_sq (sq_nonneg _)
          (by positivity))) (Real.exp_nonneg _) (by positivity)
    have hx0 : ‖x 0‖ ≤ Real.exp (L ^ 2 + 1) := (PiLp.norm_apply_le x 0).trans (by linarith)
    calc ‖rotCoeff D p (x 1) * x 0‖ = ‖rotCoeff D p (x 1)‖ * ‖x 0‖ := norm_mul _ _
      _ ≤ (C₀ * Real.exp (C₀ * L ^ 2)) * Real.exp (L ^ 2 + 1) :=
        mul_le_mul hcoeff hx0 (norm_nonneg _) (by positivity)
      _ = C₀ * Real.exp 1 * Real.exp ((C₀ + 1) * L ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc (C₀ : ℝ), ← Real.exp_add]; congr 2; ring
      _ ≤ C₀ * Real.exp 1 * Real.exp ((C₀ + 2) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg L])) (by positivity)
  have hrot1 : ‖x 1‖ ≤ C₀ * Real.exp 1 * Real.exp ((C₀ + 2) * L ^ 2) := by
    have hx1 : ‖x 1‖ ≤ Real.exp 1 * Real.exp (L ^ 2) :=
      ((PiLp.norm_apply_le x 1).trans (by linarith)).trans <|
        hx_exp.trans_eq (by rw [← Real.exp_add, add_comm])
    calc ‖x 1‖ ≤ 1 * Real.exp 1 * Real.exp (L ^ 2) := by simpa only [one_mul] using hx1
      _ ≤ C₀ * Real.exp 1 * Real.exp ((C₀ + 2) * L ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC₀_ge (Real.exp_nonneg _))
          (Real.exp_le_exp.2 (by nlinarith [sq_nonneg L])) (Real.exp_nonneg _) (by positivity)
  rw [combinedMap_def]
  calc ‖csMap p m x + WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1]‖
      ≤ ‖csMap p m x‖ + ‖WithLp.toLp 2 ![rotCoeff D p (x 1) * x 0, x 1]‖ := norm_add_le _ _
    _ ≤ Real.exp 5 * Real.exp ((C₀ + 2) * L ^ 2) + (‖rotCoeff D p (x 1) * x 0‖ + ‖x 1‖) :=
        add_le_add hcs (norm_toLp_fin2_le _ _)
    _ ≤ Real.exp 5 * Real.exp ((C₀ + 2) * L ^ 2) +
          (C₀ * Real.exp 1 * Real.exp ((C₀ + 2) * L ^ 2) +
            C₀ * Real.exp 1 * Real.exp ((C₀ + 2) * L ^ 2)) :=
        add_le_add le_rfl (add_le_add hrot0 hrot1)
    _ = (Real.exp 5 + 2 * C₀ * Real.exp 1) * Real.exp ((C₀ + 2) * L ^ 2) := by ring

/-- Uniform maximum-modulus upper bound for `combinedMap D p m` on closed balls of radius `r`. -/
theorem maxModulus_combinedMap_le {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) (r : ℝ) :
    maxModulus (combinedMap D p m) r ≤
      (Real.exp 5 + 2 * max C_D 1 * Real.exp 1) *
        Real.exp ((max C_D 1 + 2) * (Real.log (r + 1)) ^ 2) := by
  refine maxModulus_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
  have hsq := sq_log_add_one_le (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
  exact (norm_combinedMap_le hD_bound hp m x).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsq (by positivity)))
      (by positivity)

/-- `combinedMap D p m` has order zero. -/
theorem isOrderZero_combinedMap {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) :
    IsOrderZero (combinedMap D p m) :=
  isOrderZero_of_norm_le_exp_sq_log (norm_combinedMap_le hD_bound hp m)

/-- Rescaled and index-shifted combined map
`x ↦ 8⁻¹ • combinedMap D (p ∘ (· - 2)) (m ∘ (· - 2)) (8 • x)`, mapping `Z_{n+2}` into
`Metric.ball 0 (2 ^ n)` for every `n : ℕ`. -/
noncomputable def scaledCombinedMap (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ)
    (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (8⁻¹ : ℂ) • combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) ((8 : ℂ) • x)

/-- Unfolding identity for `Papers.arxiv_2503_20034.scaledCombinedMap`. -/
theorem scaledCombinedMap_def (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    scaledCombinedMap D p m x =
      (8⁻¹ : ℂ) • combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) ((8 : ℂ) • x) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2503_20034.scaledCombinedMap`. -/
@[simp, grind =]
theorem scaledCombinedMap_apply (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    scaledCombinedMap D p m x =
      (8⁻¹ : ℂ) • combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) ((8 : ℂ) • x) :=
  rfl

/-- `scaledCombinedMap D p m` is entire holomorphic on `ℂ²`. -/
theorem differentiable_scaledCombinedMap {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) :
    Differentiable ℂ (scaledCombinedMap D p m) := by
  rw [show scaledCombinedMap D p m = fun x ↦ (8⁻¹ : ℂ) •
      combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) ((8 : ℂ) • x) from
    funext (scaledCombinedMap_def D p m)]
  exact ((differentiable_combinedMap hD_diff hD_bound (fun k ↦ hp (k - 2))
    (fun k ↦ m (k - 2))).comp (differentiable_id.const_smul (8 : ℂ))).const_smul (8⁻¹ : ℂ)

/-- `scaledCombinedMap D p m` has order zero. -/
theorem isOrderZero_scaledCombinedMap {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) :
    IsOrderZero (scaledCombinedMap D p m) := by
  rw [show scaledCombinedMap D p m = fun x ↦ (8⁻¹ : ℂ) •
      combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) ((8 : ℂ) • x) from
    funext (scaledCombinedMap_def D p m)]
  exact ((isOrderZero_combinedMap hD_bound (fun k ↦ hp (k - 2))
    (fun k ↦ m (k - 2))).comp_smul (8 : ℂ)).const_smul (8⁻¹ : ℂ)

/-- For every `n : ℕ`, `Metric.ball 0 (2 ^ n)` contains at least `m n` isolated `(p n)`-primitive
periodic points of `scaledCombinedMap D p m`. -/
theorem isolatedPrimitivePeriodicCount_scaledCombinedMap_ge {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    (hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) (n : ℕ) :
    (m n : ℕ∞) ≤
      isolatedPrimitivePeriodicCount (scaledCombinedMap D p m) (p n) ((2 : ℝ) ^ n) := by
  let p' : ℕ → ℕ := fun k ↦ p (k - 2)
  let m' : ℕ → ℕ := fun k ↦ m (k - 2)
  have hp' : ∀ k, 1 ≤ p' k := fun k ↦ hp (k - 2)
  have hconj : scaledCombinedMap D p m =
      fun x ↦ ((8 : ℝ)⁻¹ : ℂ) • combinedMap D p' m' (((8 : ℝ) : ℂ) • x) :=
    funext (scaledCombinedMap_def D p m)
  rw [hconj, isolatedPrimitivePeriodicCount_scaleConj (combinedMap D p' m') (p n)
    (by norm_num : (0 : ℝ) < 8) ((2 : ℝ) ^ n)]
  let S : Finset (EuclideanSpace ℂ (Fin 2)) := symmZeroLayerFinset (p n) (m n) (n + 2)
  have hS_ball : ∀ x ∈ S, x ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) (8 * (2 : ℝ) ^ n) := by
    intro x hx
    have hx_layer : x ∈ symmZeroLayer (p n) (m n) (n + 2) := by
      rw [← coe_symmZeroLayerFinset]; exact Finset.mem_coe.2 hx
    have hlt : (2 : ℝ) ^ (n + 2) + 1 ≤ 8 * (2 : ℝ) ^ n := by
      have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) :=
        (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h8 : 8 * (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_add]; norm_num; ring
      linarith
    exact Metric.ball_subset_ball hlt (symmZeroLayer_subset_ball (p n) (m n) (n + 2) hx_layer)
  have hS_per : ∀ x ∈ S, IsIsolatedPrimitivePeriodicPt (combinedMap D p' m') (p n) x := by
    intro x hx
    have hx_layer : x ∈ symmZeroLayer (p' (n + 2)) (m' (n + 2)) (n + 2) := by
      simpa only [p', m', Nat.add_sub_cancel, ← coe_symmZeroLayerFinset] using Finset.mem_coe.2 hx
    simpa [p'] using isIsolatedPrimitivePeriodicPt_combinedMap_of_mem_symmZeroLayer
      hD_diff hD_bound hD_eval hp' m' (by omega : 2 ≤ n + 2) hx_layer
  have hcard : m n ≤ S.card := by
    dsimp only [S]; rw [card_symmZeroLayerFinset]
    exact Nat.le_mul_of_pos_right (m n) (hp n)
  exact (Nat.cast_le.2 hcard).trans (card_le_isolatedPrimitivePeriodicCount hS_ball hS_per)

/-- Uniform logarithmic maximum-modulus bounds for `scaledCombinedMap D p m` with a positive
constant depending only on `C_D`. -/
theorem log_maxModulus_scaledCombinedMap_le {D : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m))
    (hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2))
    {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (m : ℕ → ℕ) :
    let C₀ : ℝ := max C_D 1
    let K₁ : ℝ := Real.exp 5 + 2 * C₀ * Real.exp 1
    let K₂ : ℝ := C₀ + 2
    let A : ℝ := 2 * K₂
    let B : ℝ := Real.log K₁ + 2 * K₂ * (Real.log 8) ^ 2
    let C : ℝ := max (4 * A + B / (Real.log 2) ^ 2) (max A B)
    0 < C ∧
      (∀ r : ℝ, 0 ≤ r → Real.log (maxModulus (scaledCombinedMap D p m) r) ≤
        C * (Real.log (r + 1)) ^ 2 + C) ∧
      (∀ r : ℝ, 2 ≤ r → Real.log (maxModulus (scaledCombinedMap D p m) r) ≤
        C * (Real.log r) ^ 2) := by
  intro C₀ K₁ K₂ A B C
  let p' : ℕ → ℕ := fun k ↦ p (k - 2)
  let m' : ℕ → ℕ := fun k ↦ m (k - 2)
  have hp' : ∀ k, 1 ≤ p' k := fun k ↦ hp (k - 2)
  have hK₁_gt : 1 < K₁ := by
    have : 1 < Real.exp 5 := Real.one_lt_exp_iff.2 (by norm_num)
    have : 0 ≤ 2 * C₀ * Real.exp 1 := by positivity
    dsimp only [K₁]; linarith
  have hK₂_pos : 0 < K₂ := by have : 1 ≤ C₀ := le_max_right C_D 1; dsimp only [K₂]; linarith
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hB_pos : 0 < B := by
    have : 0 < Real.log K₁ := Real.log_pos hK₁_gt
    have : 0 ≤ 2 * K₂ * (Real.log 8) ^ 2 := by positivity
    dsimp only [B]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hA_pos ((le_max_left A B).trans (le_max_right _ _))
  have hlog_le : ∀ r : ℝ, 0 ≤ r →
      Real.log (maxModulus (scaledCombinedMap D p m) r) ≤ A * (Real.log (r + 1)) ^ 2 + B := by
    intro r hr
    have hconj : scaledCombinedMap D p m =
        fun x ↦ ((8 : ℝ)⁻¹ : ℂ) • combinedMap D p' m' (((8 : ℝ) : ℂ) • x) :=
      funext (scaledCombinedMap_def D p m)
    have hmax_pos : 0 < maxModulus (scaledCombinedMap D p m) r := by
      rw [hconj, maxModulus_scaleConj (combinedMap D p' m') (by norm_num : (0 : ℝ) < 8) r]
      linarith [one_le_maxModulus_combinedMap hD_diff hD_bound hp' m' (by linarith : 0 ≤ 8 * r)]
    have hmax_le : maxModulus (scaledCombinedMap D p m) r ≤
        Real.exp (A * (Real.log (r + 1)) ^ 2 + B) := by
      rw [hconj, maxModulus_scaleConj (combinedMap D p' m') (by norm_num : (0 : ℝ) < 8) r]
      have hlog8 : Real.log (8 * r + 1) ≤ Real.log 8 + Real.log (r + 1) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by positivity) (by linarith)
      have hlog8_nn : 0 ≤ Real.log (8 * r + 1) := Real.log_nonneg (by linarith)
      have hsq : (Real.log (8 * r + 1)) ^ 2 ≤
          2 * (Real.log (r + 1)) ^ 2 + 2 * (Real.log 8) ^ 2 := by
        have hr_nn : 0 ≤ Real.log 8 + Real.log (r + 1) :=
          add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
        have h1 : (Real.log (8 * r + 1)) ^ 2 ≤ (Real.log 8 + Real.log (r + 1)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.log 8 - Real.log (r + 1))]
      have hexp_le : K₁ * Real.exp (K₂ * (Real.log (8 * r + 1)) ^ 2) ≤
          Real.exp (A * (Real.log (r + 1)) ^ 2 + B) := by
        rw [← Real.exp_log (by linarith : 0 < K₁), ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hmul := mul_le_mul_of_nonneg_left hsq hK₂_pos.le
        dsimp only [A, B]; linarith
      calc (8 : ℝ)⁻¹ * maxModulus (combinedMap D p' m') (8 * r)
          ≤ 1 * maxModulus (combinedMap D p' m') (8 * r) :=
            mul_le_mul_of_nonneg_right (by norm_num) (maxModulus_nonneg _ _)
        _ = maxModulus (combinedMap D p' m') (8 * r) := one_mul _
        _ ≤ K₁ * Real.exp (K₂ * (Real.log (8 * r + 1)) ^ 2) :=
            maxModulus_combinedMap_le hD_bound hp' m' (8 * r)
        _ ≤ Real.exp (A * (Real.log (r + 1)) ^ 2 + B) := hexp_le
    simpa only [Real.log_exp] using Real.log_le_log hmax_pos hmax_le
  refine ⟨hC_pos, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hAC : A ≤ C := (le_max_left A B).trans (le_max_right _ _)
    have hBC : B ≤ C := (le_max_right A B).trans (le_max_right _ _)
    exact (hlog_le r hr).trans (add_le_add (mul_le_mul_of_nonneg_right hAC (sq_nonneg _)) hBC)
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hlog_r1 : Real.log (r + 1) ≤ 2 * Real.log r := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by linarith) (by nlinarith : r + 1 ≤ r ^ 2)
    have hlog_r1_nn : 0 ≤ Real.log (r + 1) := Real.log_nonneg (by linarith)
    have hsq1 : (Real.log (r + 1)) ^ 2 ≤ 4 * (Real.log r) ^ 2 := by nlinarith
    have hsq2 : (Real.log 2) ^ 2 ≤ (Real.log r) ^ 2 := by nlinarith
    have hB_le : B ≤ (B / (Real.log 2) ^ 2) * (Real.log r) ^ 2 := by
      calc B = (B / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 :=
            (div_mul_cancel₀ B (pow_ne_zero 2 hlog2_pos.ne')).symm
        _ ≤ (B / (Real.log 2) ^ 2) * (Real.log r) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
    calc Real.log (maxModulus (scaledCombinedMap D p m) r)
        ≤ A * (Real.log (r + 1)) ^ 2 + B := hlog_le r (by linarith)
      _ ≤ A * (4 * (Real.log r) ^ 2) + (B / (Real.log 2) ^ 2) * (Real.log r) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hsq1 hA_pos.le) hB_le
      _ = (4 * A + B / (Real.log 2) ^ 2) * (Real.log r) ^ 2 := by ring
      _ ≤ C * (Real.log r) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

private lemma norm_dyadicProd_neg_two_pow_ge (k : ℕ) :
    (2 : ℝ) ^ (k * (k - 1) / 2) ≤ ‖dyadicProd (-(2 : ℂ) ^ k)‖ := by
  have ht := (multipliable_dyadicProd_factor (-(2 : ℂ) ^ k)).tendsto_prod_tprod_nat.norm
  rw [← dyadicProd_def] at ht
  have htend : Tendsto
      (fun M : ℕ ↦ ∏ j ∈ Finset.range M, ‖1 - (-(2 : ℂ) ^ k) / (2 : ℂ) ^ (j + 1)‖)
      atTop (𝓝 ‖dyadicProd (-(2 : ℂ) ^ k)‖) := ht.congr fun M ↦ norm_prod _ _
  refine ge_of_tendsto htend (eventually_atTop.2 ⟨k, fun M hM ↦ ?_⟩)
  have hnorm_fac : ∀ j : ℕ,
      ‖1 - (-(2 : ℂ) ^ k) / (2 : ℂ) ^ (j + 1)‖ = 1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1) := by
    intro j
    have hfac : 1 - (-(2 : ℂ) ^ k) / (2 : ℂ) ^ (j + 1) =
        (((1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hfac, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsub : ∏ j ∈ Finset.range k, (1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1)) ≤
      ∏ j ∈ Finset.range M, (1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1)) := by
    rw [show M = k + (M - k) by omega, Finset.prod_range_add]
    refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity) ?_
    induction (M - k) with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ]
      have hfac : 1 ≤ 1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (k + t + 1) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ (k + t + 1) by positivity]
      exact one_le_mul_of_one_le_of_one_le ih hfac
  have hterm_ge : ∀ j ∈ Finset.range k,
      (2 : ℝ) ^ (k - 1 - j) ≤ 1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.1 hj
    have hpow : (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (k - 1 - j) := by
      nth_rw 1 [show k = (j + 1) + (k - 1 - j) by omega]
      rw [pow_add, mul_div_cancel_left₀ _ (by positivity)]
    linarith
  have hsum_eq : ∑ j ∈ Finset.range k, (k - 1 - j) = k * (k - 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j ↦ j) k
    have h2 := Finset.sum_range_id_mul_two k
    omega
  calc (2 : ℝ) ^ (k * (k - 1) / 2)
      = (2 : ℝ) ^ (∑ j ∈ Finset.range k, (k - 1 - j)) := by rw [hsum_eq]
    _ = ∏ j ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ j ∈ Finset.range k, (1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm_ge
    _ ≤ ∏ j ∈ Finset.range M, (1 + (2 : ℝ) ^ k / (2 : ℝ) ^ (j + 1)) := hsub
    _ = ∏ j ∈ Finset.range M, ‖1 - (-(2 : ℂ) ^ k) / (2 : ℂ) ^ (j + 1)‖ :=
        Finset.prod_congr rfl fun j _ ↦ (hnorm_fac j).symm

/-- `combinedMap D p m` is transcendental (not polynomially bounded along `cobounded`). -/
theorem not_isBigO_pow_combinedMap (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (N : ℕ) :
    ¬ (combinedMap D p m =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun x ↦ ‖x‖ ^ N)) := by
  intro hbig
  rw [isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [(Filter.hasBasis_cobounded_norm (E := EuclideanSpace ℂ (Fin 2))).eventually_iff] at hC
  obtain ⟨R, -, hR⟩ := hC
  have hR' : ∀ x, R ≤ ‖x‖ → ‖combinedMap D p m x‖ ≤ C * ‖‖x‖ ^ N‖ := fun x hx ↦ hR hx
  have hC_nn : 0 ≤ C := by
    let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, ((max R 1 : ℝ) : ℂ)]
    have hy : max R 1 ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [y, Real.sqrt_sq (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right R 1))]
    have hCy := hR' y (le_trans (le_max_left R 1) hy)
    have hpow_pos : 0 < ‖y‖ ^ N := pow_pos (lt_of_lt_of_le (by norm_num) hy) N
    nlinarith [norm_nonneg (combinedMap D p m y),
      show ‖(‖y‖ ^ N)‖ = ‖y‖ ^ N from Real.norm_of_nonneg hpow_pos.le]
  obtain ⟨k0, hk0⟩ := exists_nat_gt (max R (2 * C + 2))
  set k : ℕ := max k0 (2 * N + 5)
  have hk_gt : max R (2 * C + 2) < (2 : ℝ) ^ k := by
    have hk_nat : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have hk0_le : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k0 (2 * N + 5)
    linarith
  let x_k : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, -(2 : ℂ) ^ k]
  have hx_norm : ‖x_k‖ = (2 : ℝ) ^ k := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x_k, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
  have hbound := hR' x_k (hx_norm ▸ (le_trans (le_max_left R (2 * C + 2)) hk_gt.le))
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x_k) N), hx_norm] at hbound
  have hexp_ge : k * (N + 2) ≤ k * (k - 1) / 2 := by
    have : 2 * (k * (N + 2)) ≤ k * (k - 1) := by
      calc 2 * (k * (N + 2)) = k * (2 * N + 4) := by ring
        _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by have := le_max_right k0 (2 * N + 5); omega)
    omega
  have hprod_ge : ((2 : ℝ) ^ k) ^ (N + 2) ≤ ‖dyadicProd (-(2 : ℂ) ^ k)‖ :=
    (pow_mul 2 k (N + 2)).symm.le.trans
      ((pow_le_pow_right₀ (by norm_num) hexp_ge).trans (norm_dyadicProd_neg_two_pow_ge k))
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by norm_num : (2 : ℝ) = (2 : ℝ) ^ 1).le.trans
      (pow_le_pow_right₀ (by norm_num) (by have := le_max_right k0 (2 * N + 5); omega))
  have h2k_N1_ge2 : (2 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (N + 1) :=
    h2k_ge2.trans (le_self_pow₀ (by linarith) (by omega))
  have hlow : (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (N + 2) ≤ ‖combinedMap D p m x_k‖ := by
    have htri : ‖dyadicProd (-(2 : ℂ) ^ k)‖ - (2 : ℝ) ^ k ≤
        ‖dyadicProd (-(2 : ℂ) ^ k) + -(2 : ℂ) ^ k‖ := by
      simpa [sub_eq_add_neg] using norm_sub_norm_le (dyadicProd (-(2 : ℂ) ^ k)) ((2 : ℂ) ^ k)
    have heq : ((2 : ℝ) ^ k) ^ (N + 2) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (N + 1) := by rw [pow_succ']
    calc (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (N + 2) ≤ ((2 : ℝ) ^ k) ^ (N + 2) - (2 : ℝ) ^ k := by
          nlinarith
      _ ≤ ‖dyadicProd (-(2 : ℂ) ^ k)‖ - (2 : ℝ) ^ k := by linarith
      _ ≤ ‖dyadicProd (-(2 : ℂ) ^ k) + -(2 : ℂ) ^ k‖ := htri
      _ = ‖(combinedMap D p m x_k) 1‖ := by simp [x_k, csSecond_def]
      _ ≤ ‖combinedMap D p m x_k‖ := PiLp.norm_apply_le _ 1
  have h2k_sq : 2 * C < ((2 : ℝ) ^ k) ^ 2 := by
    have hgt : 2 * C + 2 < (2 : ℝ) ^ k := (le_max_right R (2 * C + 2)).trans_lt hk_gt
    nlinarith
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ N := by positivity
  have hstrict : C * ((2 : ℝ) ^ k) ^ N < (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (N + 2) := by
    calc C * ((2 : ℝ) ^ k) ^ N = (1 / 2 : ℝ) * (2 * C) * ((2 : ℝ) ^ k) ^ N := by ring
      _ < (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ N := by nlinarith
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (N + 2) := by rw [mul_assoc, ← pow_add, Nat.add_comm 2 N]
  linarith

/-- `scaledCombinedMap D p m` is transcendental (not polynomially bounded along `cobounded`). -/
theorem not_isBigO_pow_scaledCombinedMap (D : ℕ → ℂ → ℂ) (p m : ℕ → ℕ) (N : ℕ) :
    ¬ (scaledCombinedMap D p m =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun x ↦ ‖x‖ ^ N)) := by
  intro hbig
  apply not_isBigO_pow_combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) N
  have ht : Tendsto (fun y : EuclideanSpace ℂ (Fin 2) ↦ (8⁻¹ : ℂ) • y)
      (cobounded (EuclideanSpace ℂ (Fin 2))) (cobounded (EuclideanSpace ℂ (Fin 2))) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact ((tendsto_norm_cobounded_atTop (E := EuclideanSpace ℂ (Fin 2))).const_mul_atTop
      (by norm_num : (0 : ℝ) < 8⁻¹)).congr fun y ↦ by simp [norm_smul]
  have h1 : (fun y ↦ combinedMap D (fun k ↦ p (k - 2)) (fun k ↦ m (k - 2)) y)
      =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun y ↦ ‖(8⁻¹ : ℂ) • y‖ ^ N) :=
    ((hbig.comp_tendsto ht).const_smul_left (8 : ℂ)).congr_left fun y ↦ by
      simp [smul_smul]
  refine h1.trans (isBigO_of_le _ fun y ↦ ?_)
  have hy_norm : ‖(8⁻¹ : ℂ) • y‖ = 8⁻¹ * ‖y‖ := by simp [norm_smul]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) N),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) N), hy_norm, mul_pow]
  have h8 : (8⁻¹ : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simpa using mul_le_mul_of_nonneg_right h8 (pow_nonneg (norm_nonneg y) N)

end Observation3AndScaling

end Papers.arxiv_2503_20034

end
