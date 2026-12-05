module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_19933.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Deterministic Convergence Analysis of the Inexact LMO Method

Convergence guarantees, optimal step-size tuning, adaptive step-size schedules, and iteration
complexity bounds for the deterministic inexact Linear Minimization Oracle (LMO) method on general
real inner product spaces equipped with a dual-norm pair under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.19933».deterministic_sum_grad_norm_le`,
  `Papers.«arxiv-2510.19933».deterministic_min_grad_norm_le`,
  `Papers.«arxiv-2510.19933».exists_deterministic_grad_norm_le`: telescoped weighted gradient-norm
  bound and general deterministic convergence bound under positive step sizes and LMO errors `< 1`.
* `Papers.«arxiv-2510.19933».deterministic_avg_grad_norm_const_le`,
  `Papers.«arxiv-2510.19933».optimalDeterministicStep`,
  `Papers.«arxiv-2510.19933».optimalDeterministicStep_minimizes_bound`,
  `Papers.«arxiv-2510.19933».optimalDeterministicStep_attains_bound`,
  `Papers.«arxiv-2510.19933».deterministic_avg_grad_norm_optimal_le`,
  `Papers.«arxiv-2510.19933».deterministic_avg_grad_norm_exact_le`,
  `Papers.«arxiv-2510.19933».deterministic_const_iteration_complexity`: constant-parameter bound,
  optimal constant step size, `O(1 / √K)` rate, exact `δ = 0` recovery, and `O(1 / ε²)` complexity.
* `Papers.«arxiv-2510.19933».adaptiveDeterministicStep`,
  `Papers.«arxiv-2510.19933».adaptiveDeterministicStep_minimizes_quadratic`,
  `Papers.«arxiv-2510.19933».adaptiveDeterministicStep_descent_le`,
  `Papers.«arxiv-2510.19933».deterministic_adaptive_sum_grad_norm_sq_le`,
  `Papers.«arxiv-2510.19933».deterministic_adaptive_min_grad_norm_sq_le`,
  `Papers.«arxiv-2510.19933».deterministic_adaptive_min_grad_norm_bounded_le`,
  `Papers.«arxiv-2510.19933».deterministic_adaptive_iteration_complexity`: descent-maximizing
  adaptive step size, squared-norm bound, uniformly bounded error rate, and adaptive complexity.
* `Papers.«arxiv-2510.19933».exists_deterministic_quadratic_witness`: concrete non-vacuity check on
  `EuclideanSpace ℝ (Fin 2)` with `δ = 1 / 2 ∈ (0, 1)` and strictly infeasible LMO directions.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* `\eqref{eq:deterministic_method}` and Theorem `\ref{thm:general_deterministic}` (lines 183–201,
  442–512): `deterministic_sum_grad_norm_le`, `deterministic_min_grad_norm_le`,
  `exists_deterministic_grad_norm_le`.
* Corollary `\ref{cor:constant_deterministic}` (lines 205–211, 514–531):
  `deterministic_avg_grad_norm_const_le`.
* Corollary `\ref{cor:optimal_deterministic}` and exact recovery (lines 221–233, 533–558):
  `optimalDeterministicStep`, `optimalDeterministicStep_minimizes_bound`,
  `optimalDeterministicStep_attains_bound`, `deterministic_avg_grad_norm_optimal_le`,
  `deterministic_avg_grad_norm_exact_le`.
* Corollary 4, constant-step iteration complexity (Appendix B.1, lines 560–568):
  `deterministic_const_iteration_complexity`, `exists_deterministic_const_iteration_complexity`.
* Theorem 3 (`\ref{thm:optimal_rate_time_varying}`, Appendix B.2, lines 575–613):
  `adaptiveDeterministicStep`, `adaptiveDeterministicStep_minimizes_quadratic`,
  `adaptiveDeterministicStep_descent_le`, `deterministic_adaptive_sum_grad_norm_sq_le`,
  `deterministic_adaptive_min_grad_norm_sq_le`.
* Corollary 5 (`\ref{cor:rate_conditions}`) and Corollary 6, adaptive-step iteration complexity
  (Appendix B.2, lines 617–645): `deterministic_adaptive_min_grad_norm_bounded_le`,
  `deterministic_adaptive_iteration_complexity`,
  `exists_deterministic_adaptive_iteration_complexity`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Finset Set
open scoped BigOperators InnerProductSpace

/-! ### Internal algebraic, telescoping, and degenerate-regime helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_range_sub_succ (φ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (φ k - φ (k + 1)) = φ 0 - φ K := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma inf'_le_div_of_sum_mul_le {K : ℕ} (hK : 1 ≤ K) (a w : ℕ → ℝ) {B : ℝ}
    (hw : ∀ k < K, 0 < w k) (hB : ∑ k ∈ Finset.range K, w k * a k ≤ B) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) a ≤
      B / ∑ k ∈ Finset.range K, w k := by
  let hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  rw [le_div_iff₀ (Finset.sum_pos (fun k hk ↦ hw k (Finset.mem_range.1 hk)) hne),
    mul_comm, Finset.sum_mul]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hB
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le a hk) (hw k (Finset.mem_range.1 hk)).le

private lemma grad_eq_zero_of_forall_le {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hmin : ∀ z : E, f x₀ ≤ f z) : g x₀ = 0 := by
  let a : ℝ := ‖g x₀‖ ^ 2
  let b : ℝ := (L / 2) * p (g x₀) ^ 2
  have hb : 0 ≤ b := by have := hf.nonneg; positivity
  have hstep : ∀ t : ℝ, 0 < t → a ≤ b * t := fun t ht ↦ by
    have hdesc := hf.descent_le hd x₀ (x₀ - t • g x₀)
    have hlow := hmin (x₀ - t • g x₀)
    rw [show (x₀ - t • g x₀) - x₀ = (-t) • g x₀ by module, inner_smul_right,
      real_inner_self_eq_norm_sq, hd.smul_left, abs_neg, abs_of_pos ht] at hdesc
    have hineq : 0 ≤ -t * a + b * t ^ 2 := by dsimp [a, b]; linarith
    nlinarith
  have ha0 : a = 0 := by
    by_contra ha_ne
    have ha_pos : 0 < a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha_ne)
    have hden_pos : 0 < 2 * (b + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hstep (a / (2 * (b + 1))) (by positivity)) hden_pos.le
    rw [show b * (a / (2 * (b + 1))) * (2 * (b + 1)) = b * a by field_simp] at hmul
    nlinarith
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 ha0)

private lemma grad_eq_zero_of_lipschitz_zero {p q : E → ℝ} {fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q 0 f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (x : E) : g x = 0 := by
  have hg0 : g 0 = 0 := by
    by_contra hg_ne
    have ha_pos : 0 < ‖g 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
    let t : ℝ := (f 0 - fStar + 1) / ‖g 0‖ ^ 2
    have hdesc := hf.descent_le hd 0 ((-t) • g 0)
    rw [sub_zero, inner_smul_right, real_inner_self_eq_norm_sq,
      show (-t) * ‖g 0‖ ^ 2 = -(f 0 - fStar + 1) by dsimp [t]; field_simp] at hdesc
    linarith [hf_low ((-t) • g 0)]
  have hlip : q (g x - g 0) ≤ 0 := by simpa using (isGradientLipschitz_iff.1 hf).2.2 x 0
  have hq0 : q (g x - g 0) = 0 := le_antisymm hlip (hd.nonneg_right _)
  rw [sub_eq_zero.1 ((isDualNormPair_eq_zero_iff_right hd).1 hq0), hg0]

private lemma rate_le_eps_of_complexity {δ Δ₀ L ε : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hΔ : 0 ≤ Δ₀) (hL : 0 ≤ L) (hε : 0 < ε)
    (hcomp : (2 * L * Δ₀ / ε ^ 2) * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ≤ (K : ℝ)) :
    ((1 + δ) / (1 - δ)) * Real.sqrt (2 * L * Δ₀ / (K : ℝ)) ≤ ε := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1m : 0 < 1 - δ := sub_pos.2 hδ1
  let r : ℝ := (1 + δ) / (1 - δ)
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) h1m.le
  have hr_sq : r ^ 2 = (1 + δ) ^ 2 / (1 - δ) ^ 2 := div_pow (1 + δ) (1 - δ) 2
  have hmul1 : 2 * L * Δ₀ * r ^ 2 ≤ (K : ℝ) * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcomp (sq_nonneg ε)
    rwa [show (2 * L * Δ₀ / ε ^ 2) * ((1 + δ) ^ 2 / (1 - δ) ^ 2) * ε ^ 2 =
      2 * L * Δ₀ * r ^ 2 by rw [← hr_sq]; field_simp] at h1
  have hsq : (r * Real.sqrt (2 * L * Δ₀ / (K : ℝ))) ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ hK_pos]; linarith
  calc r * Real.sqrt (2 * L * Δ₀ / (K : ℝ))
      = Real.sqrt ((r * Real.sqrt (2 * L * Δ₀ / (K : ℝ))) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hr_nn (Real.sqrt_nonneg _))).symm
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ε := Real.sqrt_sq hε.le

end Helpers

/-! ### General deterministic convergence bounds -/

section GeneralDeterministic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Telescoped weighted dual gradient norm bound over `K` deterministic inexact LMO steps:
`∑ k ∈ range K, γ k * q (g (x k)) * (1 - δ k) ≤ (f (x 0) - fStar)
+ (L / 2) * ∑ k ∈ range K, γ k ^ 2 * (1 + δ k) ^ 2`. -/
theorem deterministic_sum_grad_norm_le
    {p q : E → ℝ} {L fStar : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {γ δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hγ : ∀ k < K, 0 ≤ γ k)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + γ k • dHat k) :
    ∑ k ∈ Finset.range K, γ k * q (g (x k)) * (1 - δ k) ≤
      (f (x 0) - fStar) + (L / 2) * ∑ k ∈ Finset.range K, γ k ^ 2 * (1 + δ k) ^ 2 := by
  have hstep : ∀ k ∈ Finset.range K, γ k * q (g (x k)) * (1 - δ k) ≤
      (f (x k) - f (x (k + 1))) + (L / 2) * (γ k ^ 2 * (1 + δ k) ^ 2) := fun k hk ↦ by
    have hk' : k < K := Finset.mem_range.1 hk
    have hdesc := hf.inexactStep_descent hd (hlmo k hk') (hγ k hk')
    rw [← hx k hk'] at hdesc; linarith
  calc ∑ k ∈ Finset.range K, γ k * q (g (x k)) * (1 - δ k)
      ≤ ∑ k ∈ Finset.range K,
          ((f (x k) - f (x (k + 1))) + (L / 2) * (γ k ^ 2 * (1 + δ k) ^ 2)) :=
        Finset.sum_le_sum hstep
    _ = (f (x 0) - f (x K)) + (L / 2) * ∑ k ∈ Finset.range K, γ k ^ 2 * (1 + δ k) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, sum_range_sub_succ (fun k ↦ f (x k)) K]
    _ ≤ (f (x 0) - fStar) + (L / 2) * ∑ k ∈ Finset.range K, γ k ^ 2 * (1 + δ k) ^ 2 := by
        linarith [hf_low (x K)]

/-- **General deterministic convergence bound**: for positive step sizes `0 < γ k` and LMO error
levels `δ k < 1` across `1 ≤ K` iterations of `x (k + 1) = x k + γ k • dHat k`, the minimum dual
gradient norm satisfies `min_{0 ≤ k < K} q (g (x k)) ≤ ((f (x 0) - fStar)
+ (L / 2) * ∑ γ_k² (1 + δ_k)²) / (∑ γ_k (1 - δ_k))`. -/
theorem deterministic_min_grad_norm_le
    {p q : E → ℝ} {L fStar : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {γ δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hγ : ∀ k < K, 0 < γ k)
    (hδ : ∀ k < K, δ k < 1) (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + γ k • dHat k) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun k ↦ q (g (x k))) ≤
      ((f (x 0) - fStar) + (L / 2) * ∑ k ∈ Finset.range K, γ k ^ 2 * (1 + δ k) ^ 2) /
        (∑ k ∈ Finset.range K, γ k * (1 - δ k)) := by
  have hsum := deterministic_sum_grad_norm_le hd hf hf_low (fun k hk ↦ (hγ k hk).le) hlmo hx
  exact inf'_le_div_of_sum_mul_le hK (fun k ↦ q (g (x k))) (fun k ↦ γ k * (1 - δ k))
    (fun k hk ↦ mul_pos (hγ k hk) (sub_pos.2 (hδ k hk)))
    ((Finset.sum_congr rfl fun _ _ ↦ by ring).le.trans hsum)

/-- Existence of an iterate `k < K` achieving the general deterministic dual gradient norm bound. -/
theorem exists_deterministic_grad_norm_le
    {p q : E → ℝ} {L fStar : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {γ δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hγ : ∀ k < K, 0 < γ k)
    (hδ : ∀ k < K, δ k < 1) (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + γ k • dHat k) :
    ∃ k < K, q (g (x k)) ≤
      ((f (x 0) - fStar) + (L / 2) * ∑ i ∈ Finset.range K, γ i ^ 2 * (1 + δ i) ^ 2) /
        (∑ i ∈ Finset.range K, γ i * (1 - δ i)) := by
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.2 (by omega) : (Finset.range K).Nonempty) (fun i ↦ q (g (x i)))
  exact ⟨k, Finset.mem_range.1 hk_mem,
    hk_eq ▸ deterministic_min_grad_norm_le hd hf hf_low hK hγ hδ hlmo hx⟩

end GeneralDeterministic

/-! ### Constant step size, optimal parameter tuning, and iteration complexity -/

section ConstantDeterministic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Constant-parameter deterministic convergence bound**: for constant step size `0 < γ` and
constant LMO error `δ < 1` over `1 ≤ K` iterations, the average dual gradient norm satisfies
`(1 / K) * ∑ k ∈ range K, q (g (x k)) ≤ (f (x 0) - fStar) / (K * γ * (1 - δ))
+ L * γ * (1 + δ) ^ 2 / (2 * (1 - δ))`. -/
theorem deterministic_avg_grad_norm_const_le
    {p q : E → ℝ} {L fStar γ δ : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hγ : 0 < γ) (hδ : δ < 1)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) δ)
    (hx : ∀ k < K, x (k + 1) = x k + γ • dHat k) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, q (g (x k)) ≤
      (f (x 0) - fStar) / ((K : ℝ) * γ * (1 - δ)) + L * γ * (1 + δ) ^ 2 / (2 * (1 - δ)) := by
  have hsum := deterministic_sum_grad_norm_le hd hf hf_low
    (γ := fun _ ↦ γ) (δ := fun _ ↦ δ) (fun _ _ ↦ hγ.le) hlmo hx
  have hlhs : ∑ k ∈ Finset.range K, γ * q (g (x k)) * (1 - δ) =
      (γ * (1 - δ)) * ∑ k ∈ Finset.range K, q (g (x k)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1m : 0 < 1 - δ := sub_pos.2 hδ
  have hdiv := div_le_div_of_nonneg_right hsum (mul_pos (mul_pos hK_pos hγ) h1m).le
  rwa [show ((γ * (1 - δ)) * ∑ k ∈ Finset.range K, q (g (x k))) / ((K : ℝ) * γ * (1 - δ)) =
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, q (g (x k)) by field_simp,
    show ((f (x 0) - fStar) + (L / 2) * ((K : ℝ) * (γ ^ 2 * (1 + δ) ^ 2))) /
      ((K : ℝ) * γ * (1 - δ)) =
      (f (x 0) - fStar) / ((K : ℝ) * γ * (1 - δ)) + L * γ * (1 + δ) ^ 2 / (2 * (1 - δ)) by
        field_simp] at hdiv

/-- Optimal constant deterministic step size `γ* = (1 / (1 + δ)) * √(2 * Δ₀ / (K * L))` balancing
initialization gap `Δ₀` against smoothness penalty over `K` iterations. -/
def optimalDeterministicStep (δ Δ₀ L : ℝ) (K : ℕ) : ℝ :=
  (1 / (1 + δ)) * Real.sqrt (2 * Δ₀ / ((K : ℝ) * L))

/-- Defining formula of `optimalDeterministicStep` as a function. -/
theorem optimalDeterministicStep_def :
    optimalDeterministicStep = fun δ Δ₀ L (K : ℕ) ↦
      (1 / (1 + δ)) * Real.sqrt (2 * Δ₀ / ((K : ℝ) * L)) := by rfl

/-- Evaluation formula for `optimalDeterministicStep`. -/
@[simp, grind =]
theorem optimalDeterministicStep_apply (δ Δ₀ L : ℝ) (K : ℕ) :
    optimalDeterministicStep δ Δ₀ L K =
      (1 / (1 + δ)) * Real.sqrt (2 * Δ₀ / ((K : ℝ) * L)) := by rfl

/-- Exact-oracle (`δ = 0`) simplification of `optimalDeterministicStep`. -/
theorem optimalDeterministicStep_zero (Δ₀ L : ℝ) (K : ℕ) :
    optimalDeterministicStep 0 Δ₀ L K = Real.sqrt (2 * Δ₀ / ((K : ℝ) * L)) := by simp

/-- Positivity of `optimalDeterministicStep` when `0 ≤ δ`, `0 < Δ₀`, `0 < L`, and `1 ≤ K`. -/
theorem optimalDeterministicStep_pos {δ Δ₀ L : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hΔ : 0 < Δ₀) (hL : 0 < L) (hK : 1 ≤ K) :
    0 < optimalDeterministicStep δ Δ₀ L K := by
  rw [optimalDeterministicStep_apply]
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  exact mul_pos (one_div_pos.2 (by linarith)) (Real.sqrt_pos.2 (by positivity))

/-- **Minimization of the constant-step upper bound**: for `0 ≤ Δ₀`, `0 < L`, `1 ≤ K`,
`δ ∈ [0, 1)`, and every positive step size `0 < γ`, the constant-step convergence bound is bounded
below by `((1 + δ) / (1 - δ)) * √(2 * Δ₀ * L / K)`. -/
theorem optimalDeterministicStep_minimizes_bound {δ Δ₀ L γ : ℝ} {K : ℕ}
    (hΔ : 0 ≤ Δ₀) (hL : 0 < L) (hK : 1 ≤ K) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hγ : 0 < γ) :
    ((1 + δ) / (1 - δ)) * Real.sqrt (2 * Δ₀ * L / (K : ℝ)) ≤
      Δ₀ / ((K : ℝ) * γ * (1 - δ)) + L * γ * (1 + δ) ^ 2 / (2 * (1 - δ)) := by
  rcases hδ with ⟨hδ0, hδ1⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1m : 0 < 1 - δ := sub_pos.2 hδ1
  let u : ℝ := Δ₀ / ((K : ℝ) * γ * (1 - δ))
  let v : ℝ := L * γ * (1 + δ) ^ 2 / (2 * (1 - δ))
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := by positivity
  have hamgm : 2 * Real.sqrt (u * v) ≤ u + v := by
    have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn] at hsq
    rw [Real.sqrt_mul hu_nn]; linarith
  have huv : u * v = ((1 + δ) / (2 * (1 - δ))) ^ 2 * (2 * Δ₀ * L / (K : ℝ)) := by
    dsimp [u, v]; field_simp
  rwa [huv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    show 2 * (((1 + δ) / (2 * (1 - δ))) * Real.sqrt (2 * Δ₀ * L / (K : ℝ))) =
      ((1 + δ) / (1 - δ)) * Real.sqrt (2 * Δ₀ * L / (K : ℝ)) by field_simp] at hamgm

/-- **Attainment of the minimum constant-step bound**: for `0 < Δ₀`, `0 < L`, `1 ≤ K`, and
`δ ∈ [0, 1)`, evaluating the constant-step upper bound at `γ = optimalDeterministicStep δ Δ₀ L K`
achieves exact equality with `((1 + δ) / (1 - δ)) * √(2 * Δ₀ * L / K)`. -/
theorem optimalDeterministicStep_attains_bound {δ Δ₀ L : ℝ} {K : ℕ}
    (hΔ : 0 < Δ₀) (hL : 0 < L) (hK : 1 ≤ K) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    Δ₀ / ((K : ℝ) * optimalDeterministicStep δ Δ₀ L K * (1 - δ)) +
        L * optimalDeterministicStep δ Δ₀ L K * (1 + δ) ^ 2 / (2 * (1 - δ)) =
      ((1 + δ) / (1 - δ)) * Real.sqrt (2 * Δ₀ * L / (K : ℝ)) := by
  rcases hδ with ⟨hδ0, hδ1⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1m : 0 < 1 - δ := sub_pos.2 hδ1
  have h1p : 0 < 1 + δ := by linarith
  let s : ℝ := Real.sqrt (2 * Δ₀ / ((K : ℝ) * L))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hΔ_eq : Δ₀ = s ^ 2 * (K : ℝ) * L / 2 := by
    have h := congrArg (fun z ↦ z * ((K : ℝ) * L) / 2) (Real.sq_sqrt (by positivity) :
      s ^ 2 = 2 * Δ₀ / ((K : ℝ) * L))
    calc Δ₀ = (2 * Δ₀ / ((K : ℝ) * L)) * ((K : ℝ) * L) / 2 := by field_simp
      _ = s ^ 2 * ((K : ℝ) * L) / 2 := h.symm
      _ = s ^ 2 * (K : ℝ) * L / 2 := by ring
  have hrad_eq : Real.sqrt (2 * Δ₀ * L / (K : ℝ)) = L * s := by
    rw [show 2 * Δ₀ * L / (K : ℝ) = L ^ 2 * (2 * Δ₀ / ((K : ℝ) * L)) by field_simp,
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  rw [optimalDeterministicStep_apply]
  change Δ₀ / ((K : ℝ) * ((1 / (1 + δ)) * s) * (1 - δ)) +
      L * ((1 / (1 + δ)) * s) * (1 + δ) ^ 2 / (2 * (1 - δ)) =
    ((1 + δ) / (1 - δ)) * Real.sqrt (2 * Δ₀ * L / (K : ℝ))
  rw [hrad_eq, hΔ_eq]; field_simp; ring

/-- **Optimal constant-step deterministic convergence rate**: running `1 ≤ K` steps with
`optimalDeterministicStep δ (f (x 0) - fStar) L K` and LMO tolerance `δ < 1` yields
`(1 / K) * ∑ k ∈ range K, q (g (x k)) ≤ ((1 + δ) / (1 - δ)) * √(2 * (f (x 0) - fStar) * L / K)`. -/
theorem deterministic_avg_grad_norm_optimal_le
    {p q : E → ℝ} {L fStar δ : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hδ : δ < 1)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) δ)
    (hx : ∀ k < K,
      x (k + 1) = x k + optimalDeterministicStep δ (f (x 0) - fStar) L K • dHat k) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, q (g (x k)) ≤
      ((1 + δ) / (1 - δ)) * Real.sqrt (2 * (f (x 0) - fStar) * L / (K : ℝ)) := by
  have hδ0 : 0 ≤ δ := (hlmo 0 (by omega)).nonneg
  rcases eq_or_lt_of_le hf.nonneg with rfl | hL_pos
  · simp [grad_eq_zero_of_lipschitz_zero hd hf hf_low, hd.map_zero_right]
  · rcases eq_or_lt_of_le (sub_nonneg.2 (hf_low (x 0))) with hΔ0 | hΔ_pos
    · have hΔ_eq : f (x 0) - fStar = 0 := hΔ0.symm
      have hstep0 : optimalDeterministicStep δ (f (x 0) - fStar) L K = 0 := by simp [hΔ_eq]
      have hx_const : ∀ k ≤ K, x k = x 0 := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ j ih => rw [hx j (by omega), ih (by omega), hstep0, zero_smul, add_zero]
      have hg_x0 : g (x 0) = 0 := grad_eq_zero_of_forall_le hd hf fun z ↦ by
        linarith [sub_eq_zero.1 hΔ_eq, hf_low z]
      have hsum0 : ∑ k ∈ Finset.range K, q (g (x k)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [hx_const k (Finset.mem_range.1 hk).le, hg_x0, hd.map_zero_right]
      simp [hsum0, hΔ_eq]
    · have hγ_pos := optimalDeterministicStep_pos hδ0 hΔ_pos hL_pos hK
      exact (deterministic_avg_grad_norm_const_le hd hf hf_low hK hγ_pos hδ hlmo hx).trans_eq
        (optimalDeterministicStep_attains_bound hΔ_pos hL_pos hK ⟨hδ0, hδ⟩)

/-- **Exact-oracle (`δ = 0`) deterministic convergence rate**: when `d k` is an exact LMO solution
at each step and `x` uses step size `optimalDeterministicStep 0 (f (x 0) - fStar) L K`, the average
dual gradient norm is bounded by `√(2 * (f (x 0) - fStar) * L / K)`. -/
theorem deterministic_avg_grad_norm_exact_le
    {p q : E → ℝ} {L fStar : ℝ} {f : E → ℝ} {g : E → E} {x d : ℕ → E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hlmo : ∀ k < K, IsExactLMO p (g (x k)) (d k))
    (hx : ∀ k < K,
      x (k + 1) = x k + optimalDeterministicStep 0 (f (x 0) - fStar) L K • d k) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, q (g (x k)) ≤
      Real.sqrt (2 * (f (x 0) - fStar) * L / (K : ℝ)) := by
  simpa using deterministic_avg_grad_norm_optimal_le hd hf hf_low hK zero_lt_one
    (fun k hk ↦ (hlmo k hk).isInexactLMO_zero hd) hx

/-- **Iteration complexity with optimal constant step size**: if `0 < ε` and
`(2 * L * (f (x 0) - fStar) / ε ^ 2) * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ≤ K`, then the average dual
gradient norm after `K` optimal constant-step iterations is at most `ε`. -/
theorem deterministic_const_iteration_complexity
    {p q : E → ℝ} {L fStar δ ε : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hδ : δ < 1) (hε : 0 < ε)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) δ)
    (hx : ∀ k < K,
      x (k + 1) = x k + optimalDeterministicStep δ (f (x 0) - fStar) L K • dHat k)
    (hcomp : (2 * L * (f (x 0) - fStar) / ε ^ 2) * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ≤ (K : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, q (g (x k)) ≤ ε := by
  have hopt := deterministic_avg_grad_norm_optimal_le hd hf hf_low hK hδ hlmo hx
  rw [show 2 * (f (x 0) - fStar) * L = 2 * L * (f (x 0) - fStar) by ring] at hopt
  exact hopt.trans (rate_le_eps_of_complexity hK ((hlmo 0 (by omega)).nonneg) hδ
    (sub_nonneg.2 (hf_low (x 0))) hf.nonneg hε hcomp)

/-- Existence of an `ε`-stationary iterate `k < K` with `q (g (x k)) ≤ ε` under the optimal
constant-step iteration complexity bound. -/
theorem exists_deterministic_const_iteration_complexity
    {p q : E → ℝ} {L fStar δ ε : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hK : 1 ≤ K) (hδ : δ < 1) (hε : 0 < ε)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) δ)
    (hx : ∀ k < K,
      x (k + 1) = x k + optimalDeterministicStep δ (f (x 0) - fStar) L K • dHat k)
    (hcomp : (2 * L * (f (x 0) - fStar) / ε ^ 2) * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ≤ (K : ℝ)) :
    ∃ k < K, q (g (x k)) ≤ ε := by
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.2 (by omega) : (Finset.range K).Nonempty) (fun i ↦ q (g (x i)))
  refine ⟨k, Finset.mem_range.1 hk_mem, hk_eq ▸ ?_⟩
  have hmin := inf'_le_div_of_sum_mul_le (B := ∑ i ∈ Finset.range K, q (g (x i))) hK
    (fun i ↦ q (g (x i))) (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one) (by simp)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← one_div_mul_eq_div] at hmin
  exact hmin.trans (deterministic_const_iteration_complexity hd hf hf_low hK hδ hε hlmo hx hcomp)

end ConstantDeterministic

/-! ### Time-varying adaptive step-size schedule and iteration complexity -/

section AdaptiveDeterministic

/-- Time-varying adaptive step size `γ = q (g x) * (1 - δ) / (L * (1 + δ) ^ 2)` chosen to maximize
the guaranteed single-step smoothness descent under LMO inexactness `δ`. -/
def adaptiveDeterministicStep {E : Type*} (q : E → ℝ) (g : E → E) (L : ℝ) (x : E) (δ : ℝ) : ℝ :=
  q (g x) * (1 - δ) / (L * (1 + δ) ^ 2)

/-- Defining formula of `adaptiveDeterministicStep` as a function. -/
theorem adaptiveDeterministicStep_def {E : Type*} (q : E → ℝ) (g : E → E) (L : ℝ) :
    adaptiveDeterministicStep q g L = fun x δ ↦ q (g x) * (1 - δ) / (L * (1 + δ) ^ 2) := by rfl

/-- Evaluation formula for `adaptiveDeterministicStep`. -/
@[simp, grind =]
theorem adaptiveDeterministicStep_apply {E : Type*} (q : E → ℝ) (g : E → E) (L : ℝ) (x : E)
    (δ : ℝ) :
    adaptiveDeterministicStep q g L x δ = q (g x) * (1 - δ) / (L * (1 + δ) ^ 2) := by rfl

/-- Nonnegativity of `adaptiveDeterministicStep` when `0 ≤ q (g x)`, `0 ≤ L`, and `δ ≤ 1`. -/
theorem adaptiveDeterministicStep_nonneg {E : Type*} {q : E → ℝ} {g : E → E} {L : ℝ} {x : E}
    {δ : ℝ} (hq : 0 ≤ q (g x)) (hL : 0 ≤ L) (hδ : δ ≤ 1) :
    0 ≤ adaptiveDeterministicStep q g L x δ := by
  rw [adaptiveDeterministicStep_apply]; have := sub_nonneg.2 hδ; positivity

/-- The adaptive step size `adaptiveDeterministicStep q g L x δ` minimizes the per-step quadratic
model `-γ * q (g x) * (1 - δ) + (L / 2) * γ ^ 2 * (1 + δ) ^ 2` over all `γ : ℝ` when `0 < L` and
`0 ≤ δ`. -/
theorem adaptiveDeterministicStep_minimizes_quadratic {E : Type*} {q : E → ℝ} {g : E → E} {L : ℝ}
    {x : E} {δ γ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) :
    -q (g x) ^ 2 * (1 - δ) ^ 2 / (2 * L * (1 + δ) ^ 2) ≤
      -γ * q (g x) * (1 - δ) + (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
  have h1p : 0 < 1 + δ := by linarith
  have hdiff : (-γ * q (g x) * (1 - δ) + (L / 2) * γ ^ 2 * (1 + δ) ^ 2) -
      (-q (g x) ^ 2 * (1 - δ) ^ 2 / (2 * L * (1 + δ) ^ 2)) =
      (L * (1 + δ) ^ 2 / 2) * (γ - adaptiveDeterministicStep q g L x δ) ^ 2 := by
    rw [adaptiveDeterministicStep_apply]; field_simp; ring
  have hnn : 0 ≤ (L * (1 + δ) ^ 2 / 2) * (γ - adaptiveDeterministicStep q g L x δ) ^ 2 := by
    positivity
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step descent bound under `adaptiveDeterministicStep`:
`f (x + adaptiveDeterministicStep q g L x δ • dHat) ≤ f x
- q (g x) ^ 2 * (1 - δ) ^ 2 / (2 * L * (1 + δ) ^ 2)`. -/
theorem adaptiveDeterministicStep_descent_le
    {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E} {x dHat : E} {δ : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hL : 0 < L) (hδ : δ ≤ 1) (hlmo : IsInexactLMO p (g x) dHat δ) :
    f (x + adaptiveDeterministicStep q g L x δ • dHat) ≤
      f x - q (g x) ^ 2 * (1 - δ) ^ 2 / (2 * L * (1 + δ) ^ 2) := by
  have hdesc := hf.inexactStep_descent hd hlmo
    (adaptiveDeterministicStep_nonneg (hd.nonneg_right (g x)) hL.le hδ)
  have h1p : 0 < 1 + δ := by linarith [hlmo.nonneg]
  have hquad : -adaptiveDeterministicStep q g L x δ * q (g x) * (1 - δ) +
      (L / 2) * adaptiveDeterministicStep q g L x δ ^ 2 * (1 + δ) ^ 2 =
      -(q (g x) ^ 2 * (1 - δ) ^ 2 / (2 * L * (1 + δ) ^ 2)) := by
    rw [adaptiveDeterministicStep_apply]; field_simp; ring
  linarith

/-- Summed weighted squared dual gradient norm bound under `adaptiveDeterministicStep`:
`∑ k ∈ range K, ((1 - δ k) ^ 2 / (1 + δ k) ^ 2) * q (g (x k)) ^ 2 ≤ 2 * L * (f (x 0) - fStar)`. -/
theorem deterministic_adaptive_sum_grad_norm_sq_le
    {p q : E → ℝ} {L fStar : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hL : 0 < L) (hδ : ∀ k < K, δ k ≤ 1)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + adaptiveDeterministicStep q g L (x k) (δ k) • dHat k) :
    ∑ k ∈ Finset.range K, ((1 - δ k) ^ 2 / (1 + δ k) ^ 2) * q (g (x k)) ^ 2 ≤
      2 * L * (f (x 0) - fStar) := by
  have hstep : ∀ k ∈ Finset.range K, ((1 - δ k) ^ 2 / (1 + δ k) ^ 2) * q (g (x k)) ^ 2 ≤
      2 * L * (f (x k) - f (x (k + 1))) := fun k hk ↦ by
    have hk' : k < K := Finset.mem_range.1 hk
    have hdesc := adaptiveDeterministicStep_descent_le hd hf hL (hδ k hk') (hlmo k hk')
    rw [← hx k hk'] at hdesc
    have h1p : 0 < 1 + δ k := by linarith [(hlmo k hk').nonneg]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : q (g (x k)) ^ 2 * (1 - δ k) ^ 2 / (2 * L * (1 + δ k) ^ 2) ≤
        f (x k) - f (x (k + 1))) (by positivity : (0 : ℝ) ≤ 2 * L)
    rwa [show 2 * L * (q (g (x k)) ^ 2 * (1 - δ k) ^ 2 / (2 * L * (1 + δ k) ^ 2)) =
      ((1 - δ k) ^ 2 / (1 + δ k) ^ 2) * q (g (x k)) ^ 2 by field_simp] at hmul
  calc ∑ k ∈ Finset.range K, ((1 - δ k) ^ 2 / (1 + δ k) ^ 2) * q (g (x k)) ^ 2
      ≤ ∑ k ∈ Finset.range K, 2 * L * (f (x k) - f (x (k + 1))) := Finset.sum_le_sum hstep
    _ = 2 * L * (f (x 0) - f (x K)) := by
        rw [← Finset.mul_sum, sum_range_sub_succ (fun k ↦ f (x k)) K]
    _ ≤ 2 * L * (f (x 0) - fStar) :=
        mul_le_mul_of_nonneg_left (by linarith [hf_low (x K)]) (by positivity)

/-- **Time-varying adaptive step-size convergence bound**: for `0 < L`, `1 ≤ K`, and LMO error
levels `δ k < 1`, running `x (k + 1) = x k + adaptiveDeterministicStep q g L (x k) (δ k) • dHat k`
yields `min_{0 ≤ j < K} q (g (x j)) ^ 2 ≤ 2 * L * (f (x 0) - fStar)
/ ∑ k ∈ range K, (1 - δ k) ^ 2 / (1 + δ k) ^ 2`. -/
theorem deterministic_adaptive_min_grad_norm_sq_le
    {p q : E → ℝ} {L fStar : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hL : 0 < L) (hK : 1 ≤ K) (hδ : ∀ k < K, δ k < 1)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + adaptiveDeterministicStep q g L (x k) (δ k) • dHat k) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun j ↦ q (g (x j)) ^ 2) ≤
      2 * L * (f (x 0) - fStar) / (∑ k ∈ Finset.range K, (1 - δ k) ^ 2 / (1 + δ k) ^ 2) := by
  refine inf'_le_div_of_sum_mul_le hK (fun j ↦ q (g (x j)) ^ 2)
    (fun k ↦ (1 - δ k) ^ 2 / (1 + δ k) ^ 2) (fun k hk ↦ ?_)
    (deterministic_adaptive_sum_grad_norm_sq_le hd hf hf_low hL
      (fun k hk ↦ (hδ k hk).le) hlmo hx)
  have h1m : 0 < 1 - δ k := sub_pos.2 (hδ k hk)
  have h1p : 0 < 1 + δ k := by linarith [(hlmo k hk).nonneg]
  positivity

/-- **Adaptive step-size convergence rate under uniformly bounded LMO error**: if `δMax ∈ [0, 1)`
and `δ k ≤ δMax` for all `k < K`, then the minimum dual gradient norm under
`adaptiveDeterministicStep` satisfies
`min_{0 ≤ j < K} q (g (x j)) ≤ ((1 + δMax) / (1 - δMax)) * √(2 * L * (f (x 0) - fStar) / K)`. -/
theorem deterministic_adaptive_min_grad_norm_bounded_le
    {p q : E → ℝ} {L fStar δMax : ℝ} {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hL : 0 < L) (hK : 1 ≤ K) (hδMax : δMax ∈ Set.Ico (0 : ℝ) 1)
    (hδ : ∀ k < K, δ k ≤ δMax) (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + adaptiveDeterministicStep q g L (x k) (δ k) • dHat k) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun j ↦ q (g (x j))) ≤
      ((1 + δMax) / (1 - δMax)) * Real.sqrt (2 * L * (f (x 0) - fStar) / (K : ℝ)) := by
  rcases hδMax with ⟨hδMax0, hδMax1⟩
  let hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  have hsq := deterministic_adaptive_min_grad_norm_sq_le hd hf hf_low hL hK
    (fun k hk ↦ (hδ k hk).trans_lt hδMax1) hlmo hx
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1m : 0 < 1 - δMax := sub_pos.2 hδMax1
  have h1p : 0 < 1 + δMax := by linarith
  have hw_lower : ∀ k ∈ Finset.range K,
      (1 - δMax) ^ 2 / (1 + δMax) ^ 2 ≤ (1 - δ k) ^ 2 / (1 + δ k) ^ 2 := fun k hk ↦ by
    have hk' : k < K := Finset.mem_range.1 hk
    have hδk0 : 0 ≤ δ k := (hlmo k hk').nonneg
    have hδk_le : δ k ≤ δMax := hδ k hk'
    rw [div_le_div_iff₀ (sq_pos_of_pos h1p) (sq_pos_of_pos (by linarith))]
    exact mul_le_mul (sq_le_sq' (by linarith) (by linarith))
      (sq_le_sq' (by linarith) (by linarith)) (sq_nonneg _) (sq_nonneg _)
  have hsum_lower : (K : ℝ) * ((1 - δMax) ^ 2 / (1 + δMax) ^ 2) ≤
      ∑ k ∈ Finset.range K, (1 - δ k) ^ 2 / (1 + δ k) ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hw_lower
  have hΔ_nn : 0 ≤ f (x 0) - fStar := sub_nonneg.2 (hf_low (x 0))
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ q (g (x j)) ^ 2)
  have hsq_j₀ : q (g (x j₀)) ^ 2 ≤
      ((1 + δMax) / (1 - δMax)) ^ 2 * (2 * L * (f (x 0) - fStar) / (K : ℝ)) := by
    calc q (g (x j₀)) ^ 2 = (Finset.range K).inf' hne (fun j ↦ q (g (x j)) ^ 2) := hj₀_eq.symm
      _ ≤ 2 * L * (f (x 0) - fStar) /
            (∑ k ∈ Finset.range K, (1 - δ k) ^ 2 / (1 + δ k) ^ 2) := hsq
      _ ≤ 2 * L * (f (x 0) - fStar) / ((K : ℝ) * ((1 - δMax) ^ 2 / (1 + δMax) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_lower
      _ = ((1 + δMax) / (1 - δMax)) ^ 2 * (2 * L * (f (x 0) - fStar) / (K : ℝ)) := by field_simp
  calc ((Finset.range K).inf' hne fun j ↦ q (g (x j)))
      ≤ q (g (x j₀)) := Finset.inf'_le (fun j ↦ q (g (x j))) hj₀_mem
    _ = Real.sqrt (q (g (x j₀)) ^ 2) := (Real.sqrt_sq (hd.nonneg_right _)).symm
    _ ≤ Real.sqrt (((1 + δMax) / (1 - δMax)) ^ 2 * (2 * L * (f (x 0) - fStar) / (K : ℝ))) :=
        Real.sqrt_le_sqrt hsq_j₀
    _ = ((1 + δMax) / (1 - δMax)) * Real.sqrt (2 * L * (f (x 0) - fStar) / (K : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Iteration complexity with adaptive step size**: under uniformly bounded LMO error
`δ k ≤ δMax < 1`, if `0 < ε` and
`(2 * L * (f (x 0) - fStar) / ε ^ 2) * ((1 + δMax) ^ 2 / (1 - δMax) ^ 2) ≤ K`, then the minimum
dual gradient norm over `0 ≤ j < K` is at most `ε`. -/
theorem deterministic_adaptive_iteration_complexity
    {p q : E → ℝ} {L fStar δMax ε : ℝ} {f : E → ℝ} {g : E → E}
    {x dHat : ℕ → E} {δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hL : 0 < L) (hK : 1 ≤ K)
    (hδMax : δMax ∈ Set.Ico (0 : ℝ) 1) (hε : 0 < ε) (hδ : ∀ k < K, δ k ≤ δMax)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + adaptiveDeterministicStep q g L (x k) (δ k) • dHat k)
    (hcomp : (2 * L * (f (x 0) - fStar) / ε ^ 2) *
      ((1 + δMax) ^ 2 / (1 - δMax) ^ 2) ≤ (K : ℝ)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun j ↦ q (g (x j))) ≤ ε :=
  (deterministic_adaptive_min_grad_norm_bounded_le hd hf hf_low hL hK hδMax hδ hlmo hx).trans
    (rate_le_eps_of_complexity hK hδMax.1 hδMax.2 (sub_nonneg.2 (hf_low (x 0))) hL.le hε hcomp)

/-- Existence of an `ε`-stationary iterate `j < K` with `q (g (x j)) ≤ ε` under the adaptive
step-size iteration complexity bound. -/
theorem exists_deterministic_adaptive_iteration_complexity
    {p q : E → ℝ} {L fStar δMax ε : ℝ} {f : E → ℝ} {g : E → E}
    {x dHat : ℕ → E} {δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hf_low : ∀ z : E, fStar ≤ f z) (hL : 0 < L) (hK : 1 ≤ K)
    (hδMax : δMax ∈ Set.Ico (0 : ℝ) 1) (hε : 0 < ε) (hδ : ∀ k < K, δ k ≤ δMax)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δ k))
    (hx : ∀ k < K, x (k + 1) = x k + adaptiveDeterministicStep q g L (x k) (δ k) • dHat k)
    (hcomp : (2 * L * (f (x 0) - fStar) / ε ^ 2) *
      ((1 + δMax) ^ 2 / (1 - δMax) ^ 2) ≤ (K : ℝ)) :
    ∃ j < K, q (g (x j)) ≤ ε := by
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.2 (by omega) : (Finset.range K).Nonempty) (fun i ↦ q (g (x i)))
  exact ⟨j, Finset.mem_range.1 hj_mem,
    hj_eq ▸ deterministic_adaptive_iteration_complexity hd hf hf_low hL hK hδMax hε hδ hlmo hx
      hcomp⟩

end AdaptiveDeterministic

/-! ### Intended-domain non-vacuity check on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

private def euclidExactDir (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then 0 else -(‖v‖⁻¹ • v)

private lemma norm_euclidExactDir {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖euclidExactDir v‖ = 1 := by
  simp only [euclidExactDir, hv, ↓reduceIte, norm_neg]
  exact norm_smul_inv_norm hv

private lemma isExactLMO_euclidExactDir (v : EuclideanSpace ℝ (Fin 2)) :
    IsExactLMO norm v (euclidExactDir v) := by
  rw [isExactLMO_iff_inner_eq TauCeti.isDualNormPair_norm]
  by_cases hv : v = 0
  · simp [euclidExactDir, hv]
  · refine ⟨(norm_euclidExactDir hv).le, ?_⟩
    have hnorm : 0 < ‖v‖ := norm_pos_iff.2 hv
    simp only [euclidExactDir, hv, ↓reduceIte, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp

private def euclidInexactDir (δ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then δ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) else (1 + δ) • euclidExactDir v

private lemma isInexactLMO_euclidInexactDir {δ : ℝ} (hδ : 0 ≤ δ) (v : EuclideanSpace ℝ (Fin 2)) :
    IsInexactLMO norm v (euclidInexactDir δ v) δ := by
  refine isInexactLMO_iff.2 ⟨hδ, euclidExactDir v, isExactLMO_euclidExactDir v, ?_⟩
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  by_cases hv : v = 0
  · simp [euclidInexactDir, euclidExactDir, hv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hδ, he0_norm]
  · have hdiff : euclidInexactDir δ v - euclidExactDir v = δ • euclidExactDir v := by
      simp only [euclidInexactDir, hv, ↓reduceIte]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, norm_euclidExactDir hv, mul_one]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the nontrivial smooth quadratic objective
`f z = (1 / 2) * ‖z‖ ^ 2` starting at `x₀ = 3 • e₀ + 4 • e₁` (`f x₀ > 0`) with strictly positive,
sub-unit LMO error `δ = 1 / 2 ∈ (0, 1)` and strictly infeasible initial LMO output
`‖dHatOpt 0‖ = 3 / 2 > 1` jointly satisfies all hypotheses and conclusions of the general, optimal
constant-step, and adaptive deterministic convergence results. -/
theorem exists_deterministic_quadratic_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L fStar δ : ℝ) (K : ℕ) (hK : 1 ≤ K)
      (xOpt dHatOpt xAdap dHatAdap : ℕ → EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsDualNormPair (norm : EuclideanSpace ℝ (Fin 2) → ℝ) norm ∧
      IsGradientLipschitz norm norm L f g ∧ (∀ z, fStar ≤ f z) ∧
      0 < L ∧ 0 < f (xOpt 0) - fStar ∧ xAdap 0 = xOpt 0 ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < ‖dHatOpt 0‖ ∧
      0 < optimalDeterministicStep δ (f (xOpt 0) - fStar) L K ∧
      (∀ k < K, IsInexactLMO norm (g (xOpt k)) (dHatOpt k) δ) ∧
      (∀ k < K, xOpt (k + 1) =
        xOpt k + optimalDeterministicStep δ (f (xOpt 0) - fStar) L K • dHatOpt k) ∧
      (∀ k < K, IsInexactLMO norm (g (xAdap k)) (dHatAdap k) δ) ∧
      (∀ k < K, xAdap (k + 1) =
        xAdap k + adaptiveDeterministicStep norm g L (xAdap k) δ • dHatAdap k) ∧
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (xOpt k)‖ ≤
        ((1 + δ) / (1 - δ)) * Real.sqrt (2 * (f (xOpt 0) - fStar) * L / (K : ℝ)) ∧
      ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun j ↦ ‖g (xAdap j)‖) ≤
        ((1 + δ) / (1 - δ)) * Real.sqrt (2 * L * (f (xAdap 0) - fStar) / (K : ℝ)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let L : ℝ := 1
  let fStar : ℝ := 0
  let δ : ℝ := 1 / 2
  let K : ℕ := 4
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • EuclideanSpace.single 0 1 + (4 : ℝ) • EuclideanSpace.single 1 1
  let γOpt : ℝ := optimalDeterministicStep δ (f x₀ - fStar) L K
  let xOpt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.recOn k x₀ fun _ xk ↦ xk + γOpt • euclidInexactDir δ (g xk)
  let dHatOpt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ euclidInexactDir δ (g (xOpt k))
  let xAdap : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.recOn k x₀ fun _ xk ↦
      xk + adaptiveDeterministicStep norm g L xk δ • euclidInexactDir δ (g xk)
  let dHatAdap : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ euclidInexactDir δ (g (xAdap k))
  have hd : TauCeti.IsDualNormPair (norm : EuclideanSpace ℝ (Fin 2) → ℝ) norm :=
    TauCeti.isDualNormPair_norm
  have hf : IsGradientLipschitz norm norm L f g := by
    refine isGradientLipschitz_iff.2 ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ by simp [g, L]⟩
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp [g, two_smul]; ring
  have hf_low : ∀ z : EuclideanSpace ℝ (Fin 2), fStar ≤ f z := fun z ↦ by
    change (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2; positivity
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hcoord : x₀ 0 = 0 := by simp [h0]
    have hx₀_0 : x₀ 0 = 3 := by simp [x₀]
    linarith
  have hΔ_pos : 0 < f x₀ - fStar := by
    have hsq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀_ne)
    change 0 < (1 / 2 : ℝ) * ‖x₀‖ ^ 2 - 0; linarith
  have hL_pos : 0 < L := zero_lt_one
  have hK : 1 ≤ K := by decide
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := by
    change (1 / 2 : ℝ) ∈ Set.Ioo 0 1; constructor <;> norm_num
  have hdHat0_gt : 1 < ‖dHatOpt 0‖ := by
    have hd0 : dHatOpt 0 = (3 / 2 : ℝ) • euclidExactDir x₀ := by
      change euclidInexactDir (1 / 2) x₀ = (3 / 2 : ℝ) • euclidExactDir x₀
      simp only [euclidInexactDir, hx₀_ne, ↓reduceIte]; norm_num
    rw [hd0, norm_smul, Real.norm_eq_abs, norm_euclidExactDir hx₀_ne]; norm_num
  have hlmoOpt : ∀ k < K, IsInexactLMO norm (g (xOpt k)) (dHatOpt k) δ :=
    fun k _ ↦ isInexactLMO_euclidInexactDir hδ_mem.1.le (g (xOpt k))
  have hxOpt_step : ∀ k < K, xOpt (k + 1) = xOpt k + γOpt • dHatOpt k := fun _ _ ↦ rfl
  have hlmoAdap : ∀ k < K, IsInexactLMO norm (g (xAdap k)) (dHatAdap k) δ :=
    fun k _ ↦ isInexactLMO_euclidInexactDir hδ_mem.1.le (g (xAdap k))
  have hxAdap_step : ∀ k < K,
      xAdap (k + 1) = xAdap k + adaptiveDeterministicStep norm g L (xAdap k) δ • dHatAdap k :=
    fun _ _ ↦ rfl
  exact ⟨f, g, L, fStar, δ, K, hK, xOpt, dHatOpt, xAdap, dHatAdap,
    hd, hf, hf_low, hL_pos, hΔ_pos, rfl, hδ_mem, hdHat0_gt,
    optimalDeterministicStep_pos hδ_mem.1.le hΔ_pos hL_pos hK,
    hlmoOpt, hxOpt_step, hlmoAdap, hxAdap_step,
    deterministic_avg_grad_norm_optimal_le hd hf hf_low hK hδ_mem.2 hlmoOpt hxOpt_step,
    deterministic_adaptive_min_grad_norm_bounded_le hd hf hf_low hL_pos hK
      ⟨hδ_mem.1.le, hδ_mem.2⟩ (fun _ _ ↦ le_rfl) hlmoAdap hxAdap_step⟩

end NonVacuity

end Papers.arxiv_2510_19933
