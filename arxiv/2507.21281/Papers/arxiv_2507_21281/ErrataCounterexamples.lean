module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardy Pinto, Tiago Roux Oliveira, Liu Hsu,
   "Sliding Mode Control for Uncertain Systems with Time-Varying Delays via Predictor Feedback
   and Super-Twisting Observer", arXiv:2507.21281, https://arxiv.org/abs/2507.21281. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21281.StabilityAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples for Source Discrepancies

Compiling Lean counterexamples on canonical carriers satisfying every standing and local
assumption of Pinto, Oliveira, and Hsu (`arXiv:2507.21281v1`):

1. **Predictor error bound Eq. (9) (`erratum1_predErrorX2_counterexample`)**:
   In `main.tex` (lines 262–264), Eq. (9) bounds
   `‖x̃₂(t)‖ ≤ τ(t) δ̄ ‖exp(τ(t) A₂₂) D₂‖ sup_{θ ∈ [t - τ(t), t]} ‖x(θ)‖` using only the
   endpoint norm at `s = τ(t)` rather than `sup_{s ∈ [0, τ(t)]} ‖exp(s A₂₂) D₂‖`. On the
   controllable plant `A₁₁ = [0]`, `A₁₂ = [0]`, `A₂₁ = [1]`, `A₂₂ = [-10]`, `B₁ = [1]`,
   `D₁ = [0]`, `D₂ = [10]` with `u ≡ 0`, `d ≡ 0`, constant delay `τ(t) ≡ 1` (`r̄ = 1/10`),
   matched uncertainty `δ(x, θ) = x₂` (`δ̄ = 1`), and stationary plant-ODE trajectory
   `x(θ) ≡ (0, 1)`, all standing assumptions `(A.1)`–`(A.6)` and the full plant ODE hold, yet
   `‖x̃₂(1)‖ = 1 - e⁻¹⁰ > 10 e⁻¹⁰`.
2. **Sliding-mode switching gain Theorem 1 Eq. (35)**:
   In Theorem 1 (`\label{teo:mododeslizante}`, line 489) and its
   proof (Eqs. (37), (42), (43), lines 503, 523, 530), the factor `‖S₂‖` is omitted when
   bounding `⟪s, S₂ ζ₂⟫ ≤ ‖s‖ ‖S₂‖ ‖ζ₂‖`:
   - `erratum2_sliding_deriv_counterexample`: on `A₁₁ = [0]`, `A₁₂ = [0]`, `A₂₁ = [1]`,
     `A₂₂ = [0]`, `B₁ = [1]`, `D₁ = [0]`, `D₂ = [1]`, `S₂ = [5]` (`Ā₂₂ = [-5]`, `P₂ = [1/10]`),
     `τ(t) ≡ 0` (`r̄ = 1/2`), `δ(x, t) = x₂` (`δ̄ = 1`), `φ = 2`, `η = 1`, `x(t) ≡ (0, 1)`,
     `x̂₂(t) ≡ 1`, and `s = x₁(0) + S₂ x̂₂(0) = [5]`, both the interval Razumikhin condition and
     Eq. (35) (`ρ = 4`) hold, yet `V̇(s) = +5 > 0` instead of `V̇(s) ≤ -η ‖s‖ = -5`.
   - `erratum2_theorem1_trajectory_counterexample`: on the same plant with `S₂ = [10]`
     (`Ā₂₂ = [-10]`, `P₂ = [1/20]`), `τ(t) ≡ 0` (`r̄ = 1/10`), `δ(x, t) = x₂` (`δ̄ = 1`),
     `φ = 11/10`, `η = 1`, `d ≡ 0`, `ξ̂ ≡ 0`, the smooth closed-loop trajectory
     `x₁(t) = -(1/2) e^{t/2}`, `x₂(t) = e^{t/2}`, `x̂₁(t) = x₁(t)`, `v(t) = vecSign (s t)`, and
     `ρ(t) = (21/4) e^{t/2}` satisfies every hypothesis of `sliding_mode_finite_time_reaching`
     on `[0, ∞)` with the paper's Eq. (35) bound, yet `s(t) = (19/2) e^{t/2}` never vanishes
     and diverges unboundedly as `t → ∞`.
3. **Corollary 1 uncertainty bound Eq. (46) (`erratum3_corollary1_counterexample`)**:
   In Corollary 1 (`\label{crl:Corolario}`, line 562) and its
   proof (line 597), `x₁ = -S₂ x̂₂` is treated as implying `‖x‖ ≤ √(1 + ‖S₂‖²) ‖x̂₂‖`, omitting
   the predictor residual `x̃₂ = x₂ - x̂₂`. On the controllable plant `A₁₁ = [0]`, `A₁₂ = [0]`,
   `A₂₁ = [1]`, `A₂₂ = [0]`, `B₁ = [1]`, `D₁ = [0]`, `D₂ = [1]`, `S₂ = [1]`, `P₂ = [1/2]`
   (`Ā₂₂ = [-1]`) with constant delay `τ(t) ≡ 4 ln 2` (`r̄ = 1/100`), `φ = 101/100`, `M = 1`,
   and matched uncertainty `δ(x, t) = (3/5) x₂` (`δ̄ = 3/5`), the paper's Eq. (46) bound
   `3/5 < 10000 / (10201 √2)` holds, yet the exact sliding-manifold solution
   `x₂(t) = e^{t/2}`, `x̂₂(t) = (1/10) e^{t/2}`, `x₁(t) = -(1/10) e^{t/2}` satisfies the plant
   ODE, predictor identity, Lyapunov equation, and interval Razumikhin condition while diverging
   unboundedly (`‖x₂(t)‖ = e^{t/2} → ∞`).
-/

@[expose] public section

open MeasureTheory WithLp
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2507_21281

/-! ### Helper Lemmas for `1 × 1` Matrix Exponentials, Derivatives, and Controllability -/

private lemma mulVecE_fin1_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    (mulVecE M v).ofLp 0 = M 0 0 * v.ofLp 0 := by
  simp [mulVecE_def, Matrix.mulVec, dotProduct]

private lemma mul_fin1_apply (M N : Matrix (Fin 1) (Fin 1) ℝ) :
    (M * N) 0 0 = M 0 0 * N 0 0 := by
  simp [Matrix.mul_apply]

private lemma exp_smul_one_fin1 (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Real.exp c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let g : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ↦ Real.exp (-t * c) • NormedSpace.exp (t • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * c)) (-c * Real.exp (-t * c)) t := by
      have hl : HasDerivAt (fun r : ℝ ↦ -r * c) (-c) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const c)
      refine hl.exp.congr_deriv ?_
      ring
    have h2 : HasDerivAt
        (fun r : ℝ ↦ NormedSpace.exp (r • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))))
        (NormedSpace.exp (t • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) *
          (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) t :=
      hasDerivAt_exp_smul_const (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t
    refine (h1.smul h2).congr_deriv ?_
    simp [smul_smul, Algebra.mul_smul_comm]
    module
  have hg_const : g 1 = g 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t _ ↦ hg_deriv t) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : Real.exp (-c) • NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
    simpa [g, hg0] using hg_const
  calc
    NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      = Real.exp c • (Real.exp (-c) • NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
          rw [smul_smul, ← Real.exp_add]
          simp
    _ = Real.exp c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [hg1]

private lemma posDef_scalar_fin1 (c : ℝ) (hc : 0 < c) :
    Matrix.PosDef (fun _ _ : Fin 1 ↦ c) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · intro v hv
    have hv₀ : v 0 ≠ 0 := by
      intro h0; apply hv; refine Finsupp.ext fun i ↦ ?_; fin_cases i; exact h0
    have hsum : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * c * vj) = c * v 0 ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp; ring
    rw [hsum]; positivity

private lemma hasDerivAt_toLp_fin1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f r))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ f')) t := by
  let eL : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have hpi : HasFDerivAt (fun r : ℝ ↦ fun _ : Fin 1 ↦ f r) _ t :=
    hasFDerivAt_pi.mpr fun _ ↦ hf.hasFDerivAt
  refine (eL.hasFDerivAt.comp_hasDerivAt t hpi.hasDerivAt).congr_deriv ?_
  ext i
  simp [eL]

private lemma isControllable_lowerCoupled_fin1 (a₂₂ : ℝ) :
    Matrix.IsControllable
      (fullA (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (a₂₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fullB (n₂ := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  intro x₀ x_f
  let u₀ : ℝ := x_f (Sum.inr 0) - a₂₂ * (x₀ (Sum.inl 0) + a₂₂ * x₀ (Sum.inr 0))
  let u₁ : ℝ := x_f (Sum.inl 0)
  refine ⟨2, fun k _ ↦ if k = 0 then u₀ else u₁, ?_⟩
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ,
    Matrix.controlTrajectory_zero]
  ext k
  rcases k with i | j
  · fin_cases i
    simp [fullA_def, fullB_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, u₀, u₁]
  · fin_cases j
    simp [fullA_def, fullB_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, u₀]

private lemma hasFullColumnRank_fullB_one_fin1 :
    HasFullColumnRank (fullB (n₂ := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [hasFullColumnRank_fullB_iff]
  intro u v huv
  ext i
  fin_cases i
  have h0 := congr_fun huv 0
  simpa [Matrix.mulVec, dotProduct] using h0

private lemma isAdmissibleDelay_const {c rBar : ℝ} (hc : 0 ≤ c) (hr0 : 0 < rBar)
    (hr1 : rBar < 1) : IsAdmissibleDelay (fun _ : ℝ ↦ c) rBar := by
  refine ⟨hr0, hr1, fun _ ↦ hc, differentiable_const _, fun t ↦ ?_⟩
  simp [hr0.le]

private lemma isMatchedParamUncertainty_snd {c : ℝ} (hc : 0 < c) :
    IsMatchedParamUncertainty
      (fun (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (_ : ℝ) ↦
        WithLp.toLp 2 (fun _ : Fin 1 ↦ c * x (Sum.inr 0))) c := by
  refine ⟨hc, fun y _ ↦ ?_⟩
  have hnorm_δ : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c * y (Sum.inr 0))‖ = c * |y (Sum.inr 0)| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hc]
  have hcomp : |y (Sum.inr 0)| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (Sum.inr 0)
  rw [hnorm_δ]
  exact mul_le_mul_of_nonneg_left hcomp hc.le

private lemma lyapunovEq_aBar22_fin1 {S₂ P₂ : Matrix (Fin 1) (Fin 1) ℝ}
    (hsp : 2 * P₂ 0 0 * S₂ 0 0 = 1) :
    P₂ * aBar22 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 S₂ +
      (aBar22 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 S₂)ᵀ * P₂ = -1 := by
  ext i j
  fin_cases i
  fin_cases j
  change (P₂ * aBar22 0 1 S₂) 0 0 + ((aBar22 0 1 S₂)ᵀ * P₂) 0 0 = -1
  rw [mul_fin1_apply, mul_fin1_apply, aBar22_def]
  simp only [Matrix.transpose_apply, Matrix.sub_apply, mul_fin1_apply, Matrix.zero_apply,
    Matrix.one_apply_eq]
  linarith

private lemma exists_gt_exp_half {c : ℝ} (hc : 1 ≤ c) (K : ℝ) :
    ∃ t ≥ (0 : ℝ), K < c * Real.exp (t / 2) := by
  let t : ℝ := max 0 (2 * (max K 0 + 1))
  refine ⟨t, le_max_left _ _, ?_⟩
  have harg : max K 0 + 1 ≤ t / 2 := by
    have : 2 * (max K 0 + 1) ≤ t := le_max_right _ _
    linarith
  have hexp_ge : max K 0 + 1 + 1 ≤ Real.exp (t / 2) := by
    calc
      max K 0 + 1 + 1 ≤ t / 2 + 1 := by linarith
      _ ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hmul : 1 * (max K 0 + 2) ≤ c * Real.exp (t / 2) :=
    mul_le_mul hc (by linarith) (by positivity) (by positivity)
  linarith [le_max_left K 0]

/-! ### Erratum 1: Endpoint Norm in Predictor Error Bound Eq. (9) (lines 262–264) -/

section Erratum1

/-- Counterexample disproving the un-supremized endpoint bound of Eq. (9) (lines 262–264) on a
controllable two-state plant (`A₁₁ = [0]`, `A₁₂ = [0]`, `A₂₁ = [1]`, `A₂₂ = [-10]`, `B₁ = [1]`,
`D₁ = [0]`, `D₂ = [10]`, `u ≡ 0`, `d ≡ 0`, `τ(t) ≡ 1`, `δ(x, θ) = x₂`, `x(θ) ≡ (0, 1)`):
all standing assumptions `(A.1)`–`(A.6)` and the full plant ODE hold, yet
`τ(1) * 1 * ‖exp(τ(1) • A₂₂) * D₂‖ * 1 = 10 e⁻¹⁰ < 1 - e⁻¹⁰ = ‖x̃₂(1)‖`. -/
theorem erratum1_predErrorX2_counterexample :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ B₁ D₁ D₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (τ : ℝ → ℝ) (rBar : ℝ)
      (δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (deltaBar : ℝ)
      (u d x₁ : ℝ → EuclideanSpace ℝ (Fin 1)) (x₂ : ℝ → EuclideanSpace ℝ (Fin 1))
      (t X : ℝ),
      IsBoundedFault d 0 ∧
      IsAdmissibleDelay τ rBar ∧
      Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := Fin 1) B₁) ∧
      HasFullColumnRank (fullB (n₂ := Fin 1) B₁) ∧
      IsMatchedParamUncertainty δ deltaBar ∧
      (∀ θ : ℝ,
        HasDerivAt x₁
          (mulVecE A₁₁ (x₁ θ) + mulVecE A₁₂ (x₂ θ) + mulVecE B₁ (u θ + d θ) +
            mulVecE D₁ (δ (packState (x₁ θ) (x₂ θ)) θ)) θ) ∧
      (∀ θ : ℝ,
        HasDerivAt x₂
          (mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ) +
            mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ)) θ) ∧
      (∀ θ ∈ Set.Icc (t - τ t) t, ‖packState (x₁ θ) (x₂ θ)‖ ≤ X) ∧
      τ t * deltaBar * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * X <
        ‖∫ θ in (t - τ t)..t,
          mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ)‖ := by
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A₁₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := (-10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let D₂ : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let τ : ℝ → ℝ := fun _ ↦ 1
  let rBar : ℝ := 1 / 10
  let δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ WithLp.toLp 2 (fun _ ↦ x (Sum.inr 0))
  let deltaBar : ℝ := 1
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨A₁₁, A₁₂, A₂₁, A₂₂, B₁, D₁, D₂, τ, rBar, δ, deltaBar, u, d, x₁, x₂, 1, 1,
    ?_, ?_, isControllable_lowerCoupled_fin1 (-10), hasFullColumnRank_fullB_one_fin1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    simp [d]
  · refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, differentiable_const _, fun s ↦ ?_⟩
    simp [τ, rBar]
  · refine ⟨by norm_num, fun x _ ↦ ?_⟩
    have hnorm_δ : ‖δ x 0‖ = |x (Sum.inr 0)| := by
      simp [δ, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hcomp : |x (Sum.inr 0)| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (Sum.inr 0)
    change ‖δ x 0‖ ≤ 1 * ‖x‖
    linarith
  · intro θ
    have hrhs : mulVecE A₁₁ (x₁ θ) + mulVecE A₁₂ (x₂ θ) + mulVecE B₁ (u θ + d θ) +
        mulVecE D₁ (δ (packState (x₁ θ) (x₂ θ)) θ) = 0 := by
      simp [A₁₁, A₁₂, D₁, u, d]
    rw [hrhs]
    exact hasDerivAt_const θ (0 : EuclideanSpace ℝ (Fin 1))
  · intro θ
    have hrhs : mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ) +
        mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ) = 0 := by
      ext i
      fin_cases i
      simp [A₂₁, A₂₂, D₂, x₁, x₂, δ, packState_def, mulVecE_def, Matrix.mulVec, dotProduct]
    rw [hrhs]
    exact hasDerivAt_const θ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  · intro θ _
    have hnorm_x : ‖packState (x₁ θ) (x₂ θ)‖ = 1 := by
      have hsq : ‖packState (x₁ θ) (x₂ θ)‖ ^ 2 = 1 := by
        simp [packState_def, x₁, x₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      nlinarith [norm_nonneg (packState (x₁ θ) (x₂ θ))]
    exact hnorm_x.le
  · have hexp_rhs : ‖NormedSpace.exp (τ 1 • A₂₂) * D₂‖ = 10 * Real.exp (-10) := by
      have hsmul : τ 1 • A₂₂ = (-10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp [τ, A₂₂]
      rw [hsmul, exp_smul_one_fin1]
      have hmat : (Real.exp (-10) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * D₂ =
          (10 * Real.exp (-10)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [D₂, Matrix.mul_apply]
        ring
      rw [hmat, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_one, mul_one]
    have h_integrand : ∀ θ : ℝ,
        mulVecE (NormedSpace.exp ((1 - θ) • A₂₂) * D₂)
          (δ (packState (x₁ θ) (x₂ θ)) θ) =
        (10 * Real.exp (-10 * (1 - θ))) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
      intro θ
      have hsmul : (1 - θ) • A₂₂ = (-10 * (1 - θ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp only [A₂₂, smul_smul]
        ring_nf
      rw [hsmul, exp_smul_one_fin1]
      ext i
      fin_cases i
      simp [mulVecE_def, D₂, δ, packState_def, x₂, Matrix.mulVec, dotProduct]
    have h_int_real :
        (∫ θ in (0 : ℝ)..1, 10 * Real.exp (-10 * (1 - θ))) = 1 - Real.exp (-10) := by
      let F : ℝ → ℝ := fun θ ↦ Real.exp (-10 * (1 - θ))
      have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (10 * Real.exp (-10 * (1 - θ))) θ := by
        intro θ _
        have hlin : HasDerivAt (fun r : ℝ ↦ -10 * (1 - r)) 10 θ := by
          have hsub : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) - r) (0 - 1) θ :=
            (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)
          refine (hsub.const_mul (-10 : ℝ)).congr_deriv ?_
          ring
        refine hlin.exp.congr_deriv ?_
        ring
      have hint : IntervalIntegrable (fun θ ↦ 10 * Real.exp (-10 * (1 - θ))) volume 0 1 := by
        exact (continuous_const.mul (Real.continuous_exp.comp (by continuity))).intervalIntegrable
          0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      dsimp only [F]
      norm_num
    have h_int_vec :
        (∫ θ in (1 - τ 1)..1,
          mulVecE (NormedSpace.exp ((1 - θ) • A₂₂) * D₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ)) =
        (1 - Real.exp (-10)) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
      have hsub : (1 : ℝ) - τ 1 = 0 := by simp [τ]
      rw [hsub]
      simp_rw [h_integrand]
      rw [intervalIntegral.integral_smul_const, h_int_real]
    have hnorm_unit : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    have hexp_lt : 10 * Real.exp (-10) < 1 - Real.exp (-10) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
      have hexp10 : Real.exp 1 ^ 10 = Real.exp 10 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hprod : Real.exp (-10) * Real.exp 10 = 1 := by
        rw [← Real.exp_add]
        norm_num
      have h1024 : (1024 : ℝ) ≤ Real.exp 10 := by linarith
      have hpos : 0 < Real.exp (-10) := Real.exp_pos (-10)
      nlinarith
    rw [h_int_vec, norm_smul, hnorm_unit, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.exp_pos (-10)]), hexp_rhs]
    dsimp only [τ, deltaBar]
    linarith

end Erratum1

/-! ### Erratum 2: Missing `‖S₂‖` Factor in Theorem 1 Eq. (35) -/

section Erratum2

/-- Counterexample disproving Theorem 1 Eq. (35) (`\label{eqn:expressao_rho}`, line 489) and its
proof bound Eq. (42) (line 523) when `‖S₂‖ > 1`: on the controllable plant `A₁₁ = [0]`,
`A₁₂ = [0]`, `A₂₁ = [1]`, `A₂₂ = [0]`, `B₁ = [1]`, `D₁ = [0]`, `D₂ = [1]` with `S₂ = [5]`
(`‖S₂‖ = 5`, Hurwitz `Ā₂₂ = [-5]`, `P₂ = [1/10]`), `τ(t) ≡ 0` (`r̄ = 1/2`), `δ(x, t) = x₂`
(`δ̄ = 1`), `φ = 2`, `η = 1`, `x(t) ≡ (0, 1)`, `x̂₂(t) ≡ 1`, and consistent sliding variable
`s = slidingVar S₂ (x₁ 0) (x̂₂ 0) = [5]`, the paper's threshold gives `ρ = 4`, for which the
sliding Lyapunov derivative along Eq. (34) is `V̇(s) = +5 > 0` rather than
`V̇(s) ≤ -η ‖s‖ = -5`. -/
theorem erratum2_sliding_deriv_counterexample :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ B₁ _D₁ D₂ S₂ P₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (τ : ℝ → ℝ) (rBar : ℝ)
      (δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (deltaBar ρ φ η : ℝ) (s : EuclideanSpace ℝ (Fin 1))
      (x₁ : ℝ → EuclideanSpace ℝ (Fin 1)) (x₂ xHat₂ : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      IsAdmissibleDelay τ rBar ∧
      Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := Fin 1) B₁) ∧
      HasFullColumnRank (fullB (n₂ := Fin 1) B₁) ∧
      IsMatchedParamUncertainty δ deltaBar ∧
      P₂.PosDef ∧
      P₂ * aBar22 A₂₂ A₂₁ S₂ + (aBar22 A₂₂ A₂₁ S₂)ᵀ * P₂ = -1 ∧
      s = slidingVar S₂ (x₁ t) (xHat₂ t) ∧
      1 < φ ∧ 0 < η ∧
      ‖packState (x₁ (t - τ t)) (x₂ (t - τ t))‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖ ∧
      (∀ θ ∈ Set.Icc (t - τ t) t,
        ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) ∧
      φ * deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ *
        ‖packState (x₁ t) (x₂ t)‖ + η ≤ ρ ∧
      0 < ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) -
        ρ • vecSign s⟫ := by
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 5
  let P₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (1 / 10 : ℝ)
  let τ : ℝ → ℝ := fun _ ↦ 0
  let rBar : ℝ := 1 / 2
  let δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ WithLp.toLp 2 (fun _ ↦ x (Sum.inr 0))
  let deltaBar : ℝ := 1
  let ρ : ℝ := 4
  let φ : ℝ := 2
  let η : ℝ := 1
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let xHat₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let s : EuclideanSpace ℝ (Fin 1) := slidingVar S₂ (x₁ 0) (xHat₂ 0)
  have hx_norm : ∀ r : ℝ, ‖packState (x₁ r) (x₂ r)‖ = 1 := by
    intro r
    have hsq : ‖packState (x₁ r) (x₂ r)‖ ^ 2 = 1 := by
      simp [x₁, x₂, packState_def, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    nlinarith [norm_nonneg (packState (x₁ r) (x₂ r))]
  refine ⟨0, 0, 1, 0, 1, 0, 1, S₂, P₂, τ, rBar, δ, deltaBar, ρ, φ, η, s,
    x₁, x₂, xHat₂, 0,
    isAdmissibleDelay_const le_rfl (by norm_num) (by norm_num),
    by simpa using isControllable_lowerCoupled_fin1 0,
    hasFullColumnRank_fullB_one_fin1,
    by simpa only [one_mul] using isMatchedParamUncertainty_snd (c := 1) one_pos,
    posDef_scalar_fin1 (1 / 10) (by norm_num),
    lyapunovEq_aBar22_fin1 (by simp only [P₂, S₂]; norm_num),
    rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hx_norm 0]
    dsimp only [φ]
    norm_num
  · intro θ _
    rw [hx_norm 0]
    dsimp only [φ]
    norm_num
  · have hker :
        ‖NormedSpace.exp (τ 0 • (0 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      simp [τ]
    rw [hx_norm 0, hker]
    dsimp only [φ, deltaBar, rBar, η, ρ]
    norm_num
  · have hs0 : s.ofLp 0 = 5 := by
      change (x₁ 0 + mulVecE S₂ (xHat₂ 0)).ofLp 0 = 5
      rw [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply]
      simp [x₁, xHat₂, S₂]
    have hzeta :
        zetaTwo (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) τ δ
          (fun r ↦ packState (x₁ r) (x₂ r)) 0 = WithLp.toLp 2 (fun _ ↦ 1) := by
      ext i
      fin_cases i
      have hderiv_τ : deriv τ 0 = 0 := by simp [τ]
      simp [zetaTwo_def, τ, hderiv_τ, δ, x₁, x₂, packState_def, mulVecE_def]
    have hS₂_zeta :
        mulVecE S₂ (zetaTwo (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) τ δ
          (fun r ↦ packState (x₁ r) (x₂ r)) 0) = WithLp.toLp 2 (fun _ ↦ 5) := by
      rw [hzeta]
      ext i
      fin_cases i
      change (mulVecE S₂ (WithLp.toLp 2 (fun _ ↦ 1))).ofLp 0 = 5
      rw [mulVecE_fin1_apply]
      simp [S₂]
    have hsign : vecSign s = WithLp.toLp 2 (fun _ ↦ 1) := by
      ext i
      fin_cases i
      dsimp
      exact ODE.scalarSgn_of_pos (by linarith)
    rw [hS₂_zeta, hsign]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hs0, ρ]
    norm_num

/-- Full closed-loop trajectory counterexample to Theorem 1 (`\label{teo:mododeslizante}`, Eq. (35)
omitting `‖S₂‖`): on the controllable plant `A₁₁ = [0]`, `A₁₂ = [0]`, `A₂₁ = [1]`, `A₂₂ = [0]`,
`B₁ = [1]`, `D₁ = [0]`, `D₂ = [1]`, `S₂ = [10]` (`Ā₂₂ = [-10]`, `P₂ = [1/20]`), `τ(t) ≡ 0`
(`r̄ = 1/10`), `δ(x, t) = x₂` (`δ̄ = 1`), `φ = 11/10`, `η = 1`, `d ≡ 0`, `ξ̂ ≡ 0`, the smooth
closed-loop trajectory `x₁(t) = -(1/2) e^{t/2}`, `x₂(t) = e^{t/2}`, `x̂₁(t) = x₁(t)`,
`v(t) = vecSign (s t)`, `ρ(t) = (21/4) e^{t/2}` satisfies every hypothesis of
`sliding_mode_finite_time_reaching` on `[0, ∞)` together with the paper's Eq. (35) inequality
(without `‖S₂‖`), yet `s(t) = (19/2) e^{t/2}` never vanishes and diverges unboundedly. -/
theorem erratum2_theorem1_trajectory_counterexample :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ B₁ D₁ D₂ S₂ P₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (k₁ k₂ : ℝ) (τ : ℝ → ℝ) (rBar : ℝ)
      (d : ℝ → EuclideanSpace ℝ (Fin 1))
      (δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (x₁ xHat₁ xiHat v : ℝ → EuclideanSpace ℝ (Fin 1))
      (x₂ : ℝ → EuclideanSpace ℝ (Fin 1))
      (ρ : ℝ → ℝ)
      (deltaBar φ η : ℝ),
      IsUnit B₁ ∧
      IsBoundedFault d 0 ∧
      IsAdmissibleDelay τ rBar ∧
      Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := Fin 1) B₁) ∧
      HasFullColumnRank (fullB (n₂ := Fin 1) B₁) ∧
      IsMatchedParamUncertainty δ deltaBar ∧
      P₂.PosDef ∧
      P₂ * aBar22 A₂₂ A₂₁ S₂ + (aBar22 A₂₂ A₂₁ S₂)ᵀ * P₂ = -1 ∧
      1 < φ ∧ 0 < η ∧
      Continuous x₁ ∧
      (∀ a b, (0 : ℝ) ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn x₁ a b) ∧
      (∀ t ≥ (0 : ℝ),
        v t ∈ ODE.euclideanSetValuedSgn
          (slidingVar S₂ (x₁ t) (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t))) ∧
      (∀ t : ℝ,
        HasDerivAt x₁
          (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) +
            mulVecE B₁ (smcControlLaw A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (ρ t) (xiHat t) (x₁ t)
              (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) + d t) +
            mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        HasDerivAt x₁
          (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) +
            mulVecE B₁ (disturbanceRejectionControl B₁ (xiHat t) +
              nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (x₁ t)
                (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) -
              ρ t • mulVecE (slidingMatrix S₂ * fullB (n₂ := Fin 1) B₁)⁻¹ (v t) + d t) +
            mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t) ∧
      (∀ t : ℝ,
        HasDerivAt x₂
          (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (x₂ t) +
            mulVecE D₂ (δ (packState (x₁ t) (x₂ t)) t)) t) ∧
      (∀ t ≥ (0 : ℝ),
        HasDerivAt x₂
          (mulVecE A₂₁ (x₁ (t - τ t)) + mulVecE A₂₂ (x₂ (t - τ t)) +
            mulVecE D₂ (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)))
          (t - τ t)) ∧
      (∀ t ≥ (0 : ℝ), x₁ t - xHat₁ t = 0) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        mulVecE A₁₁ (x₁ t - xHat₁ t) +
          mulVecE A₁₂ (predErrorX2 x₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r))) t) +
          mulVecE B₁ (d t) + mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t) -
          staCorrection k₁ k₂ (x₁ t - xHat₁ t) (xiHat t) = 0) ∧
      (∀ t ≥ (0 : ℝ),
        ‖packState (x₁ (t - τ t)) (x₂ (t - τ t))‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) ∧
      (∀ t ≥ (0 : ℝ), ∀ θ ∈ Set.Icc (t - τ t) t,
        ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) ∧
      (∀ t ≥ (0 : ℝ),
        φ * deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ *
          ‖packState (x₁ t) (x₂ t)‖ + η ≤ ρ t) ∧
      (∀ t ≥ (0 : ℝ),
        slidingVar S₂ (x₁ t) (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) ≠ 0) ∧
      (∀ K : ℝ, ∃ t ≥ (0 : ℝ),
        K < ‖slidingVar S₂ (x₁ t) (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t)‖) := by
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 10
  let P₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (1 / 20 : ℝ)
  let τ : ℝ → ℝ := fun _ ↦ 0
  let rBar : ℝ := 1 / 10
  let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ WithLp.toLp 2 (fun _ ↦ x (Sum.inr 0))
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ ↦ -(1 / 2 : ℝ) * Real.exp (t / 2))
  let xHat₁ : ℝ → EuclideanSpace ℝ (Fin 1) := x₁
  let xiHat : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (t / 2))
  let ρ : ℝ → ℝ := fun t ↦ (21 / 4 : ℝ) * Real.exp (t / 2)
  let deltaBar : ℝ := 1
  let φ : ℝ := 11 / 10
  let η : ℝ := 1
  let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ vecSign (slidingVar S₂ (x₁ t) (predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t))
  have hxHat₂_eq : ∀ t : ℝ, predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t = x₂ t := by
    intro t
    rw [predictorX2_def]
    have hsub : t - τ t = t := by simp [τ]
    rw [hsub, intervalIntegral.integral_same, add_zero]
    simp only [τ, zero_smul, NormedSpace.exp_zero, one_mulVecE]
  have hs_eq : ∀ t : ℝ,
      slidingVar S₂ (x₁ t) (predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (19 / 2 : ℝ) * Real.exp (t / 2)) := by
    intro t
    rw [hxHat₂_eq t, slidingVar_def]
    ext i
    fin_cases i
    change (x₁ t + mulVecE S₂ (x₂ t)).ofLp 0 =
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (19 / 2 : ℝ) * Real.exp (t / 2))).ofLp 0
    rw [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply]
    simp only [x₁, x₂, S₂]
    ring
  have hv_eq : ∀ t : ℝ, v t = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    intro t
    dsimp only [v]
    rw [hs_eq t]
    ext i
    fin_cases i
    dsimp
    exact ODE.scalarSgn_of_pos (by positivity)
  have hnom_eq : ∀ t : ℝ,
      nominalControl 0 0 1 0 1 S₂ (x₁ t) (x₂ t) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 5 * Real.exp (t / 2)) := by
    intro t
    rw [nominalControl_def, slidingMatrix_mul_fullB, inv_one, Matrix.one_mul, ← mulVecE_mulVecE]
    have hA : mulVecE (fullA (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0) (packState (x₁ t) (x₂ t)) =
        packState (0 : EuclideanSpace ℝ (Fin 1)) (x₁ t) := by
      rw [← packState_fstState_sndState
            (mulVecE (fullA (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0) (packState (x₁ t) (x₂ t))),
        fstState_mulVecE_fullA, sndState_mulVecE_fullA]
      simp
    rw [hA, mulVecE_slidingMatrix_packState, slidingVar_zero_left]
    ext i
    fin_cases i
    change (-mulVecE S₂ (x₁ t)).ofLp 0 =
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ 5 * Real.exp (t / 2))).ofLp 0
    rw [WithLp.ofLp_neg, Pi.neg_apply, mulVecE_fin1_apply]
    simp only [S₂, x₁]
    ring
  have hsmc_eq : ∀ t : ℝ,
      smcControlLaw 0 0 1 0 1 S₂ (ρ t) (xiHat t) (x₁ t)
          (predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 4 : ℝ) * Real.exp (t / 2)) := by
    intro t
    rw [smcControlLaw_def, hxHat₂_eq t, hnom_eq t, disturbanceRejectionControl_def,
      switchingControl_def, slidingMatrix_mul_fullB]
    have hsign_t : vecSign (slidingVar S₂ (x₁ t) (x₂ t)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      simpa only [v, hxHat₂_eq t] using hv_eq t
    rw [inv_one, one_mulVecE, hsign_t]
    simp only [xiHat, mulVecE_zero, neg_zero, zero_add]
    ext i
    fin_cases i
    dsimp
    simp only [ρ]
    ring
  have hx₁_raw : ∀ t : ℝ,
      HasDerivAt x₁ (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 4 : ℝ) * Real.exp (t / 2))) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hsc : HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (r / 2))
        (-(1 / 4 : ℝ) * Real.exp (t / 2)) t := by
      refine (hlin.exp.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      ring
    exact hasDerivAt_toLp_fin1 hsc
  have hx₁_deriv_all : ∀ t : ℝ,
      HasDerivAt x₁
        (mulVecE 0 (x₁ t) + mulVecE 0 (x₂ t) +
          mulVecE 1 (smcControlLaw 0 0 1 0 1 S₂ (ρ t) (xiHat t) (x₁ t)
            (predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t) + d t) +
          mulVecE 0 (δ (packState (x₁ t) (x₂ t)) t)) t := by
    intro t
    refine (hx₁_raw t).congr_deriv ?_
    rw [hsmc_eq t]
    simp only [d, zero_mulVecE, one_mulVecE, zero_add, add_zero]
  have hx₂_deriv_all : ∀ t : ℝ,
      HasDerivAt x₂
        (mulVecE 1 (x₁ t) + mulVecE 0 (x₂ t) +
          mulVecE 1 (δ (packState (x₁ t) (x₂ t)) t)) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hsc : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2))
        ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
      refine hlin.exp.congr_deriv ?_
      ring
    refine (hasDerivAt_toLp_fin1 hsc).congr_deriv ?_
    ext i
    fin_cases i
    change (1 / 2 : ℝ) * Real.exp (t / 2) =
      (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ) (x₁ t) + mulVecE 0 (x₂ t) +
        mulVecE 1 (δ (packState (x₁ t) (x₂ t)) t)).ofLp 0
    simp only [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply]
    simp only [x₁, x₂, δ, packState_def, Matrix.one_apply_eq, Matrix.zero_apply,
      Sum.elim_inr, zero_mul, one_mul]
    ring
  refine ⟨0, 0, 1, 0, 1, 0, 1, S₂, P₂, 5, 2, τ, rBar, d, δ, x₁, xHat₁, xiHat, v,
    x₂, ρ, deltaBar, φ, η,
    isUnit_one, fun _ ↦ by simp [d],
    isAdmissibleDelay_const le_rfl (by norm_num) (by norm_num),
    by simpa using isControllable_lowerCoupled_fin1 0,
    hasFullColumnRank_fullB_one_fin1,
    by simpa only [one_mul] using isMatchedParamUncertainty_snd (c := 1) one_pos,
    posDef_scalar_fin1 (1 / 20) (by norm_num),
    lyapunovEq_aBar22_fin1 (by simp only [P₂, S₂]; norm_num),
    by norm_num, by norm_num, ?_, ?_, ?_, hx₁_deriv_all, ?_, hx₂_deriv_all, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_iff_continuousAt.mpr fun t ↦ (hx₁_raw t).continuousAt
  · intro a b _ _
    let x₁' : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ -(1 / 4 : ℝ) * Real.exp (t / 2))
    have hx₁'_cont : Continuous x₁' :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦
          continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2)))
    refine ⟨x₁', hx₁'_cont.intervalIntegrable a b, fun t _ ↦ ?_⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
      (fun r _ ↦ hx₁_raw r) (hx₁'_cont.intervalIntegrable a t)
    rw [hint]
    abel
  · intro t _
    exact vecSign_mem_euclideanSetValuedSgn _
  · refine Filter.Eventually.of_forall fun t ↦ (hx₁_deriv_all t).congr_deriv ?_
    have hctrl :
        smcControlLaw 0 0 1 0 1 S₂ (ρ t) (xiHat t) (x₁ t)
          (predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t) + d t =
        disturbanceRejectionControl 1 (xiHat t) +
          nominalControl 0 0 1 0 1 S₂ (x₁ t)
            (predictorX2 1 0 τ x₁ (fun r ↦ x₂ (r - τ r)) t) -
          ρ t • mulVecE (slidingMatrix S₂ * fullB (n₂ := Fin 1) 1)⁻¹ (v t) + d t := by
      rw [smcControlLaw_def, switchingControl_def, neg_smul]
      dsimp only [v]
      abel
    rw [hctrl]
  · intro t _
    simpa only [τ, sub_zero] using hx₂_deriv_all t
  · intro t _
    exact sub_self (x₁ t)
  · exact Filter.Eventually.of_forall fun t ↦ by
      simp only [xHat₁, sub_self, d, xiHat, mulVecE_zero, zero_mulVecE,
        staCorrection_zero, add_zero, sub_self]
  · intro t _
    rw [show t - τ t = t by simp [τ]]
    exact le_mul_of_one_le_left (norm_nonneg _) (by dsimp only [φ]; norm_num)
  · intro t _ θ hθ
    have hθ_eq : θ = t := by
      simp only [τ, sub_zero, Set.mem_Icc] at hθ
      linarith
    rw [hθ_eq]
    exact le_mul_of_one_le_left (norm_nonneg _) (by dsimp only [φ]; norm_num)
  · intro t ht
    have hker :
        ‖NormedSpace.exp (τ t • (0 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      simp [τ]
    have hx_le : ‖packState (x₁ t) (x₂ t)‖ ≤ (5 / 4 : ℝ) * Real.exp (t / 2) := by
      have hsq : ‖packState (x₁ t) (x₂ t)‖ ^ 2 ≤ ((5 / 4 : ℝ) * Real.exp (t / 2)) ^ 2 := by
        have hpos : 0 ≤ Real.exp (t / 2) ^ 2 := sq_nonneg _
        have h1 : ‖packState (x₁ t) (x₂ t)‖ ^ 2 = (5 / 4 : ℝ) * Real.exp (t / 2) ^ 2 := by
          simp [packState_def, x₁, x₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          ring
        rw [h1, mul_pow]
        nlinarith
      have hrhs : 0 ≤ (5 / 4 : ℝ) * Real.exp (t / 2) := by positivity
      nlinarith [norm_nonneg (packState (x₁ t) (x₂ t))]
    have hexp1 : (1 : ℝ) ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
    rw [hker]
    dsimp only [φ, deltaBar, rBar, η, ρ]
    nlinarith [Real.exp_pos (t / 2)]
  · intro t _ hzero
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hzero
    rw [hs_eq t] at h0
    have hpos : (0 : ℝ) < (19 / 2 : ℝ) * Real.exp (t / 2) := by positivity
    exact hpos.ne' h0
  · intro K
    obtain ⟨t, ht0, hlt⟩ := exists_gt_exp_half (c := 19 / 2) (by norm_num) K
    refine ⟨t, ht0, ?_⟩
    rw [hs_eq t]
    have hnorm_s :
        ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (19 / 2 : ℝ) * Real.exp (t / 2))‖ =
          (19 / 2 : ℝ) * Real.exp (t / 2) := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (19 / 2 : ℝ) * Real.exp (t / 2))]
    rwa [hnorm_s]

end Erratum2

/-! ### Erratum 3: Predictor Residual Loop in Corollary 1 Eq. (46) -/

section Erratum3

/-- Counterexample disproving Corollary 1 Eq. (46) (`\label{eqn:Bound_incerteza}`, line 562) when
`δ ≠ 0`: on the controllable two-state plant `A₁₁ = [0]`, `A₁₂ = [0]`, `A₂₁ = [1]`, `A₂₂ = [0]`,
`B₁ = [1]`, `D₁ = [0]`, `D₂ = [1]`, `S₂ = [1]`, `P₂ = [1/2]` (`Ā₂₂ = [-1]`,
`P₂ Ā₂₂ + Ā₂₂ᵀ P₂ = -1`), constant delay `τ(t) ≡ 4 ln 2` (`r̄ = 1/100`), `φ = 101/100`, `M = 1`,
and matched uncertainty `δ(x, t) = (3/5) x₂` (`δ̄ = 3/5`), the paper's Eq. (46) bound
`3/5 < 10000 / (10201 √2)` holds, yet the exact sliding-manifold solution `x₂(t) = e^{t/2}`,
`x̂₂(t) = (1/10) e^{t/2}`, `x₁(t) = -(1/10) e^{t/2}` satisfies the plant ODE, predictor formula,
reduced-order sliding dynamics, and interval Razumikhin condition while `‖x₂(t)‖ = e^{t/2} → ∞`. -/
theorem erratum3_corollary1_counterexample :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ B₁ _D₁ D₂ S₂ P₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (hP₂ : P₂.PosDef) (τ : ℝ → ℝ) (rBar : ℝ)
      (δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (deltaBar φ M : ℝ)
      (x₁ x₂ xHat₂ : ℝ → EuclideanSpace ℝ (Fin 1)),
      P₂ * aBar22 A₂₂ A₂₁ S₂ + (aBar22 A₂₂ A₂₁ S₂)ᵀ * P₂ = -1 ∧
      IsAdmissibleDelay τ rBar ∧
      Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := Fin 1) B₁) ∧
      HasFullColumnRank (fullB (n₂ := Fin 1) B₁) ∧
      IsMatchedParamUncertainty δ deltaBar ∧
      1 < φ ∧ 0 < M ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (τ 0), ‖NormedSpace.exp (s • A₂₂) * D₂‖ ≤ M) ∧
      deltaBar < 1 / (2 * φ * hP₂.isHermitian.maxEigenvalue *
        (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M) ∧
      (∀ t : ℝ, slidingVar S₂ (x₁ t) (xHat₂ t) = 0) ∧
      (∀ t : ℝ, predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t = xHat₂ t) ∧
      (∀ t : ℝ,
        HasDerivAt x₂
          (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (x₂ t) +
            mulVecE D₂ (δ (packState (x₁ t) (x₂ t)) t)) t) ∧
      (∀ t : ℝ,
        HasDerivAt xHat₂
          (mulVecE (aBar22 A₂₂ A₂₁ S₂) (xHat₂ t) +
            zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t) ∧
      (∀ t : ℝ, ∀ θ ∈ Set.Icc (t - τ t) t,
        ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) ∧
      (∀ K : ℝ, ∃ t ≥ (0 : ℝ), K < ‖x₂ t‖) := by
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let P₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  have hP₂ : P₂.PosDef := posDef_scalar_fin1 (1 / 2) (by norm_num)
  let τ₀ : ℝ := 4 * Real.log 2
  have hτ₀_pos : 0 < τ₀ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let τ : ℝ → ℝ := fun _ ↦ τ₀
  let rBar : ℝ := 1 / 100
  let δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ WithLp.toLp 2 (fun _ ↦ (3 / 5 : ℝ) * x (Sum.inr 0))
  let deltaBar : ℝ := 3 / 5
  let φ : ℝ := 101 / 100
  let M : ℝ := 1
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (t / 2))
  let xHat₂ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ) * Real.exp (t / 2))
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ ↦ -(1 / 10 : ℝ) * Real.exp (t / 2))
  have hexp_half_delay : Real.exp (-τ₀ / 2) = 1 / 4 := by
    have hrew : -τ₀ / 2 = -(((2 : ℕ) : ℝ) * Real.log 2) := by dsimp only [τ₀]; norm_num; ring
    rw [hrew, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have hexp_delay_apply : ∀ t : ℝ, Real.exp ((t - τ₀) / 2) = (1 / 4 : ℝ) * Real.exp (t / 2) := by
    intro t
    have hrew : (t - τ₀) / 2 = -τ₀ / 2 + t / 2 := by ring
    rw [hrew, Real.exp_add, hexp_half_delay]
  refine ⟨0, 0, 1, 0, 1, 0, 1, S₂, P₂, hP₂, τ, rBar, δ, deltaBar, φ, M,
    x₁, x₂, xHat₂,
    lyapunovEq_aBar22_fin1 (by simp only [P₂, S₂]; norm_num),
    isAdmissibleDelay_const hτ₀_pos.le (by norm_num) (by norm_num),
    by simpa using isControllable_lowerCoupled_fin1 0,
    hasFullColumnRank_fullB_one_fin1,
    isMatchedParamUncertainty_snd (c := 3 / 5) (by norm_num),
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    simp [M]
  · have hnorm_vec : ∀ (N : Matrix (Fin 1) (Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 1)),
        ‖mulVecE N y‖ = |N 0 0| * ‖y‖ := by
      intro N y
      have hy : ‖y‖ = |y.ofLp 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      have hNy : ‖mulVecE N y‖ = |(mulVecE N y).ofLp 0| := by
        simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      rw [hNy, mulVecE_fin1_apply, abs_mul, hy]
    have hlmax : hP₂.isHermitian.maxEigenvalue = 1 / 2 := by
      rw [← hP₂.posSemidef.l2_opNorm_eq_maxEigenvalue]
      refine le_antisymm ?_ ?_
      · change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1) P₂).toContinuousLinearMap‖
            ≤ 1 / 2
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
        change ‖mulVecE P₂ y‖ ≤ (1 / 2 : ℝ) * ‖y‖
        rw [hnorm_vec P₂ y, show |P₂ 0 0| = 1 / 2 by dsimp only [P₂]; norm_num]
      · let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
        have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq]
        have hmul : ‖mulVecE P₂ e₀‖ = 1 / 2 := by
          rw [hnorm_vec P₂ e₀, he₀, mul_one]
          dsimp only [P₂]
          norm_num
        simpa [he₀, hmul] using norm_mulVecE_le P₂ e₀
    have hS₂_norm : ‖S₂‖ ≤ 1 := by
      change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1) S₂).toContinuousLinearMap‖ ≤
        1
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
      change ‖mulVecE S₂ y‖ ≤ 1 * ‖y‖
      rw [hnorm_vec S₂ y, show |S₂ 0 0| = 1 by dsimp only [S₂]; norm_num]
    have hsqrt_le : Real.sqrt (1 + ‖S₂‖ ^ 2) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      nlinarith [norm_nonneg S₂]
    have hdenom_pos : 0 < 2 * φ * hP₂.isHermitian.maxEigenvalue *
        (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M := by
      have := hP₂.minEigenvalue_pos.trans_le hP₂.isHermitian.minEigenvalue_le_maxEigenvalue
      positivity
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt_bound : Real.sqrt (1 + ‖S₂‖ ^ 2) < 3 / 2 :=
      lt_of_le_of_lt hsqrt_le hsqrt2_lt
    have hnum_lt : 2 * (101 / 100 : ℝ) * (1 / 2) * (1 + 1 / 100) *
        Real.sqrt (1 + ‖S₂‖ ^ 2) * 1 * (3 / 5) < 1 := by
      calc
        2 * (101 / 100 : ℝ) * (1 / 2) * (1 + 1 / 100) *
            Real.sqrt (1 + ‖S₂‖ ^ 2) * 1 * (3 / 5)
          = (2 * (101 / 100 : ℝ) * (1 / 2) * (1 + 1 / 100) * 1 * (3 / 5)) *
              Real.sqrt (1 + ‖S₂‖ ^ 2) := by ring
        _ < (2 * (101 / 100 : ℝ) * (1 / 2) * (1 + 1 / 100) * 1 * (3 / 5)) *
              (3 / 2) :=
              mul_lt_mul_of_pos_left hsqrt_bound
                (by norm_num : (0 : ℝ) < 2 * (101 / 100) * (1 / 2) * (1 + 1 / 100) * 1 * (3 / 5))
        _ < 1 := by norm_num
    have hdenom_lt : 2 * φ * (1 / 2 : ℝ) *
        (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M * deltaBar < 1 := hnum_lt
    rw [hlmax] at hdenom_pos ⊢
    rw [lt_div_iff₀ hdenom_pos]
    calc
      deltaBar * (2 * φ * (1 / 2 : ℝ) * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M)
        = 2 * φ * (1 / 2 : ℝ) * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M * deltaBar := by ring
      _ < 1 := hdenom_lt
  · intro t
    ext i
    fin_cases i
    change (x₁ t + mulVecE S₂ (xHat₂ t)).ofLp 0 = 0
    rw [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply]
    simp [x₁, xHat₂, S₂]
  · intro t
    have h_int_real :
        (∫ θ in (t - τ₀)..t, -(1 / 10 : ℝ) * Real.exp (θ / 2)) =
          -(3 / 20 : ℝ) * Real.exp (t / 2) := by
      let F : ℝ → ℝ := fun θ ↦ -(1 / 5 : ℝ) * Real.exp (θ / 2)
      have hF : ∀ θ ∈ Set.uIcc (t - τ₀) t,
          HasDerivAt F (-(1 / 10 : ℝ) * Real.exp (θ / 2)) θ := by
        intro θ _
        have hlin : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) θ := by
          simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
        refine (hlin.exp.const_mul (-(1 / 5 : ℝ))).congr_deriv ?_
        ring
      have hint : IntervalIntegrable (fun θ ↦ -(1 / 10 : ℝ) * Real.exp (θ / 2))
          volume (t - τ₀) t :=
        (continuous_const.mul (Real.continuous_exp.comp (by continuity))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      dsimp only [F]
      rw [hexp_delay_apply t]
      ring
    have h_integrand : ∀ θ : ℝ,
        mulVecE (NormedSpace.exp ((t - θ) • (0 : Matrix (Fin 1) (Fin 1) ℝ)) * 1) (x₁ θ) =
        (-(1 / 10 : ℝ) * Real.exp (θ / 2)) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
      intro θ
      ext i
      fin_cases i
      change (mulVecE (NormedSpace.exp ((t - θ) • (0 : Matrix (Fin 1) (Fin 1) ℝ)) * 1)
          (x₁ θ)).ofLp 0 =
        ((-(1 / 10 : ℝ) * Real.exp (θ / 2)) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).ofLp 0
      rw [mulVecE_fin1_apply, mul_fin1_apply]
      simp [x₁]
    rw [predictorX2_def]
    simp_rw [h_integrand]
    rw [intervalIntegral.integral_smul_const, h_int_real]
    ext i
    fin_cases i
    change (mulVecE (NormedSpace.exp (τ t • (0 : Matrix (Fin 1) (Fin 1) ℝ))) (x₂ (t - τ t)) +
      (-(3 / 20 : ℝ) * Real.exp (t / 2)) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).ofLp 0 =
      (xHat₂ t).ofLp 0
    rw [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply]
    simp only [τ, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_eq, one_mul,
      x₂, xHat₂, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [hexp_delay_apply t]
    ring
  · intro t
    have hscalar : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2))
      ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      refine hlin.exp.congr_deriv ?_
      ring
    refine (hasDerivAt_toLp_fin1 hscalar).congr_deriv ?_
    ext i
    fin_cases i
    change (1 / 2 : ℝ) * Real.exp (t / 2) =
      (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ) (x₁ t) + mulVecE 0 (x₂ t) +
        mulVecE 1 (δ (packState (x₁ t) (x₂ t)) t)).ofLp 0
    simp only [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply]
    simp only [x₁, x₂, δ, packState_def, Matrix.one_apply_eq, Matrix.zero_apply,
      Sum.elim_inr, zero_mul, one_mul]
    ring
  · intro t
    have hscalar : HasDerivAt (fun r : ℝ ↦ (1 / 10 : ℝ) * Real.exp (r / 2))
        ((1 / 20 : ℝ) * Real.exp (t / 2)) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      refine (hlin.exp.const_mul (1 / 10 : ℝ)).congr_deriv ?_
      ring
    refine (hasDerivAt_toLp_fin1 hscalar).congr_deriv ?_
    ext i
    fin_cases i
    have hderiv_τ : deriv τ t = 0 := by simp [τ]
    change (1 / 20 : ℝ) * Real.exp (t / 2) =
      (mulVecE (aBar22 0 1 S₂) (xHat₂ t) +
        zetaTwo 0 1 τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t).ofLp 0
    rw [WithLp.ofLp_add, Pi.add_apply, mulVecE_fin1_apply, aBar22_def, Matrix.one_mul,
      zero_sub, Matrix.neg_apply, zetaTwo_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mulVecE_fin1_apply, mul_fin1_apply]
    simp only [S₂, τ, hderiv_τ, x₁, x₂, xHat₂, δ, packState_def, Matrix.one_apply_eq,
      smul_zero, NormedSpace.exp_zero, Sum.elim_inr]
    rw [hexp_delay_apply t]
    ring
  · intro t θ hθ
    have hexp_mono : Real.exp (θ / 2) ≤ Real.exp (t / 2) :=
      Real.exp_le_exp.mpr (by linarith [hθ.2])
    have hnorm_eq : ∀ r : ℝ,
        ‖packState (x₁ r) (x₂ r)‖ = Real.sqrt (101 / 100) * Real.exp (r / 2) := by
      intro r
      have hsq : ‖packState (x₁ r) (x₂ r)‖ ^ 2 =
          (Real.sqrt (101 / 100) * Real.exp (r / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        simp [packState_def, x₁, x₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        ring
      have hrhs : 0 ≤ Real.sqrt (101 / 100) * Real.exp (r / 2) := by positivity
      nlinarith [norm_nonneg (packState (x₁ r) (x₂ r))]
    rw [hnorm_eq θ, hnorm_eq t]
    have hsqrt_pos : 0 ≤ Real.sqrt (101 / 100) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (101 / 100) * Real.exp (θ / 2) ≤
        Real.sqrt (101 / 100) * Real.exp (t / 2) :=
      mul_le_mul_of_nonneg_left hexp_mono hsqrt_pos
    have h2 : Real.sqrt (101 / 100) * Real.exp (t / 2) ≤
        φ * (Real.sqrt (101 / 100) * Real.exp (t / 2)) := by
      dsimp only [φ]
      nlinarith [Real.exp_pos (t / 2)]
    exact h1.trans h2
  · intro K
    obtain ⟨t, ht0, hlt⟩ := exists_gt_exp_half (c := 1) le_rfl K
    refine ⟨t, ht0, ?_⟩
    have hnorm_x₂ : ‖x₂ t‖ = Real.exp (t / 2) := by
      simp [x₂, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm_x₂]
    linarith

end Erratum3

end Papers.arxiv_2507_21281
