module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.AdaptiveSamplingLaw
public import Papers.arxiv_2504_03560.MartingalePreliminaries
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Calculus.Gradient

/-!
# Moreau Conjugate Smoothness, Dual-Averaging Lyapunov Bounds, and Lemma B.1

Convex conjugate smoothness for the Nesterov dual-averaging proximal map `ndaConj`, the
nonnegative Lyapunov recursion for `ndaLyapunov`, the clock-scaled martingale strong law of large
numbers, `AssumptionRegI`, and the almost-sure convergence and finite-time active-set
identification of the dual-averaging decision sequence (`arXiv:2504.03560`, Lemma B.1) under
standard Lean axioms.
-/

public section

open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply ofLp_jointVec jointFst_apply jointSnd_apply
  jointFst_jointVec jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add
  jointVec_neg jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff coupledGSeq_apply
  coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ
  coupledNDAMu_succ ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "toLin " M:1024 => Matrix.toEuclideanLin M

variable {p s r q m : ℕ}

/-! ### 1. Proximal Conjugate `ndaConj` and 1-Smoothness -/

section NDAConj

/-- Fenchel conjugate of `(1/2) ‖· - θ₀‖² + δ_Θ` evaluated at `z`:
`max_{θ ∈ Θ} { ⟪z, θ⟫ - (1/2) ‖θ - θ₀‖² }`. -/
noncomputable def ndaConj (Θ : Set (EucV s)) (θ₀ z : EucV s) : ℝ :=
  ⟪z, ndaStep Θ θ₀ (-z)⟫ - (1 / 2 : ℝ) * ‖ndaStep Θ θ₀ (-z) - θ₀‖ ^ 2

theorem ndaConj_def (Θ : Set (EucV s)) (θ₀ : EucV s) :
    ndaConj Θ θ₀ = fun z ↦
      ⟪z, ndaStep Θ θ₀ (-z)⟫ - (1 / 2 : ℝ) * ‖ndaStep Θ θ₀ (-z) - θ₀‖ ^ 2 := by rfl

@[local simp] theorem ndaConj_apply (Θ : Set (EucV s)) (θ₀ z : EucV s) :
    ndaConj Θ θ₀ z = ⟪z, ndaStep Θ θ₀ (-z)⟫ - (1 / 2 : ℝ) * ‖ndaStep Θ θ₀ (-z) - θ₀‖ ^ 2 := by
  rfl

/-- At zero cumulative gradient, the dual-averaging proximal step returns `θ₀ ∈ Θ`. -/
theorem ndaStep_zero_of_mem {Θ : Set (EucV s)} (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ Θ) : ndaStep Θ θ₀ 0 = θ₀ := by
  symm; rw [eq_ndaStep_iff_inner_nonneg ⟨θ₀, hθ₀⟩ hcl hconv]; exact ⟨hθ₀, fun _ _ ↦ by simp⟩

/-- One-smoothness upper bound for `ndaConj Θ θ₀`. -/
theorem ndaConj_smooth_bound {Θ : Set (EucV s)} (hne : Θ.Nonempty) (hcl : IsClosed Θ)
    (hconv : Convex ℝ Θ) (θ₀ z₁ z₂ : EucV s) :
    ndaConj Θ θ₀ z₂ ≤
      ndaConj Θ θ₀ z₁ + ⟪ndaStep Θ θ₀ (-z₁), z₂ - z₁⟫ + (1 / 2 : ℝ) * ‖z₂ - z₁‖ ^ 2 := by
  set q₁ := ndaStep Θ θ₀ (-z₁); set q₂ := ndaStep Θ θ₀ (-z₂)
  have hvi := inner_ndaStep_nonneg hne hcl hconv θ₀ (-z₁) (ndaStep_mem hne hcl hconv θ₀ (-z₂))
  change 0 ≤ ⟪-z₁ + (q₁ - θ₀), q₂ - q₁⟫ at hvi
  rw [inner_add_left, inner_neg_left] at hvi
  have hnorm : ‖q₂ - θ₀‖ ^ 2 = ‖q₁ - θ₀‖ ^ 2 + 2 * ⟪q₁ - θ₀, q₂ - q₁⟫ + ‖q₂ - q₁‖ ^ 2 := by
    rw [show q₂ - θ₀ = (q₁ - θ₀) + (q₂ - q₁) by abel, norm_add_sq_real]
  have hcs : ⟪z₂ - z₁, q₂ - q₁⟫ - (1 / 2 : ℝ) * ‖q₂ - q₁‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ ^ 2 := by
    nlinarith [real_inner_le_norm (z₂ - z₁) (q₂ - q₁), sq_nonneg (‖z₂ - z₁‖ - ‖q₂ - q₁‖)]
  have hid : ⟪z₂, q₂⟫ - ⟪z₁, q₁⟫ - ⟪q₁, z₂ - z₁⟫ = ⟪z₂ - z₁, q₂ - q₁⟫ + ⟪z₁, q₂ - q₁⟫ := by
    simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm z₂ q₁, real_inner_comm z₁ q₁]
    ring
  simp only [ndaConj_apply]; change ⟪z₂, q₂⟫ - (1 / 2 : ℝ) * ‖q₂ - θ₀‖ ^ 2 ≤
    ⟪z₁, q₁⟫ - (1 / 2 : ℝ) * ‖q₁ - θ₀‖ ^ 2 + ⟪q₁, z₂ - z₁⟫ + (1 / 2 : ℝ) * ‖z₂ - z₁‖ ^ 2
  linarith

end NDAConj
attribute [local simp] ndaConj_apply

/-! ### 2. Dual-Averaging Lyapunov Function `ndaLyapunov` and Descent Inequality -/

section NDALyapunov

/-- Dual-averaging Lyapunov functional `⟪S + (θ - θ₀), θStar - θ⟫ + (1/2) ‖θ - θStar‖²`. -/
noncomputable def ndaLyapunov (θ₀ θStar S θ : EucV s) : ℝ :=
  ⟪S + (θ - θ₀), θStar - θ⟫ + (1 / 2 : ℝ) * ‖θ - θStar‖ ^ 2

theorem ndaLyapunov_def : ndaLyapunov (s := s) = fun θ₀ θStar S θ ↦
    ⟪S + (θ - θ₀), θStar - θ⟫ + (1 / 2 : ℝ) * ‖θ - θStar‖ ^ 2 := by rfl

@[local simp] theorem ndaLyapunov_apply (θ₀ θStar S θ : EucV s) :
    ndaLyapunov θ₀ θStar S θ = ⟪S + (θ - θ₀), θStar - θ⟫ + (1 / 2 : ℝ) * ‖θ - θStar‖ ^ 2 := by
  rfl

/-- Nonnegativity of `ndaLyapunov` evaluated at the proximal iterate `ndaStep Θ θ₀ S`. -/
theorem ndaLyapunov_nonneg {Θ : Set (EucV s)} (hne : Θ.Nonempty) (hcl : IsClosed Θ)
    (hconv : Convex ℝ Θ) (θ₀ : EucV s) {θStar : EucV s} (hθStar : θStar ∈ Θ) (S : EucV s) :
    0 ≤ ndaLyapunov θ₀ θStar S (ndaStep Θ θ₀ S) := by
  rw [ndaLyapunov_apply]; exact add_nonneg (inner_ndaStep_nonneg hne hcl hconv θ₀ S hθStar)
    (by positivity)

/-- Quadratic lower bound `(1/2) ‖ndaStep Θ θ₀ S - θStar‖² ≤ ndaLyapunov θ₀ θStar S (...)`. -/
theorem half_norm_sub_sq_le_ndaLyapunov {Θ : Set (EucV s)} (hne : Θ.Nonempty) (hcl : IsClosed Θ)
    (hconv : Convex ℝ Θ) (θ₀ : EucV s) {θStar : EucV s} (hθStar : θStar ∈ Θ) (S : EucV s) :
    (1 / 2 : ℝ) * ‖ndaStep Θ θ₀ S - θStar‖ ^ 2 ≤ ndaLyapunov θ₀ θStar S (ndaStep Θ θ₀ S) := by
  rw [ndaLyapunov_apply]; linarith [inner_ndaStep_nonneg hne hcl hconv θ₀ S hθStar]

/-- Conjugate identity expressing `ndaLyapunov` at `ndaStep Θ θ₀ S` via `ndaConj Θ θ₀ (-S)`. -/
theorem ndaLyapunov_eq_ndaConj (Θ : Set (EucV s)) (θ₀ θStar S : EucV s) :
    ndaLyapunov θ₀ θStar S (ndaStep Θ θ₀ S) =
      ⟪S, θStar⟫ + (1 / 2 : ℝ) * ‖θStar - θ₀‖ ^ 2 + ndaConj Θ θ₀ (-S) := by
  set θ := ndaStep Θ θ₀ S
  simp only [ndaLyapunov_apply, ndaConj_apply, neg_neg, inner_add_left, inner_neg_left]
  have hnorm : ‖θ - θStar‖ ^ 2 = ‖θ - θ₀‖ ^ 2 - 2 * ⟪θ - θ₀, θStar - θ₀⟫ + ‖θStar - θ₀‖ ^ 2 := by
    rw [show θ - θStar = (θ - θ₀) - (θStar - θ₀) by abel, norm_sub_sq_real]
  have hcross : ⟪θ - θ₀, θStar - θ⟫ = ⟪θ - θ₀, θStar - θ₀⟫ - ‖θ - θ₀‖ ^ 2 := by
    rw [show θStar - θ = (θStar - θ₀) - (θ - θ₀) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
  rw [inner_sub_right, hnorm, hcross]; ring

private lemma ndaLyapunov_add_le {Θ : Set (EucV s)} (hne : Θ.Nonempty) (hcl : IsClosed Θ)
    (hconv : Convex ℝ Θ) (θ₀ θStar S δ : EucV s) :
    ndaLyapunov θ₀ θStar (S + δ) (ndaStep Θ θ₀ (S + δ)) ≤
      ndaLyapunov θ₀ θStar S (ndaStep Θ θ₀ S) - ⟪δ, ndaStep Θ θ₀ S - θStar⟫ +
        (1 / 2 : ℝ) * ‖δ‖ ^ 2 := by
  rw [ndaLyapunov_eq_ndaConj, ndaLyapunov_eq_ndaConj, inner_add_left, inner_sub_right]
  have hsm := ndaConj_smooth_bound hne hcl hconv θ₀ (-S) (-(S + δ))
  rw [neg_neg, show -(S + δ) - -S = -δ by abel, norm_neg, inner_neg_right,
    real_inner_comm δ (ndaStep Θ θ₀ S)] at hsm
  linarith

/-- One-step recursion inequality for `ndaLyapunov` along `S n = ∑ k < n, α_seq k • g k`. -/
theorem ndaLyapunov_step_le {Θ : Set (EucV s)} (hne : Θ.Nonempty) (hcl : IsClosed Θ)
    (hconv : Convex ℝ Θ) (θ₀ θStar : EucV s) (α_seq : ℕ → ℝ) (g : ℕ → EucV s) (n : ℕ) :
    let S := fun k ↦ ∑ j ∈ Finset.range k, α_seq j • g j
    ndaLyapunov θ₀ θStar (S (n + 1)) (ndaStep Θ θ₀ (S (n + 1))) ≤
      ndaLyapunov θ₀ θStar (S n) (ndaStep Θ θ₀ (S n)) -
        α_seq n * ⟪g n, ndaStep Θ θ₀ (S n) - θStar⟫ +
        (1 / 2 : ℝ) * (α_seq n ^ 2 * ‖g n‖ ^ 2) := by
  dsimp only; rw [Finset.sum_range_succ]
  refine (ndaLyapunov_add_le hne hcl hconv θ₀ θStar _ (α_seq n • g n)).trans_eq ?_
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end NDALyapunov
attribute [local simp] ndaLyapunov_apply

/-! ### 3. Clock-Scaled Martingale Strong Law of Large Numbers -/

section ClockMartingale

/-- Hilbert-space martingale strong law scaled by `√(ndaStepClock α γ (n + 1))`. -/
theorem ae_tendsto_inv_sqrt_ndaStepClock_martingale_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} (hd_md : MeasureTheory.IsMartingaleDifference d ℱ P)
    (hd_L2 : ∀ n, MemLp (d n) 2 P) {C : ℝ}
    (hd_bd : ∀ n, P[fun ω ↦ ‖d n ω‖ ^ 2 | ℱ n] ≤ᵐ[P] fun _ ↦ C)
    {α γ : ℝ} (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • d k ω) atTop (𝓝 0) := by
  let M (n : ℕ) (ω : Ω) : E := ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • d k ω
  have hM : Martingale M ℱ P := by
    rw [show M = MeasureTheory.martingaleSum (fun k ω ↦ ndaStepSize α γ (k + 1) • d k ω) from
      funext₂ fun n ω ↦ by simp [M, MeasureTheory.martingaleSum_def]]
    exact (hd_md.smul_deterministic _).martingale_martingaleSum
  have hdiff_eq (n : ℕ) (ω : Ω) : M (n + 1) ω - M n ω = ndaStepSize α γ (n + 1) • d n ω := by
    dsimp only [M]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hdiff_L2 (n : ℕ) : MemLp (fun ω ↦ M (n + 1) ω - M n ω) 2 P := by
    simp_rw [hdiff_eq]; exact (hd_L2 n).const_smul (ndaStepSize α γ (n + 1))
  let d_seq (n : ℕ) : ℝ := √(ndaStepClock α γ (max n 1))
  have hd_pos (n : ℕ) : 0 < d_seq n := Real.sqrt_pos.mpr (by
    rw [show max n 1 = (max n 1 - 1) + 1 by omega]; exact ndaStepClock_succ_pos hα γ _)
  have hd_mono : Monotone d_seq := fun _ _ hij ↦
    Real.sqrt_le_sqrt ((ndaStepClock_strictMono hα γ).monotone (max_le_max_right 1 hij))
  have hd_top : Tendsto d_seq atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only [Function.comp_def, d_seq]; rw [max_eq_left hn])
      (Real.tendsto_sqrt_atTop.comp (tendsto_ndaStepClock_atTop hα hγ₂))
  have hae_bd : ∀ᵐ ω ∂P, ∀ n,
      0 ≤ (d_seq (n + 1))⁻¹ ^ 2 * P[fun ω' ↦ ‖M (n + 1) ω' - M n ω'‖ ^ 2 | ℱ n] ω ∧
      (d_seq (n + 1))⁻¹ ^ 2 * P[fun ω' ↦ ‖M (n + 1) ω' - M n ω'‖ ^ 2 | ℱ n] ω ≤
        ((ndaStepClock α γ 1)⁻¹ * max C 0) * ndaStepSize α γ (n + 1) ^ 2 := by
    rw [ae_all_iff]; intro n
    have hpt : (fun ω' ↦ ‖M (n + 1) ω' - M n ω'‖ ^ 2) =
        ndaStepSize α γ (n + 1) ^ 2 • fun ω' ↦ ‖d n ω'‖ ^ 2 := funext fun ω' ↦ by
      rw [hdiff_eq, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hpull : P[fun ω' ↦ ‖M (n + 1) ω' - M n ω'‖ ^ 2 | ℱ n] =ᵐ[P]
        ndaStepSize α γ (n + 1) ^ 2 • P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] := by
      rw [hpt]; exact condExp_smul _ _ _
    have hdn : (d_seq (n + 1))⁻¹ ^ 2 = (ndaStepClock α γ (n + 1))⁻¹ := by
      dsimp only [d_seq]; rw [max_eq_left (Nat.le_add_left 1 n), inv_pow,
        Real.sq_sqrt (ndaStepClock_succ_pos hα γ n).le]
    have hinv_le : (ndaStepClock α γ (n + 1))⁻¹ ≤ (ndaStepClock α γ 1)⁻¹ := inv_anti₀
      (ndaStepClock_succ_pos hα γ 0)
      ((ndaStepClock_strictMono hα γ).monotone (Nat.succ_le_succ (Nat.zero_le n)))
    filter_upwards [condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg ‖M (n + 1) ω - M n ω‖),
      hpull, hd_bd n] with ω hω_nn hω_eq hω_le
    refine ⟨mul_nonneg (sq_nonneg _) hω_nn, ?_⟩
    rw [hdn, hω_eq, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hω_le.trans (le_max_left C 0))
        (sq_nonneg (ndaStepSize α γ (n + 1)))) (inv_nonneg.mpr (ndaStepClock_succ_pos hα γ n).le)
    have h2 := mul_le_mul_of_nonneg_right hinv_le
      (mul_nonneg (sq_nonneg (ndaStepSize α γ (n + 1))) (le_max_right C 0))
    exact (h1.trans h2).trans_eq (by ring)
  filter_upwards [martingale_inv_smul_ae_tendsto_zero hM hdiff_L2 hd_pos hd_mono hd_top,
    hae_bd] with ω hmart hbd
  refine ((hmart (Summable.of_nonneg_of_le (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2)
    ((summable_ndaStepSize_succ_sq α hγ₁).mul_left _))).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [d_seq, M, Function.comp_def]; rw [max_eq_left (Nat.le_add_left 1 n)]

end ClockMartingale

/-! ### 4. Regularity Assumptions I (`AssumptionRegI`) -/

section RegI

/-- First regularity assumption bundle (`AssumptionRegI`, `arXiv:2504.03560`, Section 4.1). -/
structure AssumptionRegI (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (ℙ₀ : Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) : Prop where
  /-- Quadratic growth of `f(·) - f(θ*)` on `Θ` and `v(θ*, ·) - v(θ*, μ*)` on `ℳ`. -/
  strong_convex : ∃ c₁ : ℝ, 0 < c₁ ∧
    (∀ θ ∈ polyhedron A b, c₁ * ‖θ - θStar‖ ^ 2 ≤ f θ - f θStar) ∧
    (∀ μ ∈ polyhedron C d,
      c₁ * ‖μ - μStar‖ ^ 2 ≤ isVarObj A b ℙ₀ G ℓ θStar μ - isVarObj A b ℙ₀ G ℓ θStar μStar)
  /-- Lipschitz gradient growth at `θ*` for `∇f` and at `μ*` for `∇_μ v(θ*, ·)`. -/
  lipschitz_grad : ∃ c₂ : ℝ,
    (∀ θ ∈ polyhedron A b, ‖gradient f θ - gradient f θStar‖ ≤ c₂ * ‖θ - θStar‖) ∧
    (∀ μ ∈ polyhedron C d,
      ‖gradient (isVarObj A b ℙ₀ G ℓ θStar) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar‖ ≤
        c₂ * ‖μ - μStar‖)
  /-- Quadratic `θ`-Lipschitz bound on `∇_μ v(θ, μ)` along the optimal active face of `Θ`. -/
  var_grad_theta_lip : ∃ c₃ : ℝ, ∀ μ ∈ polyhedron C d, ∀ θ ∈ polyhedron A b,
    (∀ j ∈ activeFinset A b θStar, (A *ᵥ θ.ofLp) j = b j) →
    (∀ j ∈ inactiveFinset A b θStar, (A *ᵥ θ.ofLp) j < b j) →
    ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μ‖ ≤
      c₃ * ‖θ - θStar‖ ^ 2
  /-- Strict complementarity `-∇f(θ*) = A_a*ᵀ λ` with `λ > 0`. -/
  strict_comp_theta : ∃ lam : ↥(activeFinset A b θStar) → ℝ,
    (∀ j, 0 < lam j) ∧ -gradient f θStar = toLin (activeMatrix A b θStar).transpose (toLp 2 lam)

theorem assumptionRegI_iff {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
    {ℙ₀ : Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} :
    AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar ↔
      (∃ c₁ : ℝ, 0 < c₁ ∧ (∀ θ ∈ polyhedron A b, c₁ * ‖θ - θStar‖ ^ 2 ≤ f θ - f θStar) ∧
        (∀ μ ∈ polyhedron C d, c₁ * ‖μ - μStar‖ ^ 2 ≤
          isVarObj A b ℙ₀ G ℓ θStar μ - isVarObj A b ℙ₀ G ℓ θStar μStar)) ∧
      (∃ c₂ : ℝ,
        (∀ θ ∈ polyhedron A b, ‖gradient f θ - gradient f θStar‖ ≤ c₂ * ‖θ - θStar‖) ∧
        (∀ μ ∈ polyhedron C d,
          ‖gradient (isVarObj A b ℙ₀ G ℓ θStar) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar‖ ≤
            c₂ * ‖μ - μStar‖)) ∧
      (∃ c₃ : ℝ, ∀ μ ∈ polyhedron C d, ∀ θ ∈ polyhedron A b,
        (∀ j ∈ activeFinset A b θStar, (A *ᵥ θ.ofLp) j = b j) →
        (∀ j ∈ inactiveFinset A b θStar, (A *ᵥ θ.ofLp) j < b j) →
        ‖gradient (isVarObj A b ℙ₀ G ℓ θ) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μ‖ ≤
          c₃ * ‖θ - θStar‖ ^ 2) ∧
      (∃ lam : ↥(activeFinset A b θStar) → ℝ, (∀ j, 0 < lam j) ∧
        -gradient f θStar = toLin (activeMatrix A b θStar).transpose (toLp 2 lam)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end RegI

/-! ### 5. Almost-Sure Convergence and Active-Set Identification (`Lemma B.1`) -/

section LemmaB1

private lemma subgradient_le_of_convexOn_hasGradientAt {Θ : Set (EucV s)} {f : EucV s → ℝ}
    (hconv : ConvexOn ℝ Θ f) {x y : EucV s} (hx : x ∈ Θ) (hy : y ∈ Θ)
    (hgrad : HasGradientAt f (gradient f x) x) : f x - f y ≤ ⟪gradient f x, x - y⟫ := by
  set d := y - x
  have hray : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • d) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, d⟫) := by
    simpa [Function.comp_def, sub_zero] using
      (hasDerivAt_ray_of_hasGradientAt hgrad (v := d)).tendsto_slope_zero_right
  have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x + t • d) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hle := hconv.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • d by simp [d]; module] at hle
    simp only [smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht0.le)).trans_eq
      (inv_mul_cancel_left₀ ht0.ne' _)
  have hres := le_of_tendsto hray hbd
  rw [show d = -(x - y) from (neg_sub x y).symm, inner_neg_right] at hres; linarith

private lemma sum_split_noise_grad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → ℝ) (g gf : ℕ → E) (gfStar : E) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k • g k =
      (∑ k ∈ Finset.range (n + 1), a k • (g k - gf k)) +
        (∑ k ∈ Finset.range (n + 1), a k • (gf k - gfStar)) +
        (∑ k ∈ Finset.range (n + 1), a k) • gfStar := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add, ← smul_add, sub_add_sub_cancel, sub_add_cancel]

/-- Uniform gradient norm bound `‖∇f(θ)‖ ≤ G_M` on `polyhedron A b` under `AssumptionIS`. -/
theorem norm_gradient_le_of_assumptionIS {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {ℙ_IS : EucV m → Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    {θ : EucV s} (hθ : θ ∈ polyhedron A b) : ‖gradient f θ‖ ≤ G_M := by
  have hμ := hIS.mem_polyhedron
  have := hF.isProb μStar hμ
  have : ℙ₀.HaveLebesgueDecomposition (ℙ_IS μStar) :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ℙ₀ (ℙ_IS μStar)
  let Y : EucV r → EucV s := paramISStochGrad G ℓ μStar θ
  have hYm : AEStronglyMeasurable Y (ℙ_IS μStar) := by
    rw [show Y = fun x ↦ ℓ x μStar • G θ x from funext fun x ↦ paramISStochGrad_apply ..]
    exact ((hF.measurable_ℓ μStar hμ).smul
      (hG_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hsq_int : Integrable (fun x ↦ ‖Y x‖ ^ 2) (ℙ_IS μStar) := by
    refine ((integrable_rnDeriv_smul_iff (hF.absCont μStar hμ)).mpr
      (hIS.integrable_G_sq θ hθ μStar (hIS.polyhedron_subset_domain hμ))).congr ?_
    filter_upwards [hF.rnDeriv_ae_eq μStar hμ] with x hx
    rw [smul_eq_mul, hx]; dsimp only [Y]
    rw [paramISStochGrad_apply, norm_smul, Real.norm_of_nonneg (hF.nonneg_ℓ x μStar)]; ring
  have h1_int : Integrable (fun x ↦ ‖Y x‖) (ℙ_IS μStar) :=
    ((memLp_two_iff_integrable_sq_norm hYm).mpr hsq_int).norm.integrable one_le_two
  let c : ℝ := ∫ x, ‖Y x‖ ∂(ℙ_IS μStar)
  have hvar : c ^ 2 ≤ ∫ x, ‖Y x‖ ^ 2 ∂(ℙ_IS μStar) := by
    have h2c : Integrable (fun x ↦ 2 * c * ‖Y x‖) (ℙ_IS μStar) := h1_int.const_mul (2 * c)
    have h0 : 0 ≤ ∫ x, (‖Y x‖ ^ 2 - 2 * c * ‖Y x‖ + c ^ 2) ∂(ℙ_IS μStar) :=
      integral_nonneg fun x ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (‖Y x‖ - c)]
    rw [integral_add (f := fun x ↦ ‖Y x‖ ^ 2 - 2 * c * ‖Y x‖) (g := fun _ ↦ c ^ 2)
        (hsq_int.sub h2c) (integrable_const _),
      integral_sub (f := fun x ↦ ‖Y x‖ ^ 2) (g := fun x ↦ 2 * c * ‖Y x‖) hsq_int h2c,
      integral_const_mul, integral_const] at h0
    simp only [smul_eq_mul, probReal_univ, one_mul, c] at h0; linarith
  have hnorm_le : ‖gradient f θ‖ ≤ c := by
    rw [← hmean θ hθ, ← hF.integral_paramISStochGrad_eq hμ G θ]
    exact norm_integral_le_integral_norm Y
  have hsq_le : ∫ x, ‖Y x‖ ^ 2 ∂(ℙ_IS μStar) ≤ G_M ^ 2 := by
    change ∫ x, ‖paramISStochGrad G ℓ μStar θ x‖ ^ 2 ∂(ℙ_IS μStar) ≤ G_M ^ 2
    rw [hF.integral_norm_paramISStochGrad_sq_eq hμ G θ]; exact hIS.bound_G_sq θ hθ μStar hμ
  nlinarith [sq_nonneg (‖gradient f θ‖ - G_M), hIS.nonneg_G_M, norm_nonneg (gradient f θ)]

private lemma lemma_as_conv_theta_det {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {ℙ₀ : Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar θ₀ : EucV s} {μStar : EucV m} (hθ₀ : θ₀ ∈ polyhedron A b)
    (hθStar : θStar ∈ polyhedron A b) (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hopt : ∀ θ ∈ polyhedron A b, 0 ≤ ⟪gradient f θStar, θ - θStar⟫) {α γ : ℝ} (hα : 0 < α)
    (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1) {θ g : ℕ → EucV s} (hθ_mem : ∀ n, θ n ∈ polyhedron A b)
    (hθ_eq : ∀ n, θ n = ndaStep (polyhedron A b) θ₀
      (∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • g k))
    (hsum : Summable fun k ↦ ndaStepSize α γ (k + 1) * ‖θ k - θStar‖ ^ 2)
    {r₀ : ℝ} (hR_lim : Tendsto (fun n ↦ ndaLyapunov θ₀ θStar
      (∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • g k) (θ n)) atTop (𝓝 r₀))
    (hM_lim : Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • (g k - gradient f (θ k)))
      atTop (𝓝 0))
    {C_bd : ℝ} (hE_bd : ∀ n, ‖∑ k ∈ Finset.range (n + 1),
      ndaStepSize α γ (k + 1) • (gradient f (θ k) - gradient f θStar)‖ ^ 2 ≤
        C_bd * ndaStepClock α γ (n + 1)) :
    Tendsto θ atTop (𝓝 θStar) ∧ ∃ N : ℕ, ∀ n ≥ N,
      activeFinset A b (θ n) = activeFinset A b θStar ∧
        inactiveFinset A b (θ n) = inactiveFinset A b θStar := by
  let a (k : ℕ) := ndaStepSize α γ (k + 1)
  let bC (n : ℕ) := ndaStepClock α γ n
  let S (n : ℕ) := ∑ k ∈ Finset.range n, a k • g k
  let R (n : ℕ) := ndaLyapunov θ₀ θStar (S n) (θ n)
  let M_sum (n : ℕ) := ∑ k ∈ Finset.range (n + 1), a k • (g k - gradient f (θ k))
  let E_sum (n : ℕ) := ∑ k ∈ Finset.range (n + 1), a k • (gradient f (θ k) - gradient f θStar)
  have hb_pos (k : ℕ) : 0 < bC (k + 1) := ndaStepClock_succ_pos hα γ k
  have hS_split (n : ℕ) : S (n + 1) = M_sum n + E_sum n + bC (n + 1) • gradient f θStar := by
    dsimp only [S, M_sum, E_sum, bC]; rw [ndaStepClock_def]
    exact sum_split_noise_grad a g (fun j ↦ gradient f (θ j)) (gradient f θStar) n
  have hθ_lim : Tendsto θ atTop (𝓝 θStar) := by
    have hsum' : Summable (fun k ↦ (a k / bC (k + 1)) * (bC (k + 1) * ‖θ k - θStar‖ ^ 2)) :=
      hsum.congr fun k ↦ by dsimp only [a, bC]; rw [← mul_assoc, div_mul_cancel₀ _ (hb_pos k).ne']
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_zero_of_summable_mul
      (fun k ↦ div_nonneg (ndaStepSize_nonneg hα.le γ (k + 1)) (hb_pos k).le)
      (not_summable_ndaStepSize_div_ndaStepClock hα (by linarith) hγ₂)
      (fun k ↦ mul_nonneg (hb_pos k).le (sq_nonneg _)) hsum'
    let m (i : ℕ) := φ (i + 1)
    let k (i : ℕ) := φ (i + 1) - 1
    have hφ_ge (i : ℕ) : i + 1 ≤ φ (i + 1) := hφ_mono.id_le (i + 1)
    have hkm (i : ℕ) : k i + 1 = m i := by dsimp only [k, m]; have := hφ_ge i; omega
    have hm_top : Tendsto m atTop atTop := hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    have hk_ge (i : ℕ) : i ≤ k i := by dsimp only [k]; have := hφ_ge i; omega
    have hk_top : Tendsto k atTop atTop := tendsto_atTop_mono hk_ge tendsto_id
    have hm_sq : Tendsto (fun i ↦ bC (m i) * ‖θ (m i) - θStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun i ↦ mul_nonneg (by rw [← hkm i]; exact (hb_pos (k i)).le) (sq_nonneg _))
        (fun i ↦ mul_le_mul_of_nonneg_right
          ((ndaStepClock_strictMono hα γ).monotone (Nat.le_succ _)) (sq_nonneg _))
        (hφ_lim.comp (tendsto_add_atTop_nat 1))
    have h_sc_norm : Tendsto (fun i ↦ √(bC (m i)) * ‖θ (m i) - θStar‖) atTop (𝓝 0) := by
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hm_sq; rw [Real.sqrt_zero] at hsq
      refine hsq.congr fun i ↦ ?_; dsimp only [Function.comp_def]
      rw [Real.sqrt_mul (by rw [← hkm i]; exact (hb_pos (k i)).le), Real.sqrt_sq (norm_nonneg _)]
    have h_norm : Tendsto (fun i ↦ ‖θ (m i) - θStar‖) atTop (𝓝 0) := by
      have hsc_pos : 0 < √(bC 1) := Real.sqrt_pos.mpr (hb_pos 0)
      refine squeeze_zero (g := fun i ↦ (√(bC 1))⁻¹ * (√(bC (m i)) * ‖θ (m i) - θStar‖))
        (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (by simpa only [mul_zero] using h_sc_norm.const_mul (√(bC 1))⁻¹)
      have h1m : √(bC 1) ≤ √(bC (m i)) :=
        Real.sqrt_le_sqrt ((ndaStepClock_strictMono hα γ).monotone (by have := hkm i; omega))
      rw [← mul_assoc, inv_mul_eq_div]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hsc_pos).mpr h1m)
    let C_nn : ℝ := max C_bd 0
    let U (i : ℕ) : ℝ :=
      ‖(√(bC (k i + 1)))⁻¹ • M_sum (k i)‖ * (√(bC (m i)) * ‖θ (m i) - θStar‖) +
        √C_nn * (√(bC (m i)) * ‖θ (m i) - θStar‖) +
        (‖θ (m i) - θStar‖ + ‖θStar - θ₀‖) * ‖θ (m i) - θStar‖ +
        (1 / 2 : ℝ) * ‖θ (m i) - θStar‖ ^ 2
    have hU_lim : Tendsto U atTop (𝓝 0) := by
      simpa only [U, Function.comp_def, norm_zero, zero_mul, mul_zero, zero_add, add_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (((((hM_lim.comp hk_top).norm.mul h_sc_norm).add
          ((tendsto_const_nhds (x := √C_nn)).mul h_sc_norm)).add
          ((h_norm.add (tendsto_const_nhds (x := ‖θStar - θ₀‖))).mul h_norm)).add
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h_norm.pow 2)))
    have hR_sub : Tendsto (fun i ↦ R (m i)) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) hU_lim
      · dsimp only [R]; rw [hθ_eq (m i)]
        exact ndaLyapunov_nonneg ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b) (convex_polyhedron A b)
          θ₀ hθStar (S (m i))
      · have hsq_pos : 0 < √(bC (k i + 1)) := Real.sqrt_pos.mpr (hb_pos (k i))
        have hM_bd : ⟪M_sum (k i), θStar - θ (m i)⟫ ≤
            ‖(√(bC (k i + 1)))⁻¹ • M_sum (k i)‖ * (√(bC (m i)) * ‖θ (m i) - θStar‖) := by
          conv_lhs => rw [← smul_inv_smul₀ hsq_pos.ne' (M_sum (k i)), real_inner_smul_left]
          refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hsq_pos.le).trans_eq ?_
          rw [hkm i, norm_sub_rev]; ring
        have hE_bd' : ⟪E_sum (k i), θStar - θ (m i)⟫ ≤
            √C_nn * (√(bC (m i)) * ‖θ (m i) - θStar‖) := by
          have h2 := Real.sqrt_le_sqrt ((hE_bd (k i)).trans
            (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (hb_pos (k i)).le))
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (le_max_right C_bd 0),
            show ndaStepClock α γ (k i + 1) = bC (m i) by rw [← hkm i]] at h2
          exact (real_inner_le_norm _ _).trans (by
            rw [norm_sub_rev]
            exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring))
        have hG_bd : ⟪bC (m i) • gradient f θStar, θStar - θ (m i)⟫ ≤ 0 := by
          rw [real_inner_smul_left, show θStar - θ (m i) = -(θ (m i) - θStar) by abel,
            inner_neg_right]
          nlinarith [hopt (θ (m i)) (hθ_mem (m i)),
            (by rw [← hkm i]; exact (hb_pos (k i)).le : 0 ≤ bC (m i))]
        have hth_bd : ⟪θ (m i) - θ₀, θStar - θ (m i)⟫ ≤
            (‖θ (m i) - θStar‖ + ‖θStar - θ₀‖) * ‖θ (m i) - θStar‖ := by
          have htri : ‖θ (m i) - θ₀‖ ≤ ‖θ (m i) - θStar‖ + ‖θStar - θ₀‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (θ (m i) - θStar) (θStar - θ₀)
          exact (real_inner_le_norm _ _).trans (by
            rw [norm_sub_rev θStar (θ (m i))]
            exact mul_le_mul_of_nonneg_right htri (norm_nonneg _))
        dsimp only [R, U]; rw [ndaLyapunov_apply]
        conv_lhs => rw [← hkm i, hS_split (k i), hkm i]
        rw [inner_add_left, inner_add_left, inner_add_left]; linarith
    rw [tendsto_nhds_unique (hR_lim.comp hm_top) hR_sub] at hR_lim
    have hnorm_sq_lim : Tendsto (fun n ↦ ‖θ n - θStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ 2 * R n) (fun _ ↦ sq_nonneg _) (fun n ↦ by
        have hle := half_norm_sub_sq_le_ndaLyapunov ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b)
          (convex_polyhedron A b) θ₀ hθStar (S n)
        rw [← hθ_eq n] at hle; change (1 / 2 : ℝ) * ‖θ n - θStar‖ ^ 2 ≤ R n at hle; linarith)
        (by simpa only [mul_zero] using hR_lim.const_mul 2)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
  obtain ⟨lam, hlam, hstat⟩ := hReg.strict_comp_theta
  let δ (n : ℕ) := (bC (n + 1))⁻¹
  let v (n : ℕ) := δ n • S (n + 1) - gradient f θStar
  have hb_top : Tendsto (fun n ↦ bC (n + 1)) atTop atTop :=
    (tendsto_ndaStepClock_atTop hα hγ₂).comp (tendsto_add_atTop_nat 1)
  have hsqrt_inv : Tendsto (fun n ↦ (√(bC (n + 1)))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hb_top).inv_tendsto_atTop
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hv_eq (n : ℕ) : v n =
        (√(bC (n + 1)))⁻¹ • ((√(bC (n + 1)))⁻¹ • M_sum n) + (bC (n + 1))⁻¹ • E_sum n := by
      have hbp := hb_pos n
      dsimp only [v, δ]; rw [hS_split n, smul_add, smul_add, inv_smul_smul₀ hbp.ne',
        add_sub_cancel_right, smul_smul, ← mul_inv, Real.mul_self_sqrt hbp.le]
    have hE_lim : Tendsto (fun n ↦ (bC (n + 1))⁻¹ • E_sum n) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
        (g := fun n ↦ √(max C_bd 0) * (√(bC (n + 1)))⁻¹)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa only [mul_zero] using hsqrt_inv.const_mul _))
      have hbp := hb_pos n
      have h2 := Real.sqrt_le_sqrt ((hE_bd n).trans
        (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) hbp.le))
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (le_max_right C_bd 0)] at h2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbp.le)]
      refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hbp.le)).trans_eq ?_
      change (bC (n + 1))⁻¹ * (√(max C_bd 0) * √(bC (n + 1))) = √(max C_bd 0) * (√(bC (n + 1)))⁻¹
      have hsq_ne : √(bC (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
      nth_rw 1 [← Real.mul_self_sqrt hbp.le]; rw [mul_inv_rev]
      calc (√(bC (n + 1)))⁻¹ * (√(bC (n + 1)))⁻¹ * (√(max C_bd 0) * √(bC (n + 1)))
        _ = √(max C_bd 0) * (√(bC (n + 1)))⁻¹ * ((√(bC (n + 1)))⁻¹ * √(bC (n + 1))) := by ring
        _ = √(max C_bd 0) * (√(bC (n + 1)))⁻¹ := by rw [inv_mul_cancel₀ hsq_ne, mul_one]
    refine Tendsto.congr (fun n ↦ (hv_eq n).symm) ?_
    simpa only [smul_zero, add_zero] using (hsqrt_inv.smul hM_lim).add hE_lim
  have ha_mv (w : EucV s) (j : ↥(activeFinset A b θStar)) :
      (activeMatrix A b θStar *ᵥ w.ofLp) j = (A *ᵥ w.ofLp) j.1 := by
    simp [Matrix.mulVec, dotProduct]
  have hi_mv (w : EucV s) (j : ↥(inactiveFinset A b θStar)) :
      (inactiveMatrix A b θStar *ᵥ w.ofLp) j = (A *ᵥ w.ofLp) j.1 := by
    simp [Matrix.mulVec, dotProduct]
  have hx_opt (n : ℕ) (z : EucV s)
      (hz_a : ∀ j : ↥(activeFinset A b θStar), (activeMatrix A b θStar *ᵥ z.ofLp) j ≤ b j.1)
      (hz_i : ∀ j : ↥(inactiveFinset A b θStar), (inactiveMatrix A b θStar *ᵥ z.ofLp) j ≤ b j.1) :
      ⟪gradient f θStar, θ (n + 1)⟫ + ⟪v n, θ (n + 1)⟫ + (δ n / 2) * ‖θ (n + 1) - θ₀‖ ^ 2 ≤
        ⟪gradient f θStar, z⟫ + ⟪v n, z⟫ + (δ n / 2) * ‖z - θ₀‖ ^ 2 := by
    have hz_mem : z ∈ polyhedron A b := mem_polyhedron_iff.mpr fun j ↦ by
      rcases eq_or_lt_of_le (mem_polyhedron_iff.mp hθStar j) with h | h
      · exact (ha_mv z ⟨j, mem_activeFinset_iff.mpr h⟩).symm.trans_le
          (hz_a ⟨j, mem_activeFinset_iff.mpr h⟩)
      · exact (hi_mv z ⟨j, mem_inactiveFinset_iff.mpr h⟩).symm.trans_le
          (hz_i ⟨j, mem_inactiveFinset_iff.mpr h⟩)
    have hmin := isMinOn_ndaProxObj_ndaStep ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b)
      (convex_polyhedron A b) θ₀ (S (n + 1)) hz_mem
    simp only [ndaProxObj_apply] at hmin; rw [← hθ_eq (n + 1)] at hmin
    have hLHS (y : EucV s) :
        (bC (n + 1))⁻¹ * (⟪S (n + 1), y⟫ + (1 / 2 : ℝ) * ‖y - θ₀‖ ^ 2) =
          ⟪gradient f θStar, y⟫ + ⟪v n, y⟫ + (δ n / 2) * ‖y - θ₀‖ ^ 2 := by
      have hv_add : gradient f θStar + v n = (bC (n + 1))⁻¹ • S (n + 1) := by
        dsimp only [v, δ]; abel
      rw [mul_add, ← real_inner_smul_left, ← hv_add, inner_add_left]; ring
    have hmin' := mul_le_mul_of_nonneg_left hmin (inv_pos.mpr (hb_pos n)).le
    rwa [hLHS (θ (n + 1)), hLHS z] at hmin'
  obtain ⟨N, hN⟩ := duchi_active_constraint_identification
    (fun j ↦ (ha_mv θStar j).trans (mem_activeFinset_iff.mp j.2))
    (fun j ↦ (hi_mv θStar j).trans_lt (mem_inactiveFinset_iff.mp j.2)) hlam
    (neg_eq_iff_eq_neg.mp hstat) (fun n ↦ inv_pos.mpr (hb_pos n))
    (fun n ↦ ⟨fun j ↦ (ha_mv _ j).trans_le (mem_polyhedron_iff.mp (hθ_mem (n + 1)) j.1),
      fun j ↦ (hi_mv _ j).trans_le (mem_polyhedron_iff.mp (hθ_mem (n + 1)) j.1)⟩)
    hx_opt hb_top.inv_tendsto_atTop hv_lim (hθ_lim.comp (tendsto_add_atTop_nat 1))
  refine ⟨hθ_lim, N + 1, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN (n - 1) (by omega); rw [show n - 1 + 1 = n by omega] at h1 h2
  exact activeFinset_eq_of_active_inactive hθStar
    (fun j hj ↦ (ha_mv (θ n) ⟨j, hj⟩).symm.trans (h1 ⟨j, hj⟩))
    (fun j hj ↦ (hi_mv (θ n) ⟨j, hj⟩).symm.trans_lt (h2 ⟨j, hj⟩))

/-- **Lemma B.1 (`arXiv:2504.03560`)**: almost-sure summability, martingale noise SLLN, gradient
error growth bound, iterate convergence, and finite-time active-set identification for a general
adapted sequence `μ_seq ⊆ ℳ`. -/
theorem lemma_as_conv_theta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b)
    {θ_seq : ℕ → Ω → EucV s} {μ_seq : ℕ → Ω → EucV m} {X_IS X_nom : ℕ → Ω → EucV r}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hconv : ConvexOn ℝ (polyhedron A b) f)
    (hgrad : ∀ θ ∈ polyhedron A b, HasGradientAt f (gradient f θ) θ)
    (hθStar : θStar ∈ polyhedron A b) (hbdd : IsBounded (polyhedron A b))
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS μ_seq X_IS X_nom)
    (hμ_mem : ∀ k ω, μ_seq k ω ∈ polyhedron C d)
    (hθ_sm : ∀ n, StronglyMeasurable[ℱ n] (θ_seq n))
    (hθ_zero : ∀ ω, θ_seq 0 ω = θ₀)
    (hθ_succ : ∀ n ω, θ_seq (n + 1) ω = ndaStep (polyhedron A b) θ₀
      (∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω))) :
    (∀ᵐ ω ∂P, Summable fun n ↦ ndaStepSize α γ (n + 1) * ‖θ_seq n ω - θStar‖ ^ 2) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω) -
          gradient f (θ_seq k ω))) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ C_bd : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range (n + 1),
        ndaStepSize α γ (k + 1) • (gradient f (θ_seq k ω) - gradient f θStar)‖ ^ 2 ≤
          C_bd * ndaStepClock α γ (n + 1)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_seq n ω) atTop (𝓝 θStar)) ∧
    (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      activeFinset A b (θ_seq n ω) = activeFinset A b θStar ∧
        inactiveFinset A b (θ_seq n ω) = inactiveFinset A b θStar) := by
  have hθ_eq (n : ℕ) (ω : Ω) : θ_seq n ω = ndaStep (polyhedron A b) θ₀
      (∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) •
        paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω)) := by
    cases n <;> simp [hθ_zero, hθ_succ, ndaStep_zero_of_mem (isClosed_polyhedron A b)
      (convex_polyhedron A b) hθ₀]
  have hθ_mem (n : ℕ) (ω : Ω) : θ_seq n ω ∈ polyhedron A b := by
    rw [hθ_eq n ω]
    exact ndaStep_mem ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b) (convex_polyhedron A b) θ₀ _
  let G_seq (k : ℕ) (ω : Ω) := paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω)
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • G_seq k ω
  have hΦG := measurable_paramISStochGrad_uncurry (s := s) (r := r) (m := m) hG_meas hℓ_meas
  have hG_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (G_seq k) :=
    (hΦG.comp ((((hθ_sm k).mono (ℱ.mono k.le_succ)).measurable.prodMk
      ((hAdapt.stronglyMeasurable_μ k).mono (ℱ.mono k.le_succ)).measurable).prodMk
      (hAdapt.stronglyMeasurable_X_IS k).measurable)).stronglyMeasurable
  have hcond (k : ℕ) := condExp_and_second_moment_paramISStochGrad hF hIS hG_meas hℓ_meas hmean
    hAdapt k (hθ_sm k) (hθ_mem k) (hμ_mem k)
  obtain ⟨c₁, hc₁_pos, hc₁_f, _⟩ := hReg.strong_convex
  have hi_L : (∀ᵐ ω ∂P, Summable fun n ↦ ndaStepSize α γ (n + 1) * ‖θ_seq n ω - θStar‖ ^ 2) ∧
      ∀ᵐ ω ∂P, ∃ r₀ ≥ 0, Tendsto (fun n ↦ ndaLyapunov θ₀ θStar (S n ω) (θ_seq n ω))
        atTop (𝓝 r₀) := by
    let R (n : ℕ) (ω : Ω) := ndaLyapunov θ₀ θStar (S n ω) (θ_seq n ω)
    let B_proc (n : ℕ) (_ : Ω) := (1 / 2 : ℝ) * (ndaStepSize α γ (n + 1) ^ 2 * G_M ^ 2)
    let C_proc (n : ℕ) (ω : Ω) :=
      ndaStepSize α γ (n + 1) * ⟪gradient f (θ_seq n ω), θ_seq n ω - θStar⟫
    have hS_sm (n : ℕ) : StronglyMeasurable[ℱ n] (S n) := by
      rw [show S n = ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • G_seq k by ext ω; simp [S]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        ((hG_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).const_smul _
    have hR_adp : StronglyAdapted ℱ R := fun n ↦
      (((hS_sm n).add ((hθ_sm n).sub stronglyMeasurable_const)).inner
        (stronglyMeasurable_const.sub (hθ_sm n))).add
        ((((hθ_sm n).sub stronglyMeasurable_const).norm.pow 2).const_mul (1 / 2 : ℝ))
    have hC_adp : StronglyAdapted ℱ C_proc := fun n ↦
      (((TauCeti.measurable_gradient f).comp (hθ_sm n).measurable).stronglyMeasurable.inner
        ((hθ_sm n).sub stronglyMeasurable_const)).const_mul (ndaStepSize α γ (n + 1))
    obtain ⟨D0, hD0⟩ := hbdd.exists_norm_le
    let D : ℝ := max D0 0
    have hD (θ : EucV s) (hθ : θ ∈ polyhedron A b) : ‖θ‖ ≤ D := (hD0 θ hθ).trans (le_max_left _ _)
    have hS_int (n : ℕ) : Integrable (S n) P := by
      change Integrable (fun ω ↦ ∑ k ∈ Finset.range n, (ndaStepSize α γ (k + 1) • G_seq k) ω) P
      exact integrable_finsetSum _ fun k _ ↦ (hcond k).1.smul _
    have hR_pt (n : ℕ) (ω : Ω) : 0 ≤ R n ω := by
      dsimp only [R]; rw [hθ_eq n ω]
      exact ndaLyapunov_nonneg ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b) (convex_polyhedron A b)
        θ₀ hθStar (S n ω)
    have hR_int (n : ℕ) : Integrable (R n) P := by
      refine (((hS_int n).norm.add (integrable_const (2 * D))).mul_const (2 * D) |>.add
        (integrable_const ((1 / 2 : ℝ) * (2 * D) ^ 2))).mono'
        ((hR_adp n).mono (ℱ.le n)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      have h1 : ‖θ_seq n ω - θ₀‖ ≤ 2 * D :=
        (norm_sub_le _ _).trans (by linarith [hD _ (hθ_mem n ω), hD _ hθ₀])
      have h2 : ‖θStar - θ_seq n ω‖ ≤ 2 * D :=
        (norm_sub_le _ _).trans (by linarith [hD _ hθStar, hD _ (hθ_mem n ω)])
      rw [Real.norm_of_nonneg (hR_pt n ω)]; dsimp only [R]; rw [ndaLyapunov_apply]
      have hin := (real_inner_le_norm (S n ω + (θ_seq n ω - θ₀)) (θStar - θ_seq n ω)).trans
        (mul_le_mul ((norm_add_le _ _).trans (add_le_add le_rfl h1)) h2 (norm_nonneg _)
          (by positivity))
      have hsq : (1 / 2 : ℝ) * ‖θ_seq n ω - θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * (2 * D) ^ 2 := by
        rw [norm_sub_rev]; gcongr
      change _ ≤ (‖S n ω‖ + 2 * D) * (2 * D) + (1 / 2 : ℝ) * (2 * D) ^ 2; linarith
    have hC_lb (n : ℕ) (ω : Ω) :
        ndaStepSize α γ (n + 1) * (c₁ * ‖θ_seq n ω - θStar‖ ^ 2) ≤ C_proc n ω :=
      mul_le_mul_of_nonneg_left ((hc₁_f _ (hθ_mem n ω)).trans
        (subgradient_le_of_convexOn_hasGradientAt hconv (hθ_mem n ω) hθStar
          (hgrad _ (hθ_mem n ω)))) (ndaStepSize_nonneg hα.le γ (n + 1))
    have hC_nn (n : ℕ) : 0 ≤ᵐ[P] C_proc n := Eventually.of_forall fun ω ↦ (mul_nonneg
      (ndaStepSize_nonneg hα.le γ (n + 1)) (mul_nonneg hc₁_pos.le (sq_nonneg _))).trans
        (hC_lb n ω)
    have hrec (n : ℕ) :
        P[R (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + 0) * R n ω + B_proc n ω - C_proc n ω := by
      let a₁ := ndaStepSize α γ (n + 1)
      let a₂ := (1 / 2 : ℝ) * a₁ ^ 2
      let I_inn (ω : Ω) := ⟪G_seq n ω, θ_seq n ω - θStar⟫
      have hinn_int : Integrable I_inn P := by
        refine ((hcond n).1.norm.const_mul (2 * D)).mono' ((((hG_sm n).mono
          (ℱ.le (n + 1))).inner (((hθ_sm n).mono (ℱ.le n)).sub
            stronglyMeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
        have h3 : ‖θ_seq n ω - θStar‖ ≤ 2 * D :=
          (norm_sub_le (θ_seq n ω) θStar).trans (by linarith [hD _ (hθ_mem n ω), hD _ hθStar])
        change ‖I_inn ω‖ ≤ (2 * D) * ‖G_seq n ω‖
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left h3 (norm_nonneg (G_seq n ω))).trans_eq (mul_comm _ _))
      have hpt (ω : Ω) : R (n + 1) ω ≤ (R n - a₁ • I_inn + a₂ • fun ω ↦ ‖G_seq n ω‖ ^ 2) ω := by
        dsimp only [R, I_inn, a₁, a₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hθ_eq (n + 1) ω, hθ_eq n ω]
        exact (ndaLyapunov_step_le ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b) (convex_polyhedron A b)
          θ₀ θStar (fun k ↦ ndaStepSize α γ (k + 1)) (fun k ↦ G_seq k ω) n).trans_eq (by ring)
      have hce_le := condExp_mono (m := ℱ n) (hR_int (n + 1))
        (((hR_int n).sub (hinn_int.smul a₁)).add ((hcond n).2.2.1.smul a₂))
        (Eventually.of_forall hpt)
      have hbil := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) (μ := P) (m := ℱ n)
        ((hθ_sm n).sub stronglyMeasurable_const) hinn_int (hcond n).1
      filter_upwards [hce_le, condExp_add ((hR_int n).sub (hinn_int.smul a₁))
          ((hcond n).2.2.1.smul a₂) (ℱ n), condExp_sub (hR_int n) (hinn_int.smul a₁) (ℱ n),
        (condExp_of_stronglyMeasurable (ℱ.le n) (hR_adp n) (hR_int n)).eventuallyEq,
        condExp_smul a₁ I_inn (ℱ n), hbil, (hcond n).2.1,
        condExp_smul a₂ (fun ω ↦ ‖G_seq n ω‖ ^ 2) (ℱ n), (hcond n).2.2.2]
        with ω hl ha hs hR0 hs₁ hb hg hs₂ h2
      change P[I_inn | ℱ n] ω = ⟪P[G_seq n | ℱ n] ω, θ_seq n ω - θStar⟫ at hb
      change P[G_seq n | ℱ n] ω = gradient f (θ_seq n ω) at hg
      change P[fun ω ↦ ‖G_seq n ω‖ ^ 2 | ℱ n] ω ≤ G_M ^ 2 at h2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl ha hs hs₁ hs₂
      rw [ha, hs, hR0, hs₁, hb, hg, hs₂] at hl
      dsimp only [B_proc, C_proc, a₁, a₂] at hl ⊢
      nlinarith [sq_nonneg (ndaStepSize α γ (n + 1))]
    have hrs := robbins_siegmund_ae_tendsto (A := fun _ _ ↦ 0) (B := B_proc) (C := C_proc)
      hR_adp (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const) hC_adp hR_int
      (fun n ↦ Eventually.of_forall (hR_pt n)) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun n ↦ Eventually.of_forall fun ω ↦ by dsimp only [B_proc]; positivity) hC_nn hrec
    have hB_sum : Summable (fun n ↦ (1 / 2 : ℝ) * (ndaStepSize α γ (n + 1) ^ 2 * G_M ^ 2)) :=
      ((summable_ndaStepSize_succ_sq α hγ₁).mul_right (G_M ^ 2)).mul_left (1 / 2 : ℝ)
    refine ⟨hrs.mono fun ω hω ↦ Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (ndaStepSize_nonneg hα.le γ (n + 1)) (sq_nonneg _)) (fun n ↦
        (mul_le_mul_of_nonneg_left (hC_lb n ω) (inv_nonneg.mpr hc₁_pos.le)).trans_eq'
          (by field_simp [hc₁_pos.ne'])) ((hω summable_zero hB_sum).1.mul_left c₁⁻¹),
      hrs.mono fun ω hω ↦ (hω summable_zero hB_sum).2⟩
  have hii : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (G_seq k ω - gradient f (θ_seq k ω))) atTop (𝓝 0) := by
    let d_md (k : ℕ) (ω : Ω) := G_seq k ω - gradient f (θ_seq k ω)
    have hg_sm (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ gradient f (θ_seq k ω)) :=
      ((TauCeti.measurable_gradient f).comp (hθ_sm k).measurable).stronglyMeasurable
    have hg_L2 (k : ℕ) : MemLp (fun ω ↦ gradient f (θ_seq k ω)) 2 P :=
      MemLp.of_bound ((hg_sm k).mono (ℱ.le k)).aestronglyMeasurable G_M
        (Eventually.of_forall fun ω ↦
          norm_gradient_le_of_assumptionIS hF hIS hG_meas hmean (hθ_mem k ω))
    have hd_L2 (k : ℕ) : MemLp (d_md k) 2 P :=
      ((memLp_two_iff_integrable_sq_norm
        ((hG_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (hcond k).2.2.1).sub (hg_L2 k)
    have hd_md : MeasureTheory.IsMartingaleDifference d_md ℱ P := by
      refine MeasureTheory.isMartingaleDifference_iff.mpr ⟨fun k ↦ (hG_sm k).sub
        ((hg_sm k).mono (ℱ.mono k.le_succ)), fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩
      change P[G_seq k - fun ω ↦ gradient f (θ_seq k ω) | ℱ k] =ᵐ[P] 0
      filter_upwards [condExp_sub (hcond k).1 ((hg_L2 k).integrable one_le_two) (ℱ k),
        (hcond k).2.1, (condExp_of_stronglyMeasurable (ℱ.le k) (hg_sm k)
          ((hg_L2 k).integrable one_le_two)).eventuallyEq] with ω hs h1 h2
      simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h2 ⊢; rw [hs, h1, h2, sub_self]
    have hd_bd (k : ℕ) : P[fun ω ↦ ‖d_md k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ 4 * G_M ^ 2 := by
      have hpt (ω : Ω) :
          ‖d_md k ω‖ ^ 2 ≤ ((2 : ℝ) • fun ω' ↦ ‖G_seq k ω'‖ ^ 2) ω + 2 * G_M ^ 2 := by
        have hg_bd := norm_gradient_le_of_assumptionIS hF hIS hG_meas hmean (hθ_mem k ω)
        have htri := norm_sub_le (G_seq k ω) (gradient f (θ_seq k ω))
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [norm_nonneg (d_md k ω), norm_nonneg (G_seq k ω),
          norm_nonneg (gradient f (θ_seq k ω)),
          sq_nonneg (‖G_seq k ω‖ - ‖gradient f (θ_seq k ω)‖), hIS.nonneg_G_M]
      have h2_int : Integrable ((2 : ℝ) • fun ω ↦ ‖G_seq k ω‖ ^ 2) P := (hcond k).2.2.1.smul _
      filter_upwards [condExp_mono (m := ℱ k) (hd_L2 k).norm.integrable_sq
          (h2_int.add (integrable_const _)) (Eventually.of_forall hpt),
        condExp_add h2_int (integrable_const (2 * G_M ^ 2)) (ℱ k),
        condExp_smul (2 : ℝ) (fun ω ↦ ‖G_seq k ω‖ ^ 2) (ℱ k), (hcond k).2.2.2]
        with ω hl ha hs h2
      dsimp only [G_seq] at hl ha hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condExp_const (ℱ.le k)] at hl ha hs
      linarith
    exact ae_tendsto_inv_sqrt_ndaStepClock_martingale_zero hd_md hd_L2 hd_bd hα hγ₁ hγ₂
  have hiii : ∀ᵐ ω ∂P, ∃ C_bd : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range (n + 1),
        ndaStepSize α γ (k + 1) • (gradient f (θ_seq k ω) - gradient f θStar)‖ ^ 2 ≤
          C_bd * ndaStepClock α γ (n + 1) := hi_L.1.mono fun ω hsum ↦ by
    obtain ⟨c₂_raw, hc₂_f, _⟩ := hReg.lipschitz_grad
    let c₂ : ℝ := max c₂_raw 0
    refine ⟨c₂ ^ 2 * ∑' k, ndaStepSize α γ (k + 1) * ‖θ_seq k ω - θStar‖ ^ 2, fun n ↦ ?_⟩
    have ha_nn (k : ℕ) : 0 ≤ ndaStepSize α γ (k + 1) := ndaStepSize_nonneg hα.le γ (k + 1)
    have h1 : ‖∑ k ∈ Finset.range (n + 1),
        ndaStepSize α γ (k + 1) • (gradient f (θ_seq k ω) - gradient f θStar)‖ ≤
        ∑ k ∈ Finset.range (n + 1), √(ndaStepSize α γ (k + 1)) *
          (√(ndaStepSize α γ (k + 1)) * (c₂ * ‖θ_seq k ω - θStar‖)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (ha_nn k)]
      have hlip := (hc₂_f _ (hθ_mem k ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left c₂_raw 0) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_left hlip (ha_nn k)).trans_eq ?_
      dsimp only [c₂]; conv_rhs => rw [← mul_assoc, Real.mul_self_sqrt (ha_nn k)]
    have hleft : (∑ k ∈ Finset.range (n + 1), √(ndaStepSize α γ (k + 1)) ^ 2) =
        ndaStepClock α γ (n + 1) := by
      rw [ndaStepClock_def]; exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (ha_nn k)
    have hright : (∑ k ∈ Finset.range (n + 1),
        (√(ndaStepSize α γ (k + 1)) * (c₂ * ‖θ_seq k ω - θStar‖)) ^ 2) ≤
        c₂ ^ 2 * ∑' k, ndaStepSize α γ (k + 1) * ‖θ_seq k ω - θStar‖ ^ 2 := by
      rw [show (∑ k ∈ Finset.range (n + 1),
          (√(ndaStepSize α γ (k + 1)) * (c₂ * ‖θ_seq k ω - θStar‖)) ^ 2) = c₂ ^ 2 *
          ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) * ‖θ_seq k ω - θStar‖ ^ 2 from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (ha_nn k)]; ring]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦
        mul_nonneg (ha_nn k) (sq_nonneg _)) (sq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
      (fun k ↦ √(ndaStepSize α γ (k + 1)))
      (fun k ↦ √(ndaStepSize α γ (k + 1)) * (c₂ * ‖θ_seq k ω - θStar‖))
    linarith [(pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs, mul_le_mul hleft.le hright
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (ndaStepClock_succ_pos hα γ n).le]
  have hopt : ∀ θ ∈ polyhedron A b, 0 ≤ ⟪gradient f θStar, θ - θStar⟫ :=
    (isMinOn_polyhedron_iff_inner_gradient_nonneg hconv (hgrad θStar hθStar).differentiableAt
      hθStar).mp fun θ hθ ↦ le_of_sub_nonneg ((mul_nonneg hc₁_pos.le (sq_nonneg _)).trans
        (hc₁_f θ hθ))
  have hiv_v : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_seq n ω) atTop (𝓝 θStar) ∧
      ∃ N : ℕ, ∀ n ≥ N, activeFinset A b (θ_seq n ω) = activeFinset A b θStar ∧
        inactiveFinset A b (θ_seq n ω) = inactiveFinset A b θStar := by
    filter_upwards [hi_L.1, hi_L.2, hii, hiii] with ω hsum ⟨_, _, hR_lim⟩ hM_lim ⟨_, hE_bd⟩
    exact lemma_as_conv_theta_det hθ₀ hθStar hReg hopt hα hγ₁ hγ₂ (fun n ↦ hθ_mem n ω)
      (fun n ↦ hθ_eq n ω) hsum hR_lim hM_lim hE_bd
  exact ⟨hi_L.1, hii, hiii, hiv_v.mono fun _ h ↦ h.1, hiv_v.mono fun _ h ↦ h.2⟩

/-- Specialization of `lemma_as_conv_theta` (Lemma B.1) to `coupledNDATheta`. -/
theorem coupledNDATheta_lemma_as_conv_theta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hconv : ConvexOn ℝ (polyhedron A b) f)
    (hgrad : ∀ θ ∈ polyhedron A b, HasGradientAt f (gradient f θ) θ)
    (hθStar : θStar ∈ polyhedron A b) (hbdd : IsBounded (polyhedron A b))
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    (∀ᵐ ω ∂P, Summable fun n ↦ ndaStepSize α γ (n + 1) * ‖θ_seq n ω - θStar‖ ^ 2) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        (G_seq k ω - gradient f (θ_seq k ω))) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ C_bd : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range (n + 1),
        ndaStepSize α γ (k + 1) • (gradient f (θ_seq k ω) - gradient f θStar)‖ ^ 2 ≤
          C_bd * ndaStepClock α γ (n + 1)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_seq n ω) atTop (𝓝 θStar)) ∧
    (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      activeFinset A b (θ_seq n ω) = activeFinset A b θStar ∧
        inactiveFinset A b (θ_seq n ω) = inactiveFinset A b θStar) := by
  dsimp only; let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  have hθ_sm (n) := (stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ n).1
  have hθ_succ (n ω) : coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (n + 1) ω =
      ndaStep (polyhedron A b) θ₀ (∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
        paramISStochGrad G ℓ (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
          (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_IS k ω)) := by
    rw [coupledNDATheta_succ]; simp only [coupledGSeq_apply, α_seq]
  have hres := lemma_as_conv_theta hα hγ₁ hγ₂ hθ₀ hF hIS hReg hconv hgrad hθStar hbdd
    hG_meas hℓ_meas hmean hAdapt (coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀)
    hθ_sm (coupledNDATheta_zero A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) hθ_succ
  dsimp only [α_seq] at hres; simpa only [← coupledGSeq_apply] using hres

end LemmaB1

end Papers.arxiv_2504_03560
