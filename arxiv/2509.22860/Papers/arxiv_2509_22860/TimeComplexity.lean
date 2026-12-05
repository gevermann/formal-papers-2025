module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.FixedTimeSchedule
public import Papers.arxiv_2509_22860.HeterogeneousModel
public import Papers.arxiv_2509_22860.IterationComplexity
public import Papers.arxiv_2509_22860.UniversalSchedule

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall-Clock Time Complexity and Joint Non-Vacuity

Proves the wall-clock time complexity optimality theorems for Ringleader ASGD under the fixed
computation time model (Theorem 5.5) and the universal arbitrarily varying computation time model
(Theorem B.1), together with a joint non-vacuity instantiation on the non-degenerate two-worker
heterogeneous stochastic quadratic model (`HeterogeneousModel`) under standard Lean axioms.

## Main declarations

- **Iteration wall-clock timestamps & initial-gradient bound**:
  `Papers.arxiv_2509_22860.iterTime`,
  `Papers.arxiv_2509_22860.iterTime_def`,
  `Papers.arxiv_2509_22860.iterTime_zero`,
  `Papers.arxiv_2509_22860.iterTime_succ`,
  `Papers.arxiv_2509_22860.iterTime_nonneg`,
  `Papers.arxiv_2509_22860.monotone_iterTime`,
  `Papers.arxiv_2509_22860.iterTime_le_round_end`,
  `Papers.arxiv_2509_22860.norm_grad_sq_le_two_mul_suboptimalityGap`.
- **Fixed-time optimality (Theorem 5.5)**:
  `Papers.arxiv_2509_22860.ringleader_fixedTime_ergodic_complexity`,
  `Papers.arxiv_2509_22860.ringleader_fixedTime_complexity`,
  `Papers.arxiv_2509_22860.ringleader_fixedTime_complexity_of_monotone`.
- **Universal-time optimality (Theorem B.1)**:
  `Papers.arxiv_2509_22860.ringleader_universalTime_ergodic_complexity`,
  `Papers.arxiv_2509_22860.ringleader_universalTime_complexity`.
- **Joint intended-domain non-vacuity**:
  `Papers.arxiv_2509_22860.gradient_globalObj_heterogeneousQuadLoss_zero_norm_sq`,
  `Papers.arxiv_2509_22860.not_isEpsStationary_heterogeneousQuadLoss_zero`,
  `Papers.arxiv_2509_22860.joint_nonvacuity_heterogeneousModel`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 5.2, Theorem `thm:time_complexity`, and
  Appendix B.3 (`sec:arbitrary_time`), universal-computation-model optimality theorem.

## Formalization Notes

Theorem `thm:time_complexity` preserves its `O(L * Δ / ε * (τ_max + τ_avg * σ^2 / (n * ε)))`
optimal time complexity via the corrected sharp harmonic-batch constant `1 / 3` from
`fixedTime_infHarmonicBatch_ge` (yielding explicit leading constant `240`) rather than `1 / 2` from
Lemma `lemma:time_for_n_iter`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Wall-Clock Iteration Timestamps and Smooth Lower-Bound Gradient Estimate -/

section TimestampsAndInitialBound

/-- Wall-clock timestamp at which global iterate `x^k` is produced by Ringleader ASGD under worker
clock family `compTime`: `0` at initialization (`k = 0`) and `clockEventTime (stepEvent (k - 1))`
for each update `k ≥ 1`. -/
def iterTime {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else clockEventTime hn compTime hclock
    (stepEvent (clockArrival hn compTime hclock) sMin (k - 1))

theorem iterTime_def {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) (k : ℕ) :
    iterTime hn compTime hclock sMin k =
      if k = 0 then 0
      else clockEventTime hn compTime hclock
        (stepEvent (clockArrival hn compTime hclock) sMin (k - 1)) := by
  rfl

@[simp]
theorem iterTime_zero {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) :
    iterTime hn compTime hclock sMin 0 = 0 := by
  simp [iterTime_def]

@[simp]
theorem iterTime_succ {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) (k : ℕ) :
    iterTime hn compTime hclock sMin (k + 1) =
      clockEventTime hn compTime hclock
        (stepEvent (clockArrival hn compTime hclock) sMin k) := by
  simp [iterTime_def]

/-- Every iteration timestamp `iterTime` is nonnegative. -/
theorem iterTime_nonneg {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) (k : ℕ) :
    0 ≤ iterTime hn compTime hclock sMin k := by
  cases k with
  | zero => simp
  | succ k => rw [iterTime_succ]; exact (clockEventTime_pos hn hclock _).le

/-- Iteration timestamps are monotone nondecreasing in the global update index `k`. -/
theorem monotone_iterTime {n : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) :
    Monotone (iterTime hn compTime hclock sMin) := by
  intro k₁ k₂ hle
  cases k₁ with
  | zero => rw [iterTime_zero]; exact iterTime_nonneg hn compTime hclock sMin k₂
  | succ k₁ =>
    have hk₂ : 1 ≤ k₂ := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    rw [iterTime_succ, iterTime_succ]
    have hfair := isFairArrival_clockArrival hn hclock
    exact monotone_clockEventTime hn hclock
      ((strictMono_stepEvent hn hfair sMin).monotone (by omega))

/-- Every iterate `k < R * n` (`1 ≤ R`) is produced no later than the completion timestamp of
round `R - 1` (`stepEvent (R * n - 1)`). -/
theorem iterTime_le_round_end {n R k : ℕ} (hn : 0 < n) (compTime : Fin n → ℕ → ℝ)
    (hclock : IsWorkerClock compTime) (sMin : ℝ) (hk : k < R * n) :
    iterTime hn compTime hclock sMin k ≤
      clockEventTime hn compTime hclock
        (stepEvent (clockArrival hn compTime hclock) sMin (R * n - 1)) := by
  cases k with
  | zero => rw [iterTime_zero]; exact (clockEventTime_pos hn hclock _).le
  | succ m =>
    rw [iterTime_succ]
    have hfair := isFairArrival_clockArrival hn hclock
    exact monotone_clockEventTime hn hclock
      ((strictMono_stepEvent hn hfair sMin).monotone (by omega))

/-- Smoothness lower-bound inequality: for any `L`-smooth function `f` bounded below by `f^*`,
`‖∇f(x₀)‖^2 ≤ 2 * L * (f(x₀) - f^*)`. -/
theorem norm_grad_sq_le_two_mul_suboptimalityGap {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L fStar : ℝ} (hL : 0 < L)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hlow : HasLowerBound fStar f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x₀‖ ^ 2 ≤ 2 * L * suboptimalityGap f fStar x₀ := by
  set y : EuclideanSpace ℝ (Fin d) := x₀ - L⁻¹ • gradient f x₀
  have hquad := hLip.apply_le_add_inner_add_div_norm_sq x₀ y
  have hsub : y - x₀ = -(L⁻¹ • gradient f x₀) := by dsimp only [y]; abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow] at hquad
  have hlow_y : fStar ≤ f y := hasLowerBound_iff.1 hlow y
  have hquad' : fStar ≤ f x₀ - (2 * L)⁻¹ * ‖gradient f x₀‖ ^ 2 := by
    have hrew : -L⁻¹ * ‖gradient f x₀‖ ^ 2 + L / 2 * ((L⁻¹) ^ 2 * ‖gradient f x₀‖ ^ 2) =
        -(2 * L)⁻¹ * ‖gradient f x₀‖ ^ 2 := by
      field_simp [hL.ne']; ring
    linarith
  have hle : (2 * L)⁻¹ * ‖gradient f x₀‖ ^ 2 ≤ suboptimalityGap f fStar x₀ := by
    rw [suboptimalityGap_apply]; linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * L)
  have hcancel : 2 * L * ((2 * L)⁻¹ * ‖gradient f x₀‖ ^ 2) = ‖gradient f x₀‖ ^ 2 := by
    field_simp [hL.ne']
  linarith

private theorem isEpsStationary_zero_of_norm_grad_sq_le {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) [∀ i, IsProbabilityMeasure (μ i)]
    (arrival : ℕ → Fin n) (γ sMin ε : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hle : ‖gradient (globalObj loss μ) x₀‖ ^ 2 ≤ ε) :
    IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
      (ringleaderIter loss arrival γ sMin x₀ 0) := by
  rw [isEpsStationary_iff]
  simp_rw [ringleaderIter_zero]
  exact ⟨integrable_const _, by simpa using hle⟩

private theorem suboptimalityGap_nonneg_of_hasLowerBound {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} (hlow : HasLowerBound fStar f)
    (x₀ : EuclideanSpace ℝ (Fin d)) : 0 ≤ suboptimalityGap f fStar x₀ := by
  rw [suboptimalityGap_apply]; exact sub_nonneg.2 (hasLowerBound_iff.1 hlow x₀)

end TimestampsAndInitialBound

/-! ### Wall-Clock Time Complexity under Fixed Compute Times (Theorem 5.5) -/

section FixedTimeComplexity

/-- Ergodic convergence and round wall-clock complexity for Ringleader ASGD under fixed worker
compute times `τ` whenever `1 / 2 ≤ L * Δ / ε` (in particular whenever `x₀` is not already
`ε`-stationary). -/
theorem ringleader_fixedTime_ergodic_complexity {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε : ℝ} {τ : Fin n → ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (hτ : ∀ i : Fin n, 0 < τ i) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgap : 1 / 2 ≤ L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    let γ := ringleaderStepsize n L ε (infHarmonicBatch arrival 1) σ
    ∃ R : ℕ, 0 < R ∧
      ((R * n : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (R * n),
          (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ 1 x₀ k ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) ≤ ε ∧
      clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 (R * n - 1)) ≤
        240 * (L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε *
          (maxComputeTime hn τ + avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
  intro hclock arrival γ
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  have hL_pos : 0 < L := (hasJointSmoothness_iff.1 hsmooth).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmax_pos : 0 < maxComputeTime hn τ := maxComputeTime_pos hn hτ
  have havg_pos : 0 < avgComputeTime τ := avgComputeTime_pos hn hτ
  set Δ := suboptimalityGap (globalObj loss μ) fStar x₀
  have hΔ_nn : 0 ≤ Δ := suboptimalityGap_nonneg_of_hasLowerBound hlow x₀
  set B := infHarmonicBatch arrival 1
  have hB_ge : maxComputeTime hn τ / (3 * avgComputeTime τ) ≤ B :=
    fixedTime_infHarmonicBatch_ge hn hτ
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (one_le_infHarmonicBatch hn hfair 1)
  set M : ℝ := 32 * L * Δ / ε +
    120 * (avgComputeTime τ / maxComputeTime hn τ) * L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)
  have hM_ge : 16 ≤ M := by
    have h1 : 16 ≤ 32 * L * Δ / ε := by
      have hmul : 32 * (1 / 2 : ℝ) ≤ 32 * (L * Δ / ε) :=
        mul_le_mul_of_nonneg_left hgap (by norm_num)
      have heq : 32 * (L * Δ / ε) = 32 * L * Δ / ε := by ring
      linarith
    have h2 : 0 ≤ 120 * (avgComputeTime τ / maxComputeTime hn τ) *
        L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2) := by positivity
    linarith
  set R : ℕ := Nat.ceil M
  have hR_ge16 : 16 ≤ R := by
    exact_mod_cast hM_ge.trans (Nat.le_ceil M)
  have hR_pos : 0 < R := by omega
  have hK_pos : 0 < R * n := Nat.mul_pos hR_pos hn
  have hM_le_R : M ≤ (R : ℝ) := Nat.le_ceil M
  have hR_lt : (R : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hinvB_le : B⁻¹ ≤ 3 * avgComputeTime τ / maxComputeTime hn τ := by
    have hpos : 0 < maxComputeTime hn τ / (3 * avgComputeTime τ) :=
      div_pos hmax_pos (mul_pos (by norm_num) havg_pos)
    simpa [inv_div] using inv_anti₀ hpos hB_ge
  have hK_req : 32 * (n : ℝ) * L * Δ / ε + 40 * L * Δ * σ ^ 2 / (B * ε ^ 2) ≤
      ((R * n : ℕ) : ℝ) := by
    have hterm2 : 40 * L * Δ * σ ^ 2 / (B * ε ^ 2) ≤
        (120 * (avgComputeTime τ / maxComputeTime hn τ) *
          L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * (n : ℝ) := by
      have heq1 : 40 * L * Δ * σ ^ 2 / (B * ε ^ 2) =
          (40 * L * Δ * σ ^ 2 / ε ^ 2) * B⁻¹ := by ring
      have heq2 : (120 * (avgComputeTime τ / maxComputeTime hn τ) *
            L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * (n : ℝ) =
          (40 * L * Δ * σ ^ 2 / ε ^ 2) * (3 * avgComputeTime τ / maxComputeTime hn τ) := by
        field_simp [hn_pos.ne', hmax_pos.ne', hε.ne']; ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hinvB_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hM_le_R hn_pos.le
    have heqM : M * (n : ℝ) = 32 * (n : ℝ) * L * Δ / ε +
        (120 * (avgComputeTime τ / maxComputeTime hn τ) *
          L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * (n : ℝ) := by
      dsimp only [M]; ring
    rw [heqM] at hmul
    push_cast
    linarith
  have hiter := ringleader_iteration_complexity hn hvar hsmooth hlow hfair hε hK_pos hK_req
  have htime : clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 (R * n - 1)) ≤
      2 * (R : ℝ) * maxComputeTime hn τ :=
    fixedTime_rounds_time_le hn hτ le_rfl hR_pos
  have htime_bound : 2 * (R : ℝ) * maxComputeTime hn τ ≤
      240 * (L * Δ / ε * (maxComputeTime hn τ + avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
    have hR_le' : (R : ℝ) ≤ 34 * L * Δ / ε +
        120 * (avgComputeTime τ / maxComputeTime hn τ) * L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2) := by
      have hmul : 2 * (1 / 2 : ℝ) ≤ 2 * (L * Δ / ε) :=
        mul_le_mul_of_nonneg_left hgap (by norm_num)
      have h1_le : (1 : ℝ) ≤ 2 * L * Δ / ε := by
        have heq : 2 * (L * Δ / ε) = 2 * L * Δ / ε := by ring
        linarith
      have h34 : 32 * L * Δ / ε + 2 * L * Δ / ε = 34 * L * Δ / ε := by ring
      dsimp only [M] at hR_lt
      linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR_le' zero_le_two) hmax_pos.le
    have heq_lhs : 2 * (34 * L * Δ / ε + 120 * (avgComputeTime τ / maxComputeTime hn τ) *
          L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * maxComputeTime hn τ =
        68 * (L * Δ / ε * maxComputeTime hn τ) +
          240 * (L * Δ / ε * (avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
      field_simp [hmax_pos.ne', hn_pos.ne', hε.ne']; ring
    have heq_rhs : 240 * (L * Δ / ε * (maxComputeTime hn τ +
          avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) =
        240 * (L * Δ / ε * maxComputeTime hn τ) +
          240 * (L * Δ / ε * (avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by ring
    have hfirst_nn : 0 ≤ L * Δ / ε * maxComputeTime hn τ := by positivity
    rw [heq_lhs] at hmul
    rw [heq_rhs]
    linarith [show 68 * (L * Δ / ε * maxComputeTime hn τ) ≤
      240 * (L * Δ / ε * maxComputeTime hn τ) by nlinarith]
  exact ⟨R, hR_pos, hiter, htime.trans htime_bound⟩

/-- Optimal wall-clock time complexity of Ringleader ASGD under fixed worker computation times
(Theorem 5.5 of `paper.tex`): there exists an `ε`-stationary iterate produced within wall-clock
time at most `240 * (L * Δ / ε * (τ_max + τ_avg * σ^2 / (n * ε)))`. -/
theorem ringleader_fixedTime_complexity {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε : ℝ} {τ : Fin n → ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (hτ : ∀ i : Fin n, 0 < τ i) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    let γ := ringleaderStepsize n L ε (infHarmonicBatch arrival 1) σ
    ∃ k : ℕ,
      IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
          (ringleaderIter loss arrival γ 1 x₀ k) ∧
        iterTime hn (fixedCompTime τ) hclock 1 k ≤
          240 * (L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε *
            (maxComputeTime hn τ + avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
  intro hclock arrival γ
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  have hL_pos : 0 < L := (hasJointSmoothness_iff.1 hsmooth).1
  have hjs : IsJointSmooth L (localObj loss μ) := (hasJointSmoothness_iff.1 hsmooth).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmax_pos : 0 < maxComputeTime hn τ := maxComputeTime_pos hn hτ
  have havg_pos : 0 < avgComputeTime τ := avgComputeTime_pos hn hτ
  have hΔ_nn : 0 ≤ suboptimalityGap (globalObj loss μ) fStar x₀ :=
    suboptimalityGap_nonneg_of_hasLowerBound hlow x₀
  by_cases hstat : ‖gradient (globalObj loss μ) x₀‖ ^ 2 ≤ ε
  · refine ⟨0, isEpsStationary_zero_of_norm_grad_sq_le loss μ arrival γ 1 ε hstat, ?_⟩
    rw [iterTime_zero]
    positivity
  · push Not at hstat
    have hLip : TauCeti.HasLipschitzGrad L (globalObj loss μ) (gradient (globalObj loss μ)) := by
      rw [globalObj_def]; exact hasLipschitzGrad_of_isJointSmooth hn hjs
    have hnorm_le := norm_grad_sq_le_two_mul_suboptimalityGap hL_pos hLip hlow x₀
    have hgap : 1 / 2 ≤ L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε := by
      rw [le_div_iff₀ hε]; linarith
    obtain ⟨R, hR_pos, havg, htime⟩ :=
      ringleader_fixedTime_ergodic_complexity hn hvar hsmooth hlow hτ hε x₀ hgap
    have hk : ∃ k < R * n, IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
        (ringleaderIter loss arrival γ 1 x₀ k) := by
      have hK_pos : 0 < R * n := Nat.mul_pos hR_pos hn
      by_contra hnone
      push Not at hnone
      have hgt : ∀ k ∈ Finset.range (R * n),
          ε < ∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ 1 x₀ k ω)‖ ^ 2
              ∂(sampleMeasure arrival μ) := by
        intro k hk_mem
        have hnot := hnone k (Finset.mem_range.1 hk_mem)
        rw [isEpsStationary_iff] at hnot
        push Not at hnot
        exact hnot (integrable_norm_grad_globalObj_sq hn hvar hjs hfair γ 1 x₀ k)
      have hne : (Finset.range (R * n)).Nonempty := ⟨0, Finset.mem_range.2 hK_pos⟩
      have hsum_gt : ((R * n : ℕ) : ℝ) * ε < ∑ k ∈ Finset.range (R * n),
          (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ 1 x₀ k ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) := by
        have h := Finset.sum_lt_sum_of_nonempty hne hgt
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
      have hK_real : (0 : ℝ) < ((R * n : ℕ) : ℝ) := Nat.cast_pos.2 hK_pos
      have havg_gt := mul_lt_mul_of_pos_left hsum_gt (inv_pos.2 hK_real)
      rw [inv_mul_cancel_left₀ hK_real.ne'] at havg_gt
      linarith
    obtain ⟨k, hk_lt, hk_stat⟩ := hk
    exact ⟨k, hk_stat, (iterTime_le_round_end hn (fixedCompTime τ) hclock 1 hk_lt).trans htime⟩

/-- Fixed-time optimality theorem specialized to workers ordered in nondecreasing computation times
`τ_0 ≤ τ_1 ≤ ... ≤ τ_{n-1}` (`Monotone τ`), matching Theorem 5.5 of `paper.tex` verbatim with
`τ_{n-1}` in place of `maxComputeTime hn τ`. -/
theorem ringleader_fixedTime_complexity_of_monotone {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε : ℝ} {τ : Fin n → ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ)
    (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    let γ := ringleaderStepsize n L ε (infHarmonicBatch arrival 1) σ
    ∃ k : ℕ,
      IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
          (ringleaderIter loss arrival γ 1 x₀ k) ∧
        iterTime hn (fixedCompTime τ) hclock 1 k ≤
          240 * (L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε *
            (τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ +
              avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
  simpa [maxComputeTime_eq_last_of_monotone hn hmono] using
    ringleader_fixedTime_complexity hn hvar hsmooth hlow hτ hε x₀

end FixedTimeComplexity

/-! ### Wall-Clock Time Complexity under Universal Compute Power (Theorem B.1) -/

section UniversalTimeComplexity

/-- Ergodic convergence and `T^K` wall-clock completion bound for Ringleader ASGD under arbitrary
valid time-varying worker compute-power profiles `p` whenever `1 / 2 < L * Δ / ε`
(Theorem B.1, non-stationary regime). -/
theorem ringleader_universalTime_ergodic_complexity {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε : ℝ} {p : Fin n → ℝ → ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (hp : IsComputePower p) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgap : 1 / 2 < L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    let sMin := max 1 (σ ^ 2 / ((n : ℝ) * ε))
    let γ := 1 / (10 * (n : ℝ) * L)
    let K := Nat.ceil (160 * L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε)
    let R := K / 2
    0 < R ∧ 2 * R ≤ K ∧
      ((R * n : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (R * n),
          (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) ≤ ε ∧
      clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (R * n - 1)) ≤
        universalTimeSeq p sMin K := by
  intro hclock arrival sMin γ K R
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  have hL_pos : 0 < L := (hasJointSmoothness_iff.1 hsmooth).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Δ := suboptimalityGap (globalObj loss μ) fStar x₀
  have hΔ_nn : 0 ≤ Δ := suboptimalityGap_nonneg_of_hasLowerBound hlow x₀
  have hK_gt80 : 80 < (K : ℝ) := by
    have hmul : 160 * (1 / 2 : ℝ) < 160 * (L * Δ / ε) :=
      mul_lt_mul_of_pos_left hgap (by norm_num)
    have hlt : 80 < 160 * L * Δ / ε := by
      calc
        (80 : ℝ) = 160 * (1 / 2 : ℝ) := by norm_num
        _ < 160 * (L * Δ / ε) := hmul
        _ = 160 * L * Δ / ε := by ring
    exact hlt.trans_le (Nat.le_ceil _)
  have hK_ge81 : 81 ≤ K := by
    have h : 80 < K := by exact_mod_cast hK_gt80
    omega
  have hR_ge40 : 40 ≤ R := by dsimp only [R]; omega
  have hR_pos : 0 < R := by omega
  have h2R_le_K : 2 * R ≤ K := Nat.mul_div_le K 2
  have hB_pos : 0 < sMin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_le : sMin ≤ infHarmonicBatch arrival sMin :=
    (le_max_right 1 sMin).trans (max_le_infHarmonicBatch hn hfair sMin)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le8 : γ ≤ 1 / (8 * (n : ℝ) * L) := by
    dsimp only [γ]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hn_pos hL_pos])
  have havg_bound := ringleader_avg_grad_sq_le hn hvar hsmooth hlow hfair hB_pos hB_le
    hγ_pos hγ_le8 (Nat.mul_pos hR_pos hn) x₀
  have hK_lt_2R : (K : ℝ) ≤ 2 * (R : ℝ) + 1 := by
    have hdiv : K ≤ 2 * R + 1 := by dsimp only [R]; omega
    exact_mod_cast hdiv
  have h2R_gt : 80 * L * Δ / ε < 2 * (R : ℝ) := by
    have hK_ge : 160 * L * Δ / ε ≤ (K : ℝ) := Nat.le_ceil _
    have h80_gt : (40 : ℝ) < 80 * L * Δ / ε := by
      have hmul : 80 * (1 / 2 : ℝ) < 80 * (L * Δ / ε) :=
        mul_lt_mul_of_pos_left hgap (by norm_num)
      calc
        (40 : ℝ) = 80 * (1 / 2 : ℝ) := by norm_num
        _ < 80 * (L * Δ / ε) := hmul
        _ = 80 * L * Δ / ε := by ring
    have heq160 : 160 * L * Δ / ε = 2 * (80 * L * Δ / ε) := by ring
    linarith
  have hR_gt : 40 * L * Δ / ε < (R : ℝ) := by
    have heq80 : 80 * L * Δ / ε = 2 * (40 * L * Δ / ε) := by ring
    linarith
  have hR_real : (0 : ℝ) < R := Nat.cast_pos.2 hR_pos
  have hopt_term : 2 * Δ / (γ * ((R * n : ℕ) : ℝ)) ≤ ε / 2 := by
    have heq : 2 * Δ / (γ * ((R * n : ℕ) : ℝ)) = 20 * L * Δ / (R : ℝ) := by
      push_cast
      dsimp only [γ]
      field_simp [hn_pos.ne', hL_pos.ne', hR_real.ne']
      ring
    rw [heq, div_le_div_iff₀ hR_real zero_lt_two]
    have hmul : 40 * L * Δ < (R : ℝ) * ε := (div_lt_iff₀ hε).1 hR_gt
    linarith
  have hnoise_term : 5 * γ * L * σ ^ 2 / sMin ≤ ε / 2 := by
    have hs : σ ^ 2 / ((n : ℝ) * ε) ≤ sMin := le_max_right _ _
    by_cases hσ : σ = 0
    · subst hσ; rw [sq, mul_zero, mul_zero, zero_div]; positivity
    · have hσ_sq : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      have hs_pos : 0 < σ ^ 2 / ((n : ℝ) * ε) := by positivity
      have hinv_le : sMin⁻¹ ≤ (n : ℝ) * ε / σ ^ 2 := by
        simpa [inv_div] using inv_anti₀ hs_pos hs
      calc
        5 * γ * L * σ ^ 2 / sMin
          = (σ ^ 2 / (2 * (n : ℝ))) * sMin⁻¹ := by
              dsimp only [γ]; field_simp [hn_pos.ne', hL_pos.ne']; ring
        _ ≤ (σ ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * ε / σ ^ 2) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = ε / 2 := by field_simp [hn_pos.ne', hσ_sq.ne']
  have havg_le : ((R * n : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (R * n),
        (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
          ∂(sampleMeasure arrival μ)) ≤ ε := by
    exact havg_bound.trans (by linarith)
  have htime_le : clockEventTime hn (universalCompTime p) hclock
        (stepEvent arrival sMin (R * n - 1)) ≤
      universalTimeSeq p sMin K :=
    (universal_rounds_time_le hn hp sMin hR_pos).trans
      (monotone_universalTimeSeq hn hp sMin h2R_le_K)
  exact ⟨hR_pos, h2R_le_K, havg_le, htime_le⟩

/-- Wall-clock time complexity of Ringleader ASGD under the universal computation model
(Theorem B.1 of `paper.tex`, Appendix B.3): with stepsize `γ = 1 / (10 * n * L)` and Phase-1
harmonic-mean threshold `max 1 (σ^2 / (n * ε))`, an `ε`-stationary iterate is produced within at
most `T^K = universalTimeSeq p sMin K` seconds for `K = ⌈160 * L * Δ / ε⌉₊`. -/
theorem ringleader_universalTime_complexity {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε : ℝ} {p : Fin n → ℝ → ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (hp : IsComputePower p) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    let sMin := max 1 (σ ^ 2 / ((n : ℝ) * ε))
    let γ := 1 / (10 * (n : ℝ) * L)
    let K := Nat.ceil (160 * L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε)
    ∃ k : ℕ,
      IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
          (ringleaderIter loss arrival γ sMin x₀ k) ∧
        iterTime hn (universalCompTime p) hclock sMin k ≤ universalTimeSeq p sMin K := by
  intro hclock arrival sMin γ K
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  have hL_pos : 0 < L := (hasJointSmoothness_iff.1 hsmooth).1
  have hjs : IsJointSmooth L (localObj loss μ) := (hasJointSmoothness_iff.1 hsmooth).2
  by_cases hstat : ‖gradient (globalObj loss μ) x₀‖ ^ 2 ≤ ε
  · refine ⟨0, isEpsStationary_zero_of_norm_grad_sq_le loss μ arrival γ sMin ε hstat, ?_⟩
    rw [iterTime_zero]
    exact universalTimeSeq_nonneg p sMin K
  · push Not at hstat
    have hLip : TauCeti.HasLipschitzGrad L (globalObj loss μ) (gradient (globalObj loss μ)) := by
      rw [globalObj_def]; exact hasLipschitzGrad_of_isJointSmooth hn hjs
    have hnorm_le := norm_grad_sq_le_two_mul_suboptimalityGap hL_pos hLip hlow x₀
    have hgap : 1 / 2 < L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε := by
      rw [lt_div_iff₀ hε]; linarith
    set R := K / 2
    obtain ⟨hR_pos, _, havg, htime⟩ :=
      ringleader_universalTime_ergodic_complexity hn hvar hsmooth hlow hp hε x₀ hgap
    have hK_pos : 0 < R * n := Nat.mul_pos hR_pos hn
    have hk : ∃ k < R * n, IsEpsStationary (sampleMeasure arrival μ) (globalObj loss μ) ε
        (ringleaderIter loss arrival γ sMin x₀ k) := by
      by_contra hnone
      push Not at hnone
      have hgt : ∀ k ∈ Finset.range (R * n),
          ε < ∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
              ∂(sampleMeasure arrival μ) := by
        intro k hk_mem
        have hnot := hnone k (Finset.mem_range.1 hk_mem)
        rw [isEpsStationary_iff] at hnot
        push Not at hnot
        exact hnot (integrable_norm_grad_globalObj_sq hn hvar hjs hfair γ sMin x₀ k)
      have hne : (Finset.range (R * n)).Nonempty := ⟨0, Finset.mem_range.2 hK_pos⟩
      have hsum_gt : ((R * n : ℕ) : ℝ) * ε < ∑ k ∈ Finset.range (R * n),
          (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) := by
        have h := Finset.sum_lt_sum_of_nonempty hne hgt
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
      have hK_real : (0 : ℝ) < ((R * n : ℕ) : ℝ) := Nat.cast_pos.2 hK_pos
      have havg_gt := mul_lt_mul_of_pos_left hsum_gt (inv_pos.2 hK_real)
      rw [inv_mul_cancel_left₀ hK_real.ne'] at havg_gt
      linarith
    obtain ⟨k, hk_lt, hk_stat⟩ := hk
    exact ⟨k, hk_stat, (iterTime_le_round_end hn (universalCompTime p) hclock sMin hk_lt).trans
      htime⟩

end UniversalTimeComplexity

/-! ### Joint Intended-Domain Non-Vacuity on `HeterogeneousModel` -/

section JointNonVacuity

/-- Exact squared Euclidean norm `‖∇f(0)‖^2 = 5 / 4` of the global objective gradient at `x₀ = 0`
for the two-worker heterogeneous quadratic model. -/
theorem gradient_globalObj_heterogeneousQuadLoss_zero_norm_sq :
    ‖gradient (globalObj heterogeneousQuadLoss heterogeneousMeasure) 0‖ ^ 2 = 5 / 4 := by
  have hgrad : gradient (globalObj heterogeneousQuadLoss heterogeneousMeasure) 0 =
      (2⁻¹ : ℝ) • (-heterogeneousAnchor 0 + (-2 : ℝ) • heterogeneousAnchor 1) := by
    rw [gradient_globalObj differentiable_localObj_heterogeneousQuadLoss 0, Fin.sum_univ_two,
      gradient_localObj_heterogeneousQuadLoss 0 0, gradient_localObj_heterogeneousQuadLoss 1 0]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10]
  rw [hgrad, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow]
  have hsq : ‖-heterogeneousAnchor 0 + (-2 : ℝ) • heterogeneousAnchor 1‖ ^ 2 = 5 := by
    have h01 : ⟪heterogeneousAnchor 0, heterogeneousAnchor 1⟫ = (0 : ℝ) := by
      simp [heterogeneousAnchor_apply, PiLp.inner_apply]
    rw [norm_add_sq_real, norm_neg, norm_smul, norm_neg,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      norm_heterogeneousAnchor 0, norm_heterogeneousAnchor 1, mul_one,
      inner_neg_left, inner_smul_right, h01]
    norm_num
  rw [hsq]
  norm_num

/-- At initialization `x₀ = 0`, the concrete two-worker heterogeneous quadratic objective is not
`(1 / 10)`-stationary (`5 / 4 > 1 / 10`), forcing every witnessing iterate `k` in the main theorems
to execute strictly positive optimization steps (`1 ≤ k`). -/
theorem not_isEpsStationary_heterogeneousQuadLoss_zero {arrival : ℕ → Fin 2}
    (γ sMin : ℝ) :
    ¬ IsEpsStationary (sampleMeasure arrival heterogeneousMeasure)
        (globalObj heterogeneousQuadLoss heterogeneousMeasure) (1 / 10)
        (ringleaderIter heterogeneousQuadLoss arrival γ sMin 0 0) := by
  intro hstat
  rw [isEpsStationary_iff] at hstat
  simp_rw [ringleaderIter_zero] at hstat
  have hint := hstat.2
  rw [integral_const, probReal_univ, one_smul,
    gradient_globalObj_heterogeneousQuadLoss_zero_norm_sq] at hint
  norm_num at hint

/-- Joint non-vacuity theorem instantiating the nondegeneracy properties, all standing distributed
optimization and heterogeneous timing hypotheses, and the conclusions of Theorem 5.3
(`exists_epsStationary_ringleaderIter`), Theorem 5.5 (`ringleader_fixedTime_complexity`), and
Theorem B.1 (`ringleader_universalTime_complexity`) simultaneously on the two-dimensional,
two-worker heterogeneous stochastic quadratic model with `ε = 1 / 10` (forcing `1 ≤ k`). -/
theorem joint_nonvacuity_heterogeneousModel :
    let hn : 0 < 2 := by decide
    let ε : ℝ := 1 / 10
    let σ : ℝ := 1
    let L : ℝ := 2
    let fStar : ℝ := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let hclockFixed := isWorkerClock_fixedCompTime heterogeneousTau_pos
    let arrFixed := clockArrival hn (fixedCompTime heterogeneousTau) hclockFixed
    let γFixed := ringleaderStepsize 2 L ε (infHarmonicBatch arrFixed 1) σ
    let hpUniv := isComputePower_constPower heterogeneousTau_pos
    let hclockUniv := isWorkerClock_universalCompTime hpUniv
    let arrUniv := clockArrival hn (universalCompTime (constPower heterogeneousTau)) hclockUniv
    let sMin := max 1 (σ ^ 2 / ((2 : ℝ) * ε))
    let γUniv := 1 / (10 * (2 : ℝ) * L)
    let KUniv := Nat.ceil (160 * L *
      suboptimalityGap (globalObj heterogeneousQuadLoss heterogeneousMeasure) fStar x₀ / ε)
    localObj heterogeneousQuadLoss heterogeneousMeasure 0 ≠
        localObj heterogeneousQuadLoss heterogeneousMeasure 1 ∧
      heterogeneousTau 0 < heterogeneousTau 1 ∧
      BoundedStochasticVariance heterogeneousQuadLoss heterogeneousMeasure σ ∧
      HasJointSmoothness L (localObj heterogeneousQuadLoss heterogeneousMeasure) ∧
      HasLowerBound fStar (globalObj heterogeneousQuadLoss heterogeneousMeasure) ∧
      (∃ kFixed : ℕ, 1 ≤ kFixed ∧
        IsEpsStationary (sampleMeasure arrFixed heterogeneousMeasure)
          (globalObj heterogeneousQuadLoss heterogeneousMeasure) ε
          (ringleaderIter heterogeneousQuadLoss arrFixed γFixed 1 x₀ kFixed) ∧
        iterTime hn (fixedCompTime heterogeneousTau) hclockFixed 1 kFixed ≤
          240 * (L * suboptimalityGap (globalObj heterogeneousQuadLoss heterogeneousMeasure)
              fStar x₀ / ε *
            (maxComputeTime hn heterogeneousTau +
              avgComputeTime heterogeneousTau * σ ^ 2 / ((2 : ℝ) * ε)))) ∧
      (∃ kUniv : ℕ, 1 ≤ kUniv ∧
        IsEpsStationary (sampleMeasure arrUniv heterogeneousMeasure)
          (globalObj heterogeneousQuadLoss heterogeneousMeasure) ε
          (ringleaderIter heterogeneousQuadLoss arrUniv γUniv sMin x₀ kUniv) ∧
        iterTime hn (universalCompTime (constPower heterogeneousTau)) hclockUniv sMin kUniv ≤
          universalTimeSeq (constPower heterogeneousTau) sMin KUniv) := by
  intro hn ε σ L fStar x₀ hclockFixed arrFixed γFixed hpUniv hclockUniv arrUniv sMin γUniv KUniv
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨kFixed, hkFixed_stat, hkFixed_time⟩ := ringleader_fixedTime_complexity hn
    boundedStochasticVariance_heterogeneousQuadLoss hasJointSmoothness_heterogeneousQuadLoss
    hasLowerBound_heterogeneousQuadLoss heterogeneousTau_pos hε x₀
  have hkFixed_pos : 1 ≤ kFixed := by
    by_contra hk0
    have hk_eq0 : kFixed = 0 := by omega
    rw [hk_eq0] at hkFixed_stat
    exact not_isEpsStationary_heterogeneousQuadLoss_zero γFixed 1 hkFixed_stat
  obtain ⟨kUniv, hkUniv_stat, hkUniv_time⟩ := ringleader_universalTime_complexity hn
    boundedStochasticVariance_heterogeneousQuadLoss hasJointSmoothness_heterogeneousQuadLoss
    hasLowerBound_heterogeneousQuadLoss hpUniv hε x₀
  have hkUniv_pos : 1 ≤ kUniv := by
    by_contra hk0
    have hk_eq0 : kUniv = 0 := by omega
    rw [hk_eq0] at hkUniv_stat
    exact not_isEpsStationary_heterogeneousQuadLoss_zero γUniv sMin hkUniv_stat
  exact ⟨heterogeneousQuadLoss_nonidentical, heterogeneousTau_strictMono,
    boundedStochasticVariance_heterogeneousQuadLoss, hasJointSmoothness_heterogeneousQuadLoss,
    hasLowerBound_heterogeneousQuadLoss,
    ⟨kFixed, hkFixed_pos, hkFixed_stat, hkFixed_time⟩,
    ⟨kUniv, hkUniv_pos, hkUniv_stat, hkUniv_time⟩⟩

end JointNonVacuity

end Papers.arxiv_2509_22860

end
