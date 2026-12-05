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

public import Papers.arxiv_2509_22860.SmoothnessHierarchy
public import Papers.arxiv_2509_22860.WorkerClocks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed Computation Model and Baseline Timing Primitives

Defines fixed per-gradient worker computation times (`fixedCompTime`, `avgComputeTime`,
`maxComputeTime`), proves `IsWorkerClock` compatibility, and establishes the IASGD minimal
wall-clock completion time `iasgdMinTime` and initial delay `iasgdInitDelay` lower bounds from
Appendix D under standard Lean axioms.

## Main declarations

- **Fixed computation model**:
  `Papers.arxiv_2509_22860.fixedCompTime`,
  `Papers.arxiv_2509_22860.avgComputeTime`,
  `Papers.arxiv_2509_22860.maxComputeTime`,
  `Papers.arxiv_2509_22860.isWorkerClock_fixedCompTime`.
- **IASGD minimal runtime and initial delay lower bounds**:
  `Papers.arxiv_2509_22860.iasgdCompletedGrads`,
  `Papers.arxiv_2509_22860.iasgdMinTime`,
  `Papers.arxiv_2509_22860.iasgdInitDelay`,
  `Papers.arxiv_2509_22860.iasgdMinTime_ge`,
  `Papers.arxiv_2509_22860.iasgdInitDelay_ge`,
  `Papers.arxiv_2509_22860.iasgd_runtime_lower_bound`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 2.1 (`sec:compute_times`, Eq. `eq:fixed_time`) and
  Appendix D (`sec:iasgd_time_complexity`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open MeasureTheory Set

/-! ### Fixed Computation Model and Worker Clock Verification -/

section FixedComputationModel

/-- Gradient completion timestamp `((m : ℝ) + 1) * τ i` for worker `i`'s `m`-th (0-indexed)
stochastic gradient under fixed per-gradient computation time `τ i`. -/
def fixedCompTime {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * τ i

theorem fixedCompTime_def {n : ℕ} (τ : Fin n → ℝ) :
    fixedCompTime τ = fun i (m : ℕ) ↦ ((m : ℝ) + 1) * τ i := by rfl

@[simp]
theorem fixedCompTime_apply {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    fixedCompTime τ i m = ((m : ℝ) + 1) * τ i := by rfl

/-- Average per-gradient computation time `τ_avg = n⁻¹ * ∑_i τ_i` across all `n` workers. -/
def avgComputeTime {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, τ i

theorem avgComputeTime_def {n : ℕ} :
    avgComputeTime (n := n) = fun τ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, τ i := by rfl

@[simp]
theorem avgComputeTime_apply {n : ℕ} (τ : Fin n → ℝ) :
    avgComputeTime τ = (n : ℝ)⁻¹ * ∑ i : Fin n, τ i := by rfl

/-- Maximum per-gradient computation time `τ_max = max_{i : Fin n} τ_i` for `0 < n`. -/
def maxComputeTime {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ τ

theorem maxComputeTime_def {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    maxComputeTime hn τ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ τ := by rfl

/-- Every worker's fixed computation time is bounded above by `maxComputeTime hn τ`. -/
theorem le_maxComputeTime {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) (i : Fin n) :
    τ i ≤ maxComputeTime hn τ := by
  rw [maxComputeTime_def]
  exact Finset.le_sup' τ (Finset.mem_univ i)

/-- Some slowest worker attains `maxComputeTime hn τ`. -/
theorem exists_eq_maxComputeTime {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    ∃ i : Fin n, τ i = maxComputeTime hn τ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ τ
  exact ⟨i, by rw [maxComputeTime_def, hi]⟩

/-- The maximum computation time is positive when every worker has positive compute time. -/
theorem maxComputeTime_pos {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) : 0 < maxComputeTime hn τ :=
  (hτ ⟨0, hn⟩).trans_le (le_maxComputeTime hn τ ⟨0, hn⟩)

/-- For worker computation times sorted in nondecreasing order (`Monotone τ`), the maximum
computation time is attained at the last worker `n - 1`. -/
theorem maxComputeTime_eq_last_of_monotone {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hmono : Monotone τ) :
    maxComputeTime hn τ = τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  refine le_antisymm ?_ (le_maxComputeTime hn τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
  rw [maxComputeTime_def]
  refine Finset.sup'_le _ _ fun i _ ↦ hmono ?_
  change i.val ≤ n - 1
  omega

/-- The average computation time is positive when `0 < n` and every `τ i > 0`. -/
theorem avgComputeTime_pos {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) : 0 < avgComputeTime τ := by
  rw [avgComputeTime_apply]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hn))
    (Finset.sum_pos (fun i _ ↦ hτ i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

/-- The average computation time never exceeds the maximum computation time. -/
theorem avgComputeTime_le_maxComputeTime {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    avgComputeTime τ ≤ maxComputeTime hn τ := by
  rw [avgComputeTime_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ∑ i : Fin n, τ i ≤ (n : ℝ) * maxComputeTime hn τ :=
    (Finset.sum_le_sum fun i _ ↦ le_maxComputeTime hn τ i).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
    (by field_simp [hn_pos.ne'])

/-- Positive fixed per-gradient computation times define a valid asynchronous worker clock. -/
theorem isWorkerClock_fixedCompTime {n : ℕ} {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) : IsWorkerClock (fixedCompTime τ) := by
  rw [isWorkerClock_iff]
  refine ⟨fun i ↦ by simpa using hτ i, fun i a b hab ↦ ?_, fun i T ↦ ?_⟩
  · simp only [fixedCompTime_apply]
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.2 hab
    exact mul_lt_mul_of_pos_right (by linarith) (hτ i)
  · obtain ⟨m, hm⟩ := exists_nat_gt (T / τ i)
    refine ⟨m, ?_⟩
    rw [fixedCompTime_apply]
    have hT : T < (m : ℝ) * τ i := (div_lt_iff₀ (hτ i)).1 hm
    nlinarith [hτ i]

end FixedComputationModel

/-! ### IASGD Wall-Clock Runtime Lower Bounds (Appendix D) -/

section IASGDTimeComplexity

/-- Total number `∑_i ⌊T / τ_i⌋` of stochastic gradients completed across all workers by time `T`
under fixed computation times `τ`. -/
def iasgdCompletedGrads {n : ℕ} (τ : Fin n → ℝ) (T : ℝ) : ℕ :=
  ∑ i : Fin n, ⌊T / τ i⌋₊

theorem iasgdCompletedGrads_def {n : ℕ} (τ : Fin n → ℝ) :
    iasgdCompletedGrads τ = fun T ↦ ∑ i : Fin n, ⌊T / τ i⌋₊ := by rfl

@[simp]
theorem iasgdCompletedGrads_apply {n : ℕ} (τ : Fin n → ℝ) (T : ℝ) :
    iasgdCompletedGrads τ T = ∑ i : Fin n, ⌊T / τ i⌋₊ := by rfl

/-- Minimal nonnegative wall-clock time `inf {T ≥ 0 | K ≤ ∑_i ⌊T / τ_i⌋}` needed by incremental
asynchronous SGD to complete `K` gradient updates under fixed worker compute times `τ`. -/
def iasgdMinTime {n : ℕ} (τ : Fin n → ℝ) (K : ℕ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ K ≤ iasgdCompletedGrads τ T}

theorem iasgdMinTime_def {n : ℕ} (τ : Fin n → ℝ) (K : ℕ) :
    iasgdMinTime τ K = sInf {T : ℝ | 0 ≤ T ∧ K ≤ iasgdCompletedGrads τ T} := by rfl

/-- Number `∑_i ⌊τ_max / τ_i⌋` of gradient updates completed across all workers by the time the
slowest worker finishes its first gradient at `maxComputeTime hn τ`. -/
def iasgdInitDelay {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) : ℕ :=
  iasgdCompletedGrads τ (maxComputeTime hn τ)

theorem iasgdInitDelay_def {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    iasgdInitDelay hn τ = iasgdCompletedGrads τ (maxComputeTime hn τ) := by rfl

@[simp]
theorem iasgdInitDelay_apply {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ) :
    iasgdInitDelay hn τ = ∑ i : Fin n, ⌊maxComputeTime hn τ / τ i⌋₊ := by rfl

private theorem half_le_natFloor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

/-- Minimal IASGD runtime lower bound `T' = (∑_i τ_i⁻¹)⁻¹ * K ≤ iasgdMinTime τ K`. -/
theorem iasgdMinTime_ge {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (K : ℕ) :
    (∑ i : Fin n, (τ i)⁻¹)⁻¹ * (K : ℝ) ≤ iasgdMinTime τ K := by
  rw [iasgdMinTime_def]
  have hT_wit : 0 ≤ (K : ℝ) * τ ⟨0, hn⟩ := mul_nonneg (Nat.cast_nonneg K) (hτ _).le
  have hK_wit : K ≤ iasgdCompletedGrads τ ((K : ℝ) * τ ⟨0, hn⟩) := by
    rw [iasgdCompletedGrads_apply]
    have hsingle : K ≤ ⌊(K : ℝ) * τ ⟨0, hn⟩ / τ ⟨0, hn⟩⌋₊ := by
      rw [mul_div_cancel_right₀ _ (hτ _).ne', Nat.floor_natCast]
    exact hsingle.trans (Finset.single_le_sum
      (f := fun i : Fin n ↦ ⌊(K : ℝ) * τ ⟨0, hn⟩ / τ i⌋₊)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  refine le_csInf ⟨(K : ℝ) * τ ⟨0, hn⟩, hT_wit, hK_wit⟩ fun T ⟨hT, hK⟩ ↦ ?_
  have hS_pos : 0 < ∑ i : Fin n, (τ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.2 (hτ i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hK_le : (K : ℝ) ≤ T * ∑ i : Fin n, (τ i)⁻¹ := by
    calc
      (K : ℝ) ≤ (iasgdCompletedGrads τ T : ℝ) := by exact_mod_cast hK
      _ = ∑ i : Fin n, (⌊T / τ i⌋₊ : ℝ) := by simp [iasgdCompletedGrads_apply]
      _ ≤ ∑ i : Fin n, T / τ i :=
        Finset.sum_le_sum fun i _ ↦ Nat.floor_le (div_nonneg hT (hτ i).le)
      _ = T * ∑ i : Fin n, (τ i)⁻¹ := by
        simp only [div_eq_mul_inv, Finset.mul_sum]
  calc
    (∑ i : Fin n, (τ i)⁻¹)⁻¹ * (K : ℝ)
      ≤ (∑ i : Fin n, (τ i)⁻¹)⁻¹ * (T * ∑ i : Fin n, (τ i)⁻¹) :=
        mul_le_mul_of_nonneg_left hK_le (inv_nonneg.2 hS_pos.le)
    _ = T := by field_simp [hS_pos.ne']

/-- Initial delay lower bound: by the time the slowest worker completes its first gradient at
`maxComputeTime hn τ`, the number of completed updates `iasgdInitDelay hn τ` is at least
`(maxComputeTime hn τ / 2) * ∑_i τ_i⁻¹`. -/
theorem iasgdInitDelay_ge {n : ℕ} (hn : 0 < n) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) :
    maxComputeTime hn τ / 2 * ∑ i : Fin n, (τ i)⁻¹ ≤ (iasgdInitDelay hn τ : ℝ) := by
  rw [iasgdInitDelay_apply, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hone : 1 ≤ maxComputeTime hn τ / τ i :=
    (one_le_div (hτ i)).2 (le_maxComputeTime hn τ i)
  have hhalf := half_le_natFloor_of_one_le hone
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hhalf

/-- Appendix D runtime lower estimate for incremental asynchronous SGD on a distributed objective:
for any iteration count `K` bounded below linearly by `iasgdInitDelay hn τ` (or any larger maximal
delay `δMax ≥ iasgdInitDelay hn τ`), the minimal wall-clock completion time `iasgdMinTime τ K` is
at least `(c₀ / 2) * (τ_max * L_max * Δ / ε * (1 + σ^2 / (n * ε)))`. -/
theorem iasgd_runtime_lower_bound {d n K δMax : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} {fStar : ℝ}
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (x₀ : EuclideanSpace ℝ (Fin d)) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {c₀ ε σ : ℝ} (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hδ : iasgdInitDelay hn τ ≤ δMax)
    (hK_lb : c₀ * ((δMax : ℝ) * maxSmoothConst hn (localObj loss μ) *
      suboptimalityGap (globalObj loss μ) fStar x₀ / ε *
        (1 + σ ^ 2 / ((n : ℝ) * ε))) ≤ (K : ℝ)) :
    (c₀ / 2) * (maxComputeTime hn τ * maxSmoothConst hn (localObj loss μ) *
      suboptimalityGap (globalObj loss μ) fStar x₀ / ε *
        (1 + σ ^ 2 / ((n : ℝ) * ε))) ≤ iasgdMinTime τ K := by
  set Lmax := maxSmoothConst hn (localObj loss μ)
  set Δ := suboptimalityGap (globalObj loss μ) fStar x₀
  set S : ℝ := ∑ i : Fin n, (τ i)⁻¹
  set F : ℝ := Lmax * Δ / ε * (1 + σ ^ 2 / ((n : ℝ) * ε))
  have hL_nonneg : 0 ≤ Lmax := by
    dsimp only [Lmax]
    rw [maxSmoothConst_def]
    exact (minSmoothConst_nonneg _).trans
      (Finset.le_sup' (fun i ↦ minSmoothConst (localObj loss μ i)) (Finset.mem_univ ⟨0, hn⟩))
  have hΔ_nonneg : 0 ≤ Δ := by
    dsimp only [Δ]
    rw [suboptimalityGap_apply]
    exact sub_nonneg.2 ((hasLowerBound_iff.1 hlow) x₀)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ inv_pos.2 (hτ i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hF_nonneg : 0 ≤ F := by positivity
  have hδ_real : maxComputeTime hn τ / 2 * S ≤ (δMax : ℝ) :=
    (iasgdInitDelay_ge hn hτ).trans (by exact_mod_cast hδ)
  have hT_ge : S⁻¹ * (K : ℝ) ≤ iasgdMinTime τ K := iasgdMinTime_ge hn hτ K
  have hK_fac : c₀ * ((δMax : ℝ) * F) ≤ (K : ℝ) := by
    convert hK_lb using 1; simp only [F]; ring
  have hmid : (c₀ / 2) * (maxComputeTime hn τ * F) ≤ S⁻¹ * (K : ℝ) := by
    calc
      (c₀ / 2) * (maxComputeTime hn τ * F)
        = S⁻¹ * (c₀ * ((maxComputeTime hn τ / 2 * S) * F)) := by field_simp [hS_pos.ne']
      _ ≤ S⁻¹ * (c₀ * ((δMax : ℝ) * F)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_real hF_nonneg) hc₀)
          (inv_nonneg.2 hS_pos.le)
      _ ≤ S⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hK_fac (inv_nonneg.2 hS_pos.le)
  have hgoal : (c₀ / 2) * (maxComputeTime hn τ * Lmax * Δ / ε * (1 + σ ^ 2 / ((n : ℝ) * ε))) =
      (c₀ / 2) * (maxComputeTime hn τ * F) := by
    simp only [F]; ring
  rw [hgoal]
  exact hmid.trans hT_ge

end IASGDTimeComplexity

end Papers.arxiv_2509_22860

end
