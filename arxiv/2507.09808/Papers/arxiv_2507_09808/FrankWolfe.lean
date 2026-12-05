module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09808.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frank-Wolfe Algorithms on Fixed-Mass Borel Measures

Formalization of Section 3.2 (linear subproblem optimality, dFW complexity, fc-FW algorithm,
single-step and trajectory sufficient decrease, and fc-FW convergence guarantees) of Di Yu,
Shane G. Henderson, and Raghu Pasupathy, "Frank-Wolfe Recursions for the Emergency Response Problem
on Measure Spaces" (`arXiv:2507.09808v1`, `CC BY 4.0`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `scaledDirac_isMinOn_vonMisesDeriv`, `influenceFunction_le_zero_of_isMinOn`: optimality of scaled
  Dirac measures for the linearized Frank-Wolfe subproblem and nonpositivity of minimal influence.
- `IsDFWSequence`, `dFW_suboptimality_le_of_isSmoothFunctional`, `dFW_suboptimality_le`:
  deterministic Frank-Wolfe trajectory and sublinear `O(1 / k)` suboptimality bounds.
- `IsFcFWTrajectory`, `IsFcFWSequence`, `fcFW_step_sufficient_decrease`,
  `fcFW_trajectory_sufficient_decrease`, `fcFW_sufficient_decrease`: fully-corrective Frank-Wolfe
  trajectories and single-step / trajectory sufficient decrease without diameter positivity.
- `fcFW_trajectory_tendsto_objective`, `fcFW_tendsto_objective`,
  `fcFW_trajectory_tendsto_influence_zero`, `fcFW_tendsto_influence_zero`,
  `fcFW_trajectory_summable_sq_influence`, `fcFW_summable_sq_influence`,
  `fcFW_tsum_sq_influence_tail_le`, `fcFW_trajectory_min_abs_influence_le`,
  `fcFW_min_abs_influence_le`, `fcFW_inf'_abs_influence_le`, `fcFW_exists_abs_influence_lt`,
  `fcFW_suboptimality_le_of_isSmoothFunctional`, `fcFW_suboptimality_le`: unconditional objective
  convergence, vanishing and square-summable influences, `O(1 / √k)` minimum-influence rates,
  quadratic-regime entry, and `O(1 / k)` objective rate under global influence minimizers.

## Source correspondence

- Section 3.2: `scaledDirac_isMinOn_vonMisesDeriv`, `IsDFWSequence`,
  `dFW_suboptimality_le_of_isSmoothFunctional`, `dFW_suboptimality_le`, `IsFcFWTrajectory`,
  `IsFcFWSequence`, `fcFW_step_sufficient_decrease`, `fcFW_trajectory_sufficient_decrease`,
  `fcFW_sufficient_decrease`, `fcFW_tendsto_objective`, `fcFW_tendsto_influence_zero`,
  `fcFW_summable_sq_influence`, `fcFW_min_abs_influence_le`, `fcFW_inf'_abs_influence_le`,
  `fcFW_exists_abs_influence_lt`, `fcFW_suboptimality_le_of_isSmoothFunctional`,
  `fcFW_suboptimality_le`.

## Formalization Notes

- Statement discrepancies in `\label{thm:dFWcomp}` (mass scaling `1 / b`), `\label{lemma:decrease}`
  at `k = 0` when `A₀ = ∅`, and `\label{thm:convfcFW}` (`ℓ¹` vs. `ℓ²` summability of influences)
  are repaired here and paired with counterexamples in `ErrataCounterexamples.lean` and
  `ErrataHarmonic.lean`; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2507_09808

/-! ### Section 3.2: Linearized Subproblem and Deterministic Frank-Wolfe -/

/-- A point `x_star ∈ X` minimizing `influenceFunction J b μ` over `X` yields a feasible scaled
Dirac measure `scaledDirac b x_star ∈ fixedMassMeasures X b` that minimizes `vonMisesDeriv J μ`
over `fixedMassMeasures X b`, with minimum value equal to `influenceFunction J b μ x_star`. -/
theorem scaledDirac_isMinOn_vonMisesDeriv {X : Set Plane2} {b : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {μ : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b)
    {x_star : Plane2} (hx : x_star ∈ X)
    (hmin : ∀ x ∈ X, influenceFunction J b μ x_star ≤ influenceFunction J b μ x) :
    scaledDirac b x_star ∈ fixedMassMeasures X b ∧
      vonMisesDeriv J μ (scaledDirac b x_star) = influenceFunction J b μ x_star ∧
      ∀ ν ∈ fixedMassMeasures X b,
        vonMisesDeriv J μ (scaledDirac b x_star) ≤ vonMisesDeriv J μ ν := by
  refine ⟨scaledDirac_mem_fixedMassMeasures hb.le hx, (influenceFunction_def J b μ x_star).symm,
    fun ν hν ↦ ?_⟩
  rw [← influenceFunction_def J b μ x_star,
    vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb hJ hμ hν]
  have : IsFiniteMeasure ν := hν.1
  have hae : ∀ᵐ x ∂ν, influenceFunction J b μ x_star ≤ influenceFunction J b μ x := by
    filter_upwards [ae_iff.mpr hν.2.1] with x hxX using hmin x hxX
  have hint_le := integral_mono_ae (integrable_const _)
    (integrable_influenceFunction hb.le hJ hμ hν) hae
  rw [integral_const, smul_eq_mul, hν.2.2] at hint_le
  exact (by field_simp [hb.ne'] : influenceFunction J b μ x_star =
    b⁻¹ * (b * influenceFunction J b μ x_star)) ▸
    mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hb).le

/-- Any minimizer `x_star ∈ X` of `influenceFunction J b μ` over `X` has nonpositive influence
`influenceFunction J b μ x_star ≤ 0`. -/
theorem influenceFunction_le_zero_of_isMinOn {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {μ : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b)
    {x_star : Plane2} (hx : x_star ∈ X)
    (hmin : ∀ x ∈ X, influenceFunction J b μ x_star ≤ influenceFunction J b μ x) :
    influenceFunction J b μ x_star ≤ 0 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have huniv := ((mem_fixedMassMeasures_iff_univ_eq le_rfl).mp hμ).2
    rw [ENNReal.ofReal_zero] at huniv
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp huniv
    have hd0 : scaledDirac 0 x_star = 0 := by simp [scaledDirac_def]
    rw [hμ0, ← hd0, influenceFunction_scaledDirac_self]
  · obtain ⟨_, hvm_eq, hvm_min⟩ := scaledDirac_isMinOn_vonMisesDeriv hb_pos hJ hμ hx hmin
    have hle := hvm_min μ hμ
    rw [hvm_eq, vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb_pos hJ hμ hμ,
      integral_influenceFunction_self hb_pos.le hJ hμ, mul_zero] at hle
    exact hle

/-- A deterministic Frank-Wolfe (dFW) trajectory on `fixedMassMeasures X b` with stepsizes
`η k = 2 / (k + 2)` and global influence minimizers `x_star k ∈ X`. -/
@[expose] def IsDFWSequence (X : Set Plane2) (b : ℝ) (J : Measure Plane2 → ℝ)
    (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2) : Prop :=
  μ 0 ∈ fixedMassMeasures X b ∧
    ∀ k : ℕ, x_star k ∈ X ∧
      (∀ x ∈ X, influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x) ∧
      μ (k + 1) = convexCombMeasure (2 / ((k : ℝ) + 2)) (μ k) (scaledDirac b (x_star k))

theorem isDFWSequence_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hdfw : IsDFWSequence X b J μ x_star) (k : ℕ) :
    μ k ∈ fixedMassMeasures X b := by
  induction k with
  | zero => exact hdfw.1
  | succ k ih =>
    obtain ⟨hx, _, hstep⟩ := hdfw.2 k
    rw [hstep]
    have hdir := scaledDirac_mem_fixedMassMeasures hb hx
    have hη0 : 0 ≤ (2 : ℝ) / ((k : ℝ) + 2) := by positivity
    have hη1 : (2 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact convexCombMeasure_mem_fixedMassMeasures ih hdir ⟨hη0, hη1⟩

/-- Deterministic Frank-Wolfe complexity bound under `IsSmoothFunctional`: for convex `J` with
linear von Mises derivative satisfying `IsSmoothFunctional X b L J` and any competitor
`μ_opt ∈ fixedMassMeasures X b`,
`J (μ k) - J μ_opt ≤ 2 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2))` for all `k ≥ 1`. -/
theorem dFW_suboptimality_le_of_isSmoothFunctional {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    (hL : 0 ≤ L) {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    (hcvx : IsConvexOnMeasures X b J) (hsf : IsSmoothFunctional X b L J)
    {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hdfw : IsDFWSequence X b J μ x_star)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures X b)
    {k : ℕ} (hk : 1 ≤ k) :
    J (μ k) - J μ_opt ≤ 2 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) := by
  have hstep_gap : ∀ m : ℕ,
      J (μ (m + 1)) - J μ_opt ≤
        (1 - 2 / ((m : ℝ) + 2)) * (J (μ m) - J μ_opt) +
          (L / (2 * b)) * (2 / ((m : ℝ) + 2)) ^ 2 * (tvDiam X b) ^ 2 := by
    intro m
    have hμm := isDFWSequence_mem_fixedMassMeasures hb.le hdfw m
    obtain ⟨hx, hmin, hupdate⟩ := hdfw.2 m
    have hdir := scaledDirac_mem_fixedMassMeasures hb.le hx
    let η : ℝ := 2 / ((m : ℝ) + 2)
    have hη0 : 0 ≤ η := by dsimp [η]; positivity
    have hη1 : η ≤ 1 := by
      dsimp [η]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hη_mem : η ∈ Icc (0 : ℝ) 1 := ⟨hη0, hη1⟩
    have hsmooth := hsf (μ m) hμm (μ (m + 1)) (by
      rw [hupdate]; exact convexCombMeasure_mem_fixedMassMeasures hμm hdir hη_mem)
    have hvm_step : vonMisesDeriv J (μ m) (μ (m + 1)) =
        η * influenceFunction J b (μ m) (x_star m) := by
      rw [hupdate, vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb hJ hμm
        (convexCombMeasure_mem_fixedMassMeasures hμm hdir hη_mem)]
      have hint_m := integrable_influenceFunction hb.le hJ hμm hμm
      have hint_d := integrable_influenceFunction hb.le hJ hμm hdir
      rw [integral_convexCombMeasure hη_mem hint_m hint_d,
        integral_influenceFunction_self hb.le hJ hμm, mul_zero, zero_add]
      obtain ⟨φ, hφ_meas, -, hdir_φ⟩ := hJ (μ m) hμm
      have hdirac_int : ∫ z, influenceFunction J b (μ m) z ∂(scaledDirac b (x_star m)) =
          b * influenceFunction J b (μ m) (x_star m) := by
        have h_ae : influenceFunction J b (μ m) =ᵐ[scaledDirac b (x_star m)]
            fun z ↦ b * φ z - ∫ w, φ w ∂(μ m) := by
          have hXae : ∀ᵐ z ∂(scaledDirac b (x_star m)), z ∈ X := ae_iff.mpr hdir.2.1
          filter_upwards [hXae] with z hz
          exact influenceFunction_eq_of_kernel hb.le hφ_meas hdir_φ hz
        have hdirac_smul : ∫ z, (b * φ z - ∫ w, φ w ∂(μ m)) ∂(scaledDirac b (x_star m)) =
            b * (b * φ (x_star m) - ∫ w, φ w ∂(μ m)) := by
          have hmeas : StronglyMeasurable (fun z ↦ b * φ z - ∫ w, φ w ∂(μ m)) :=
            ((measurable_const.mul hφ_meas).sub measurable_const).stronglyMeasurable
          rw [scaledDirac_def, integral_smul_measure, integral_dirac' _ (x_star m) hmeas,
            smul_eq_mul, ENNReal.toReal_ofReal hb.le]
        rw [integral_congr_ae h_ae, hdirac_smul,
          ← influenceFunction_eq_of_kernel hb.le hφ_meas hdir_φ hx]
      rw [hdirac_int]
      have hbne : b ≠ 0 := hb.ne'
      field_simp
    have hconv_gap : influenceFunction J b (μ m) (x_star m) ≤ J μ_opt - J (μ m) := by
      have h1 : ∀ t ∈ Ioo (0 : ℝ) 1,
          (J (convexCombMeasure t (μ m) μ_opt) - J (μ m)) / t ≤ J μ_opt - J (μ m) := by
        intro t ht
        have hle := hcvx (μ m) hμm μ_opt hopt t ⟨ht.1.le, ht.2.le⟩
        have htpos : 0 < t := ht.1
        rw [div_le_iff₀ htpos]
        linarith
      have hvm_opt_le : vonMisesDeriv J (μ m) μ_opt ≤ J μ_opt - J (μ m) := by
        obtain ⟨φ, -, -, hdir_φ⟩ := hJ (μ m) hμm
        have hlim := hdir_φ μ_opt hopt
        rw [hlim.vonMisesDeriv_eq]
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact h1 t ht
      have hmin_le : influenceFunction J b (μ m) (x_star m) ≤ vonMisesDeriv J (μ m) μ_opt := by
        obtain ⟨_, hvm_eq, hvm_min⟩ := scaledDirac_isMinOn_vonMisesDeriv hb hJ hμm hx hmin
        exact hvm_eq ▸ hvm_min μ_opt hopt
      exact hmin_le.trans hvm_opt_le
    have htv_step : tvDist X (μ m) (μ (m + 1)) ≤ η * tvDiam X b := by
      have : IsFiniteMeasure (μ m) := hμm.1
      have : IsFiniteMeasure (scaledDirac b (x_star m)) := hdir.1
      rw [hupdate, tvDist_comm, tvDist_convexCombMeasure_left hη_mem]
      exact mul_le_mul_of_nonneg_left (tvDist_le_tvDiam hμm hdir) hη0
    have htv_sq : (tvDist X (μ m) (μ (m + 1))) ^ 2 ≤ η ^ 2 * (tvDiam X b) ^ 2 := by
      have : IsFiniteMeasure (μ m) := hμm.1
      have hμ1 := hupdate ▸ convexCombMeasure_mem_fixedMassMeasures hμm hdir hη_mem
      have : IsFiniteMeasure (μ (m + 1)) := hμ1.1
      have hnn := tvDist_nonneg X (μ m) (μ (m + 1))
      calc (tvDist X (μ m) (μ (m + 1))) ^ 2 ≤ (η * tvDiam X b) ^ 2 :=
            sq_le_sq' (by linarith) htv_step
        _ = η ^ 2 * (tvDiam X b) ^ 2 := by ring
    have hcoef_nn : 0 ≤ L / (2 * b) := div_nonneg hL (by linarith)
    calc J (μ (m + 1)) - J μ_opt
        = (J (μ (m + 1)) - J (μ m) - vonMisesDeriv J (μ m) (μ (m + 1))) +
            vonMisesDeriv J (μ m) (μ (m + 1)) + (J (μ m) - J μ_opt) := by ring
      _ ≤ (L / (2 * b)) * (tvDist X (μ m) (μ (m + 1))) ^ 2 +
            η * influenceFunction J b (μ m) (x_star m) + (J (μ m) - J μ_opt) := by
          rw [hvm_step]
          linarith [hsmooth]
      _ ≤ (L / (2 * b)) * (η ^ 2 * (tvDiam X b) ^ 2) +
            η * (J μ_opt - J (μ m)) + (J (μ m) - J μ_opt) := by
          have h1 := mul_le_mul_of_nonneg_left htv_sq hcoef_nn
          have h2 := mul_le_mul_of_nonneg_left hconv_gap hη0
          linarith
      _ = (1 - η) * (J (μ m) - J μ_opt) + (L / (2 * b)) * η ^ 2 * (tvDiam X b) ^ 2 := by
          ring
  have hind : ∀ m : ℕ, 1 ≤ m →
      J (μ m) - J μ_opt ≤ 2 * L * (tvDiam X b) ^ 2 / (b * ((m : ℝ) + 2)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h0 := hstep_gap 0
      have hzero : (1 - (2 : ℝ) / ((0 : ℕ) + 2)) = 0 := by norm_num
      rw [hzero, zero_mul, zero_add] at h0
      have hR_nn : 0 ≤ (tvDiam X b) ^ 2 := sq_nonneg _
      have hcomp : 0 + (L / (2 * b)) * (2 / ((0 : ℕ) + 2)) ^ 2 * (tvDiam X b) ^ 2 ≤
          2 * L * (tvDiam X b) ^ 2 / (b * (((1 : ℕ) : ℝ) + 2)) := by
        have hpos : 0 ≤ (L / b) * (tvDiam X b) ^ 2 := mul_nonneg (div_nonneg hL hb.le) hR_nn
        have h1 : (1 / 2 : ℝ) * ((L / b) * (tvDiam X b) ^ 2) ≤
            (2 / 3 : ℝ) * ((L / b) * (tvDiam X b) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
        have h2 : 0 + (L / (2 * b)) * (2 / ((0 : ℕ) + 2)) ^ 2 * (tvDiam X b) ^ 2 =
            (1 / 2 : ℝ) * ((L / b) * (tvDiam X b) ^ 2) := by
          norm_num; ring
        have h3 : 2 * L * (tvDiam X b) ^ 2 / (b * (((1 : ℕ) : ℝ) + 2)) =
            (2 / 3 : ℝ) * ((L / b) * (tvDiam X b) ^ 2) := by
          norm_num; ring
        linarith
      exact h0.trans hcomp
    | succ m hm ih =>
      have hm_step := hstep_gap m
      have h1m : 0 ≤ 1 - (2 : ℝ) / ((m : ℝ) + 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrec : (1 - 2 / ((m : ℝ) + 2)) * (2 * L * (tvDiam X b) ^ 2 / (b * ((m : ℝ) + 2))) +
            (L / (2 * b)) * (2 / ((m : ℝ) + 2)) ^ 2 * (tvDiam X b) ^ 2 ≤
          2 * L * (tvDiam X b) ^ 2 / (b * ((m + 1 : ℕ) + 2)) := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hm2 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
        have hdiff_alg :
            (2 * L * (tvDiam X b) ^ 2 / (b * ((m + 1 : ℕ) + 2))) -
              ((1 - 2 / ((m : ℝ) + 2)) * (2 * L * (tvDiam X b) ^ 2 / (b * ((m : ℝ) + 2))) +
                (L / (2 * b)) * (2 / ((m : ℝ) + 2)) ^ 2 * (tvDiam X b) ^ 2) =
            (2 * L * (tvDiam X b) ^ 2) / (b * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3)) := by
          push_cast
          field_simp [hb.ne', hm1.ne', hm2.ne']
          ring
        rw [← sub_nonneg, hdiff_alg]
        exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) (sq_nonneg _))
          (mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) hm2.le)
      exact hm_step.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih h1m) _).trans hrec)
  exact hind k hk

/-- Repaired general dFW convergence rate for any convex `L`-smooth functional `J` (without
assuming `IsSmoothFunctional`), holding with constant `4 * L * (tvDiam X b) ^ 2 / (b * (k + 2))`.
-/
theorem dFW_suboptimality_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J) (hcvx : IsConvexOnMeasures X b J)
    {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hdfw : IsDFWSequence X b J μ x_star)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures X b)
    {k : ℕ} (hk : 1 ≤ k) :
    J (μ k) - J μ_opt ≤ 4 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) := by
  have hsf2 : IsSmoothFunctional X b (2 * L) J := by
    intro μ₁ h₁ ν₁ h₂
    have hle := smoothFunctional_le_of_isLSmooth hb hsm h₁ h₂
    have heq : (2 * L) / (2 * b) = L / b := by
      field_simp [hb.ne']
    rwa [heq]
  have hres := dFW_suboptimality_le_of_isSmoothFunctional hb (mul_nonneg zero_le_two hsm.1)
    hsm.2.1 hcvx hsf2 hdfw hopt hk
  have heq2 : 2 * (2 * L) * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) =
      4 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) := by ring
  rwa [heq2] at hres

/-! ### Section 3.2: Fully-Corrective Frank-Wolfe Trajectories and Sufficient Decrease -/

/-- Fully-corrective Frank-Wolfe (fc-FW) trajectory without step-wise influence sign conditions:
given `μ 0 ∈ fixedMassMeasures X b` and `A 0 ⊆ fixedMassMeasures X b`, each step selects
`x_star k ∈ X`, expands `A (k + 1) = insert (b δ_{x_star k}) (A k)`, and minimizes `J` over
`measureConvexHull (A (k + 1))`. -/
@[expose] def IsFcFWTrajectory (X : Set Plane2) (b : ℝ) (J : Measure Plane2 → ℝ)
    (A : ℕ → Set (Measure Plane2)) (μ : ℕ → Measure Plane2)
    (x_star : ℕ → Plane2) : Prop :=
  μ 0 ∈ fixedMassMeasures X b ∧
    A 0 ⊆ fixedMassMeasures X b ∧
    ∀ k : ℕ, x_star k ∈ X ∧
      A (k + 1) = insert (scaledDirac b (x_star k)) (A k) ∧
      μ (k + 1) ∈ measureConvexHull (A (k + 1)) ∧
      ∀ ν ∈ measureConvexHull (A (k + 1)), J (μ (k + 1)) ≤ J ν

/-- Fully-corrective Frank-Wolfe (fc-FW) trajectory: given an initial active set `A 0` and
measure `μ 0 ∈ fixedMassMeasures X b`, each step chooses `x_star k ∈ X` with nonpositive
influence `h_{μ k}(x_star k) ≤ 0`, forms `A (k + 1) = insert (b δ_{x_star k}) (A k)`, and
minimizes `J` over `measureConvexHull (A (k + 1))`. -/
@[expose] def IsFcFWSequence (X : Set Plane2) (b : ℝ) (J : Measure Plane2 → ℝ)
    (A : ℕ → Set (Measure Plane2)) (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2) : Prop :=
  μ 0 ∈ fixedMassMeasures X b ∧
    A 0 ⊆ fixedMassMeasures X b ∧
    ∀ k : ℕ, x_star k ∈ X ∧
      influenceFunction J b (μ k) (x_star k) ≤ 0 ∧
      A (k + 1) = insert (scaledDirac b (x_star k)) (A k) ∧
      μ (k + 1) ∈ measureConvexHull (A (k + 1)) ∧
      ∀ ν ∈ measureConvexHull (A (k + 1)), J (μ (k + 1)) ≤ J ν

/-- Every `IsFcFWSequence` is an `IsFcFWTrajectory`. -/
theorem IsFcFWSequence.toTrajectory {X : Set Plane2} {b : ℝ} {J : Measure Plane2 → ℝ}
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star) :
    IsFcFWTrajectory X b J A μ x_star :=
  ⟨hfc.1, hfc.2.1, fun k ↦ ⟨(hfc.2.2 k).1, (hfc.2.2 k).2.2⟩⟩

/-- Equivalence between `IsFcFWSequence` and `IsFcFWTrajectory` paired with nonpositive influence
at all steps. -/
theorem isFcFWSequence_iff_trajectory {X : Set Plane2} {b : ℝ} {J : Measure Plane2 → ℝ}
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2} :
    IsFcFWSequence X b J A μ x_star ↔
      IsFcFWTrajectory X b J A μ x_star ∧
        ∀ k : ℕ, influenceFunction J b (μ k) (x_star k) ≤ 0 := by
  constructor
  · exact fun hfc ↦ ⟨hfc.toTrajectory, fun k ↦ (hfc.2.2 k).2.1⟩
  · rintro ⟨htraj, hnonpos⟩
    exact ⟨htraj.1, htraj.2.1, fun k ↦ ⟨(htraj.2.2 k).1, hnonpos k, (htraj.2.2 k).2⟩⟩

theorem isFcFWTrajectory_active_subset {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2}
    {x_star : ℕ → Plane2} (htraj : IsFcFWTrajectory X b J A μ x_star) (k : ℕ) :
    A k ⊆ fixedMassMeasures X b := by
  induction k with
  | zero => exact htraj.2.1
  | succ k ih =>
    obtain ⟨hx, hA, _, _⟩ := htraj.2.2 k
    rw [hA]
    exact insert_subset (scaledDirac_mem_fixedMassMeasures hb hx) ih

theorem isFcFWTrajectory_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2}
    {x_star : ℕ → Plane2} (htraj : IsFcFWTrajectory X b J A μ x_star) (k : ℕ) :
    μ k ∈ fixedMassMeasures X b := by
  rcases k with _ | k
  · exact htraj.1
  · obtain ⟨_, _, hmem, _⟩ := htraj.2.2 k
    exact mem_fixedMassMeasures_of_mem_measureConvexHull
      (isFcFWTrajectory_active_subset hb htraj (k + 1)) hmem

theorem isFcFWTrajectory_mem_measureConvexHull {X : Set Plane2} {b : ℝ}
    {J : Measure Plane2 → ℝ} {A : ℕ → Set (Measure Plane2)}
    {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star) (hinit : μ 0 ∈ measureConvexHull (A 0)) (k : ℕ) :
    μ k ∈ measureConvexHull (A k) := by
  rcases k with _ | k
  · exact hinit
  · exact (htraj.2.2 k).2.2.1

/-- An `IsFcFWTrajectory` whose selected points globally minimize `influenceFunction J b (μ k)`
over `X` automatically satisfies `IsFcFWSequence`. -/
theorem IsFcFWTrajectory.toSequence_of_isMinOn {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hmin_global : ∀ k : ℕ, ∀ x ∈ X,
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x) :
    IsFcFWSequence X b J A μ x_star :=
  isFcFWSequence_iff_trajectory.mpr ⟨htraj, fun k ↦
    influenceFunction_le_zero_of_isMinOn hb hJ
      (isFcFWTrajectory_mem_fixedMassMeasures hb htraj k) (htraj.2.2 k).1 (hmin_global k)⟩

theorem isFcFWSequence_active_subset {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2}
    {x_star : ℕ → Plane2} (hfc : IsFcFWSequence X b J A μ x_star) (k : ℕ) :
    A k ⊆ fixedMassMeasures X b :=
  isFcFWTrajectory_active_subset hb hfc.toTrajectory k

theorem isFcFWSequence_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2}
    {x_star : ℕ → Plane2} (hfc : IsFcFWSequence X b J A μ x_star) (k : ℕ) :
    μ k ∈ fixedMassMeasures X b :=
  isFcFWTrajectory_mem_fixedMassMeasures hb hfc.toTrajectory k

theorem isFcFWSequence_mem_measureConvexHull {X : Set Plane2} {b : ℝ}
    {J : Measure Plane2 → ℝ} {A : ℕ → Set (Measure Plane2)}
    {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star) (hinit : μ 0 ∈ measureConvexHull (A 0)) (k : ℕ) :
    μ k ∈ measureConvexHull (A k) :=
  isFcFWTrajectory_mem_measureConvexHull hfc.toTrajectory hinit k

/-- Single-step sufficient decrease for fully-corrective Frank-Wolfe: for any `L`-smooth `J`,
feasible `μ_k ∈ fixedMassMeasures X b` with `μ_k ∈ measureConvexHull A_k`, atom location `x_k ∈ X`
with `influenceFunction J b μ_k x_k ≤ 0`, and minimizer `μ_next` over
`measureConvexHull (insert (scaledDirac b x_k) A_k)`,
`J μ_next - J μ_k ≤ - min ((b / (2 * L * R^2)) * h_{μ_k}(x_k)^2) ((L * R^2) / (2 * b))`
unconditionally (without assuming `0 < tvDiam X b`). -/
theorem fcFW_step_sufficient_decrease {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A_k : Set (Measure Plane2)} {μ_k μ_next : Measure Plane2} {x_k : Plane2}
    (hμ : μ_k ∈ fixedMassMeasures X b) (hk : μ_k ∈ measureConvexHull A_k)
    (hx : x_k ∈ X) (hh0 : influenceFunction J b μ_k x_k ≤ 0)
    (hmin : ∀ ν ∈ measureConvexHull (insert (scaledDirac b x_k) A_k), J μ_next ≤ J ν) :
    J μ_next - J μ_k ≤
      - min ((b / (2 * L * (tvDiam X b) ^ 2)) * (influenceFunction J b μ_k x_k) ^ 2)
        ((L * (tvDiam X b) ^ 2) / (2 * b)) := by
  have hμk_next : μ_k ∈ measureConvexHull (insert (scaledDirac b x_k) A_k) :=
    measureConvexHull_mono (subset_insert _ _) hk
  rcases eq_or_lt_of_le (tvDiam_nonneg ⟨x_k, hx⟩ hb.le) with hR0 | hR
  · rw [← hR0]
    have hle : J μ_next ≤ J μ_k := hmin μ_k hμk_next
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      zero_mul, zero_div, min_self, neg_zero]
    linarith
  · have hdir := scaledDirac_mem_fixedMassMeasures hb.le hx
    have : IsFiniteMeasure μ_k := hμ.1
    have : IsFiniteMeasure (scaledDirac b x_k) := hdir.1
    have hdir_next : scaledDirac b x_k ∈ measureConvexHull (insert (scaledDirac b x_k) A_k) :=
      subset_measureConvexHull _ (mem_insert _ _)
    have hR_eq : tvDiam X b = b := tvDiam_eq_of_pos hb.le hR
    have hL : 0 ≤ L := hsm.1
    by_cases hL0 : L = 0
    · subst hL0
      have hle : J μ_next ≤ J μ_k := hmin μ_k hμk_next
      simp only [mul_zero, zero_mul, div_zero, zero_div, min_self, neg_zero]
      linarith
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      have h_abs_le : |influenceFunction J b μ_k x_k| ≤ L * b := by
        have hsm_pt := hsm.2.2 μ_k hμ (scaledDirac b x_k) hdir x_k hx
        rw [influenceFunction_scaledDirac_self, sub_zero] at hsm_pt
        have htv_le : tvDist X μ_k (scaledDirac b x_k) ≤ b :=
          (tvDist_le_tvDiam hμ hdir).trans_eq hR_eq
        exact hsm_pt.trans (mul_le_mul_of_nonneg_left htv_le hL)
      let h0 : ℝ := influenceFunction J b μ_k x_k
      let t0 : ℝ := -h0 / (L * b)
      have ht0_nonneg : 0 ≤ t0 := div_nonneg (neg_nonneg.mpr hh0) (mul_pos hL_pos hb).le
      have ht0_le_one : t0 ≤ 1 := by
        dsimp only [t0]
        rw [div_le_one (mul_pos hL_pos hb)]
        exact (neg_le_abs h0).trans h_abs_le
      have ht0_mem : t0 ∈ Icc (0 : ℝ) 1 := ⟨ht0_nonneg, ht0_le_one⟩
      have hconv_mem : convexCombMeasure t0 μ_k (scaledDirac b x_k) ∈
          measureConvexHull (insert (scaledDirac b x_k) A_k) :=
        convexCombMeasure_mem_measureConvexHull hμk_next hdir_next ht0_mem
      have hmin_le : J μ_next ≤ J (convexCombMeasure t0 μ_k (scaledDirac b x_k)) :=
        hmin _ hconv_mem
      let g : ℝ → ℝ := fun u ↦ J (convexCombMeasure u μ_k (scaledDirac b x_k))
      let g' : ℝ → ℝ := fun u ↦ b⁻¹ * (∫ x, influenceFunction J b
          (convexCombMeasure u μ_k (scaledDirac b x_k)) x ∂(scaledDirac b x_k) -
        ∫ x, influenceFunction J b
          (convexCombMeasure u μ_k (scaledDirac b x_k)) x ∂μ_k)
      have hg_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Icc (0 : ℝ) 1) u :=
        fun u hu ↦ hasDerivWithinAt_convexCombMeasure hb hsm.2.1 hμ hdir hu
      have hg_bound : ∀ u ∈ Ico (0 : ℝ) t0, g' u ≤ h0 + L * b * u := by
        intro u hu
        have hu_lt1 : u < 1 := lt_of_lt_of_le hu.2 ht0_le_one
        have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu_lt1.le⟩
        let μu := convexCombMeasure u μ_k (scaledDirac b x_k)
        have hμu : μu ∈ fixedMassMeasures X b :=
          convexCombMeasure_mem_fixedMassMeasures hμ hdir hu_mem
        have hg_eq : (1 - u) * g' u = influenceFunction J b μu x_k := by
          have hint_k := integrable_influenceFunction hb.le hsm.2.1 hμu hμ
          have hint_d := integrable_influenceFunction hb.le hsm.2.1 hμu hdir
          have hself := integral_influenceFunction_self hb.le hsm.2.1 hμu
          rw [integral_convexCombMeasure hu_mem hint_k hint_d] at hself
          obtain ⟨φ, hφ_meas, -, hdir_φ⟩ := hsm.2.1 μu hμu
          have hdirac_int : ∫ z, influenceFunction J b μu z ∂(scaledDirac b x_k) =
              b * influenceFunction J b μu x_k := by
            have h_ae : influenceFunction J b μu =ᵐ[scaledDirac b x_k]
                fun z ↦ b * φ z - ∫ w, φ w ∂μu := by
              have hXae : ∀ᵐ z ∂(scaledDirac b x_k), z ∈ X := ae_iff.mpr hdir.2.1
              filter_upwards [hXae] with z hz
              exact influenceFunction_eq_of_kernel hb.le hφ_meas hdir_φ hz
            have hmeas : StronglyMeasurable (fun z ↦ b * φ z - ∫ w, φ w ∂μu) :=
              ((measurable_const.mul hφ_meas).sub measurable_const).stronglyMeasurable
            rw [integral_congr_ae h_ae, scaledDirac_def, integral_smul_measure,
              integral_dirac' _ x_k hmeas, smul_eq_mul, ENNReal.toReal_ofReal hb.le,
              ← influenceFunction_eq_of_kernel hb.le hφ_meas hdir_φ hx]
          dsimp only [g', μu] at *
          have h1 : (1 - u) * (∫ z, influenceFunction J b μu z ∂(scaledDirac b x_k) -
              ∫ z, influenceFunction J b μu z ∂μ_k) =
              ∫ z, influenceFunction J b μu z ∂(scaledDirac b x_k) := by linarith
          rw [← mul_assoc, mul_comm (1 - u) b⁻¹, mul_assoc, h1, hdirac_int]
          field_simp [hb.ne']
        have hH_le : influenceFunction J b μu x_k ≤ h0 + L * b * u := by
          have hsm_u := hsm.2.2 μu hμu μ_k hμ x_k hx
          have : IsFiniteMeasure μu := hμu.1
          have htv_u : tvDist X μu μ_k = u * tvDist X μ_k (scaledDirac b x_k) :=
            tvDist_convexCombMeasure_left hu_mem
          have htv_b : tvDist X μ_k (scaledDirac b x_k) ≤ b :=
            (tvDist_le_tvDiam hμ hdir).trans_eq hR_eq
          have hdiff_le : influenceFunction J b μu x_k - h0 ≤ L * (u * b) := by
            have h1 := (le_abs_self (influenceFunction J b μu x_k - h0)).trans hsm_u
            rw [htv_u] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htv_b hu.1) hL)
          linarith
        have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu_lt1
        have hgu_le : g' u ≤ influenceFunction J b μu x_k := by
          have hH_nonpos : influenceFunction J b μu x_k ≤ 0 := by
            have hlin : h0 + L * b * u ≤ 0 := by
              have hmul : L * b * u ≤ L * b * t0 :=
                mul_le_mul_of_nonneg_left hu.2.le (mul_pos hL_pos hb).le
              have ht0_eq : L * b * t0 = -h0 := by
                dsimp only [t0]
                field_simp [hL_pos.ne', hb.ne']
              linarith
            exact hH_le.trans hlin
          have hg_nonpos : g' u ≤ 0 := by
            by_contra hg_pos
            push Not at hg_pos
            have := mul_pos h1mu_pos hg_pos
            linarith
          have hdiff : influenceFunction J b μu x_k - g' u = -(u * g' u) := by
            rw [← hg_eq]; ring
          have hnonneg : 0 ≤ -(u * g' u) :=
            neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hu.1 hg_nonpos)
          linarith
        exact hgu_le.trans hH_le
      let F : ℝ → ℝ := fun u ↦ g u - g 0 - (h0 * u + (1 / 2 : ℝ) * L * b * u ^ 2)
      have hF_deriv : ∀ u ∈ Ico (0 : ℝ) t0,
          HasDerivWithinAt F (g' u - (h0 + L * b * u)) (Ici u) u := by
        intro u hu
        have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, (lt_of_lt_of_le hu.2 ht0_le_one).le⟩
        have hg_r : HasDerivWithinAt g (g' u) (Ici u) u := by
          have hlt1 : u < 1 := lt_of_lt_of_le hu.2 ht0_le_one
          exact (hg_deriv u hu_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hu.1, hlt1⟩)
        have hq : HasDerivAt (fun s : ℝ ↦ h0 * s + (1 / 2 : ℝ) * L * b * s ^ 2)
            (h0 + L * b * u) u := by
          have hd1 : HasDerivAt (fun s : ℝ ↦ h0 * s) h0 u := by
            simpa using (hasDerivAt_id u).const_mul h0
          have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * L * b * s ^ 2) (L * b * u) u := by
            convert (hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * L * b) using 1
            ring
          exact hd1.add hd2
        exact (hg_r.sub_const (g 0)).sub hq.hasDerivWithinAt
      have hF_cont : ContinuousOn F (Icc (0 : ℝ) t0) := by
        intro u hu
        have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht0_le_one⟩
        have hg_c : ContinuousWithinAt g (Icc (0 : ℝ) t0) u :=
          (hg_deriv u hu_mem).continuousWithinAt.mono (Icc_subset_Icc_right ht0_le_one)
        have hq_c : ContinuousAt (fun s : ℝ ↦ h0 * s + (1 / 2 : ℝ) * L * b * s ^ 2) u := by
          fun_prop
        exact (hg_c.sub continuousWithinAt_const).sub hq_c.continuousWithinAt
      have hF_antitone : ∀ u ∈ Ico (0 : ℝ) t0, g' u - (h0 + L * b * u) ≤ 0 :=
        fun u hu ↦ sub_nonpos.mpr (hg_bound u hu)
      have hF_le : F t0 ≤ 0 := by
        have hF_0 : F 0 ≤ (0 : ℝ) := by simp [F]
        have hF_mono := image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv
          (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ)) hF_0
          continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ 0) hF_antitone
        exact hF_mono (right_mem_Icc.mpr ht0_nonneg)
      have hg_t0 : g t0 - g 0 ≤ h0 * t0 + (1 / 2 : ℝ) * L * b * t0 ^ 2 := by
        dsimp only [F] at hF_le
        linarith
      have hquad_eq : h0 * t0 + (1 / 2 : ℝ) * L * b * t0 ^ 2 =
          -((b / (2 * L * (tvDiam X b) ^ 2)) * h0 ^ 2) := by
        dsimp only [t0]
        rw [hR_eq]
        field_simp [hL_pos.ne', hb.ne']
        ring
      have hmin_eq : min ((b / (2 * L * (tvDiam X b) ^ 2)) * h0 ^ 2)
          ((L * (tvDiam X b) ^ 2) / (2 * b)) =
          (b / (2 * L * (tvDiam X b) ^ 2)) * h0 ^ 2 := by
        apply min_eq_left
        rw [hR_eq]
        have hsq_le : h0 ^ 2 ≤ (L * b) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hL_pos hb)]; exact h_abs_le)
        have hpos : 0 < b / (2 * L * b ^ 2) := by positivity
        calc (b / (2 * L * b ^ 2)) * h0 ^ 2 ≤ (b / (2 * L * b ^ 2)) * (L * b) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hpos.le
          _ = (L * b ^ 2) / (2 * b) := by
              field_simp [hL_pos.ne', hb.ne']
      rw [hmin_eq]
      have hg0_eq : g 0 = J μ_k := by simp [g]
      have hgt0_eq : g t0 = J (convexCombMeasure t0 μ_k (scaledDirac b x_k)) := rfl
      linarith

/-- Sufficient decrease along an `IsFcFWTrajectory` at any iteration `k` where
`μ k ∈ measureConvexHull (A k)` and `influenceFunction J b (μ k) (x_star k) ≤ 0` (without requiring
nonpositive influence at other iterations or `0 < tvDiam X b`). -/
theorem fcFW_trajectory_sufficient_decrease {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star) {k : ℕ}
    (hk : μ k ∈ measureConvexHull (A k))
    (hhk : influenceFunction J b (μ k) (x_star k) ≤ 0) :
    J (μ (k + 1)) - J (μ k) ≤
      - min ((b / (2 * L * (tvDiam X b) ^ 2)) * (influenceFunction J b (μ k) (x_star k)) ^ 2)
        ((L * (tvDiam X b) ^ 2) / (2 * b)) := by
  obtain ⟨hx, hA, _, hmin⟩ := htraj.2.2 k
  exact fcFW_step_sufficient_decrease hb hsm
    (isFcFWTrajectory_mem_fixedMassMeasures hb.le htraj k) hk hx hhk (hA ▸ hmin)

/-- Sufficient decrease for `IsFcFWSequence` under the active-hull membership condition
`μ k ∈ measureConvexHull (A k)` (which holds automatically for all `k ≥ 1` and at `k = 0` when
`μ 0 ∈ measureConvexHull (A 0)`), unconditionally without `0 < tvDiam X b`. -/
theorem fcFW_sufficient_decrease {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star) {k : ℕ} (hk : μ k ∈ measureConvexHull (A k)) :
    J (μ (k + 1)) - J (μ k) ≤
      - min ((b / (2 * L * (tvDiam X b) ^ 2)) * (influenceFunction J b (μ k) (x_star k)) ^ 2)
        ((L * (tvDiam X b) ^ 2) / (2 * b)) :=
  fcFW_trajectory_sufficient_decrease hb hsm hfc.toTrajectory hk (hfc.2.2 k).2.1

/-! ### Section 3.2: Convergence and Complexity of Fully-Corrective Frank-Wolfe -/

/-- Unconditional monotonicity for `k ≥ 1` and convergence of the full objective sequence
`{J (μ k)}` along any `IsFcFWTrajectory` bounded below on `fixedMassMeasures X b` (valid for
arbitrary initial active sets, including `A 0 = ∅`). -/
theorem fcFW_trajectory_tendsto_objective {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ}
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Antitone (fun k : ℕ ↦ J (μ (k + 1))) ∧
      Tendsto (fun k ↦ J (μ k)) atTop (𝓝 (⨅ k : ℕ, J (μ (k + 1)))) := by
  have hanti : Antitone (fun k : ℕ ↦ J (μ (k + 1))) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk1 : μ (k + 1) ∈ measureConvexHull (A (k + 1)) := (htraj.2.2 k).2.2.1
    obtain ⟨_, hA, _, hmin⟩ := htraj.2.2 (k + 1)
    exact hmin (μ (k + 1)) (hA ▸ measureConvexHull_mono (subset_insert _ _) hk1)
  have htail : Tendsto (fun k : ℕ ↦ J (μ (k + 1))) atTop (𝓝 (⨅ k : ℕ, J (μ (k + 1)))) :=
    tendsto_atTop_ciInf hanti ⟨J_lb, by
      rintro _ ⟨k, rfl⟩
      exact hlb (μ (k + 1)) (isFcFWTrajectory_mem_fixedMassMeasures hb htraj (k + 1))⟩
  exact ⟨hanti, (tendsto_add_atTop_iff_nat 1).mp htail⟩

/-- Unconditional monotonicity for `k ≥ 1` and convergence of `{J (μ k)}` for `IsFcFWSequence`
without any initialization restriction on `A 0`. -/
theorem fcFW_tendsto_objective {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ}
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Antitone (fun k : ℕ ↦ J (μ (k + 1))) ∧
      Tendsto (fun k ↦ J (μ k)) atTop (𝓝 (⨅ k : ℕ, J (μ (k + 1)))) :=
  fcFW_trajectory_tendsto_objective hb hfc.toTrajectory hlb

/-- Full-sequence monotonicity from `k = 0` and convergence of `{J (μ k)}` when initialized with
`μ 0 ∈ measureConvexHull (A 0)` (such as `A 0 = {μ 0}`). -/
theorem fcFW_tendsto_objective_of_mem_init {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ}
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star) (hinit : μ 0 ∈ measureConvexHull (A 0))
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Antitone (fun k ↦ J (μ k)) ∧
      Tendsto (fun k ↦ J (μ k)) atTop (𝓝 (⨅ k : ℕ, J (μ k))) := by
  have hanti : Antitone (fun k ↦ J (μ k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    obtain ⟨_, _, hA, _, hmin⟩ := hfc.2.2 k
    have hk := isFcFWSequence_mem_measureConvexHull hfc hinit k
    exact hmin (μ k) (hA ▸ measureConvexHull_mono (subset_insert _ _) hk)
  refine ⟨hanti, tendsto_atTop_ciInf hanti ⟨J_lb, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact hlb (μ k) (isFcFWSequence_mem_fixedMassMeasures hb hfc k)

private lemma fcFW_trajectory_sq_influence_succ_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star) {m : ℕ}
    (hhm : influenceFunction J b (μ (m + 1)) (x_star (m + 1)) ≤ 0) :
    (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 ≤
      (2 * L * (tvDiam X b) ^ 2 / b) * (J (μ (m + 1)) - J (μ (m + 2))) := by
  have hμm := isFcFWTrajectory_mem_fixedMassMeasures hb.le htraj (m + 1)
  have hx := (htraj.2.2 (m + 1)).1
  have hdir := scaledDirac_mem_fixedMassMeasures hb.le hx
  have : IsFiniteMeasure (μ (m + 1)) := hμm.1
  have : IsFiniteMeasure (scaledDirac b (x_star (m + 1))) := hdir.1
  rcases eq_or_lt_of_le (tvDiam_nonneg ⟨x_star (m + 1), hx⟩ hb.le) with hR0 | hR
  · have htv0 : tvDist X (μ (m + 1)) (scaledDirac b (x_star (m + 1))) = 0 :=
      le_antisymm ((tvDist_le_tvDiam hμm hdir).trans_eq hR0.symm) (tvDist_nonneg X _ _)
    have hsm_pt := hsm.2.2 (μ (m + 1)) hμm (scaledDirac b (x_star (m + 1))) hdir
      (x_star (m + 1)) hx
    rw [influenceFunction_scaledDirac_self, sub_zero, htv0, mul_zero, abs_nonpos_iff] at hsm_pt
    rw [hsm_pt, ← hR0]
    simp
  · by_cases hL0 : L = 0
    · subst hL0
      have hsm_pt := hsm.2.2 (μ (m + 1)) hμm (scaledDirac b (x_star (m + 1))) hdir
        (x_star (m + 1)) hx
      rw [influenceFunction_scaledDirac_self, sub_zero, zero_mul, abs_nonpos_iff] at hsm_pt
      rw [hsm_pt]
      simp
    · have hL_pos : 0 < L := lt_of_le_of_ne hsm.1 (Ne.symm hL0)
      have hR_eq : tvDiam X b = b := tvDiam_eq_of_pos hb.le hR
      have hm1 : μ (m + 1) ∈ measureConvexHull (A (m + 1)) := (htraj.2.2 m).2.2.1
      have hdec := fcFW_trajectory_sufficient_decrease hb hsm htraj hm1 hhm
      have h_abs_le : |influenceFunction J b (μ (m + 1)) (x_star (m + 1))| ≤ L * b := by
        have hsm_pt := hsm.2.2 (μ (m + 1)) hμm (scaledDirac b (x_star (m + 1))) hdir
          (x_star (m + 1)) hx
        rw [influenceFunction_scaledDirac_self, sub_zero] at hsm_pt
        have htv_le : tvDist X (μ (m + 1)) (scaledDirac b (x_star (m + 1))) ≤ b :=
          (tvDist_le_tvDiam hμm hdir).trans_eq hR_eq
        exact hsm_pt.trans (mul_le_mul_of_nonneg_left htv_le hsm.1)
      have hmin_eq : min ((b / (2 * L * (tvDiam X b) ^ 2)) *
            (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2)
          ((L * (tvDiam X b) ^ 2) / (2 * b)) =
          (b / (2 * L * (tvDiam X b) ^ 2)) *
            (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 := by
        apply min_eq_left
        rw [hR_eq]
        have hsq_le : (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 ≤ (L * b) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hL_pos hb)]; exact h_abs_le)
        have hpos : 0 < b / (2 * L * b ^ 2) := by positivity
        calc (b / (2 * L * b ^ 2)) * (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2
            ≤ (b / (2 * L * b ^ 2)) * (L * b) ^ 2 := mul_le_mul_of_nonneg_left hsq_le hpos.le
          _ = (L * b ^ 2) / (2 * b) := by field_simp [hL_pos.ne', hb.ne']
      rw [hmin_eq] at hdec
      have hstep : (b / (2 * L * (tvDiam X b) ^ 2)) *
          (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 ≤
          J (μ (m + 1)) - J (μ (m + 2)) := by linarith
      have hc_nn : 0 ≤ 2 * L * (tvDiam X b) ^ 2 / b := by positivity
      calc (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2
          = (2 * L * (tvDiam X b) ^ 2 / b) * ((b / (2 * L * (tvDiam X b) ^ 2)) *
              (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2) := by
              rw [hR_eq]; field_simp [hL_pos.ne', hb.ne']
        _ ≤ (2 * L * (tvDiam X b) ^ 2 / b) * (J (μ (m + 1)) - J (μ (m + 2))) :=
              mul_le_mul_of_nonneg_left hstep hc_nn

private lemma fcFW_trajectory_sum_range_sq_influence_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ k ≥ 1, influenceFunction J b (μ k) (x_star k) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) (N : ℕ) :
    ∑ m ∈ Finset.range N, (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 ≤
      2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / b := by
  have hc_nn : 0 ≤ 2 * L * (tvDiam X b) ^ 2 / b :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hsm.1) (sq_nonneg _)) hb.le
  have hsum_step : ∑ m ∈ Finset.range N,
      (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 ≤
      ∑ m ∈ Finset.range N,
        (2 * L * (tvDiam X b) ^ 2 / b) * (J (μ (m + 1)) - J (μ (m + 2))) :=
    Finset.sum_le_sum fun m _ ↦
      fcFW_trajectory_sq_influence_succ_le hb hsm htraj (hnonpos (m + 1) (Nat.le_add_left 1 m))
  rw [← Finset.mul_sum,
    Finset.sum_range_sub' (fun m ↦ J (μ (m + 1))) N] at hsum_step
  have hlb_N : J_lb ≤ J (μ (N + 1)) :=
    hlb (μ (N + 1)) (isFcFWTrajectory_mem_fixedMassMeasures hb.le htraj (N + 1))
  calc ∑ m ∈ Finset.range N, (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2
      ≤ (2 * L * (tvDiam X b) ^ 2 / b) * (J (μ 1) - J (μ (N + 1))) := hsum_step
    _ ≤ (2 * L * (tvDiam X b) ^ 2 / b) * (J (μ 1) - J_lb) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_nn
    _ = 2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / b := by ring

/-- Square-summability (`ℓ²`) of the selected influence sequence along an `IsFcFWTrajectory`
satisfying `h_{μ_k}(x_star k) ≤ 0` for all `k ≥ 1`. -/
theorem fcFW_trajectory_summable_sq_influence {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ k ≥ 1, influenceFunction J b (μ k) (x_star k) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Summable (fun k : ℕ ↦ (influenceFunction J b (μ k) (x_star k)) ^ 2) := by
  have htail : Summable (fun m : ℕ ↦ (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (fcFW_trajectory_sum_range_sq_influence_le hb hsm htraj hnonpos hlb)
  exact (summable_nat_add_iff 1).mp htail

/-- Square-summability (`ℓ²`) of the selected influence sequence along any `IsFcFWSequence`. -/
theorem fcFW_summable_sq_influence {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Summable (fun k : ℕ ↦ (influenceFunction J b (μ k) (x_star k)) ^ 2) :=
  fcFW_trajectory_summable_sq_influence hb hsm hfc.toTrajectory
    (fun k _ ↦ (hfc.2.2 k).2.1) hlb

/-- Quantitative `ℓ²` tail bound `∑' k, h_{μ_{k+1}}(x_star (k+1))^2 ≤ 2 L R^2 (J(μ_1) - J_lb) / b`
along an `IsFcFWTrajectory` with nonpositive influences for `k ≥ 1`. -/
theorem fcFW_trajectory_tsum_sq_influence_tail_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ k ≥ 1, influenceFunction J b (μ k) (x_star k) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    ∑' k : ℕ, (influenceFunction J b (μ (k + 1)) (x_star (k + 1))) ^ 2 ≤
      2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / b := by
  have htail : Summable (fun m : ℕ ↦ (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2) :=
    (summable_nat_add_iff 1).mpr
      (fcFW_trajectory_summable_sq_influence hb hsm htraj hnonpos hlb)
  exact htail.tsum_le_of_sum_range_le
    (fcFW_trajectory_sum_range_sq_influence_le hb hsm htraj hnonpos hlb)

/-- Quantitative `ℓ²` tail bound `∑' k, h_{μ_{k+1}}(x_star (k+1))^2 ≤ 2 L R^2 (J(μ_1) - J_lb) / b`
along any `IsFcFWSequence`. -/
theorem fcFW_tsum_sq_influence_tail_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    ∑' k : ℕ, (influenceFunction J b (μ (k + 1)) (x_star (k + 1))) ^ 2 ≤
      2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / b :=
  fcFW_trajectory_tsum_sq_influence_tail_le hb hsm hfc.toTrajectory
    (fun k _ ↦ (hfc.2.2 k).2.1) hlb

/-- Convergence of influence values to zero along an `IsFcFWTrajectory` assuming
`h_{μ_k}(x_star k) ≤ 0` for `k ≥ 1` (without requiring `0 < tvDiam X b` or `A 0` restrictions). -/
theorem fcFW_trajectory_tendsto_influence_zero {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ k ≥ 1, influenceFunction J b (μ k) (x_star k) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Tendsto (fun k ↦ influenceFunction J b (μ k) (x_star k)) atTop (𝓝 0) := by
  have hsq_tend : Tendsto (fun k : ℕ ↦ (influenceFunction J b (μ k) (x_star k)) ^ 2)
      atTop (𝓝 0) :=
    (fcFW_trajectory_summable_sq_influence hb hsm htraj hnonpos hlb).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simp only [Real.sqrt_zero] at hsqrt
  have habs : Tendsto (fun k : ℕ ↦ |influenceFunction J b (μ k) (x_star k)|) atTop (𝓝 0) :=
    hsqrt.congr fun k ↦ by simp [Real.sqrt_sq_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

/-- Convergence of influence values to zero in fc-FW: for any `L`-smooth `J` bounded below on
`fixedMassMeasures X b`, `h_{μ_k}(x_star k) → 0` as `k → ∞` unconditionally (without requiring
`0 < tvDiam X b` or any initialization restriction on `A 0`). -/
theorem fcFW_tendsto_influence_zero {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    Tendsto (fun k ↦ influenceFunction J b (μ k) (x_star k)) atTop (𝓝 0) :=
  fcFW_trajectory_tendsto_influence_zero hb hsm hfc.toTrajectory
    (fun k _ ↦ (hfc.2.2 k).2.1) hlb

/-- Sublinear `O(1 / √k)` rate for minimum absolute influence along an `IsFcFWTrajectory`
with `h_{μ_m}(x_star m) ≤ 0` for `m ≥ 1` (unconditionally without `0 < tvDiam X b`): for any
`k ≥ 1`, `min_{1 ≤ i ≤ k} |h_{μ_i}(x_star i)| ≤ √(2 L R^2 (J(μ_1) - J_lb) / (b k))`. -/
theorem fcFW_trajectory_min_abs_influence_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ m ≥ 1, influenceFunction J b (μ m) (x_star m) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ i ∈ Finset.Icc 1 k,
      |influenceFunction J b (μ i) (x_star i)| ≤
        Real.sqrt (2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / (b * (k : ℝ))) := by
  have hsum_Icc : ∑ j ∈ Finset.Icc 1 k, (influenceFunction J b (μ j) (x_star j)) ^ 2 ≤
      2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / b := by
    have hbij : ∑ j ∈ Finset.Icc 1 k, (influenceFunction J b (μ j) (x_star j)) ^ 2 =
        ∑ m ∈ Finset.range k, (influenceFunction J b (μ (m + 1)) (x_star (m + 1))) ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Nat.sub_add_cancel hj.1]
    rw [hbij]
    exact fcFW_trajectory_sum_range_sq_influence_le hb hsm htraj hnonpos hlb k
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image (Finset.Icc 1 k)
    (fun j ↦ (influenceFunction J b (μ j) (x_star j)) ^ 2) hne
  refine ⟨i, hi_mem, ?_⟩
  have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by
    rw [Nat.card_Icc]
    simp
  have hmin_sum : (k : ℝ) * (influenceFunction J b (μ i) (x_star i)) ^ 2 ≤
      ∑ j ∈ Finset.Icc 1 k, (influenceFunction J b (μ j) (x_star j)) ^ 2 := by
    have hle := Finset.sum_le_sum fun j hj ↦ hi_min j hj
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hle
    exact hle
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsq_le : (influenceFunction J b (μ i) (x_star i)) ^ 2 ≤
      2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / (b * (k : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hb hk_pos)]
    have h1 := hmin_sum.trans hsum_Icc
    rw [le_div_iff₀ hb] at h1
    linarith [show (influenceFunction J b (μ i) (x_star i)) ^ 2 * (b * (k : ℝ)) =
      (k : ℝ) * (influenceFunction J b (μ i) (x_star i)) ^ 2 * b by ring]
  calc |influenceFunction J b (μ i) (x_star i)|
      = Real.sqrt ((influenceFunction J b (μ i) (x_star i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / (b * (k : ℝ))) :=
        Real.sqrt_le_sqrt hsq_le

/-- Sublinear `O(1 / √k)` rate for minimum absolute influence in fc-FW (without `0 < tvDiam X b`):
for any `k ≥ 1`, `min_{1 ≤ i ≤ k} |h_{μ_i}(x_star i)| ≤ √(2 L R^2 (J(μ_1) - J_lb) / (b k))`. -/
theorem fcFW_min_abs_influence_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ i ∈ Finset.Icc 1 k,
      |influenceFunction J b (μ i) (x_star i)| ≤
        Real.sqrt (2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / (b * (k : ℝ))) :=
  fcFW_trajectory_min_abs_influence_le hb hsm hfc.toTrajectory
    (fun m _ ↦ (hfc.2.2 m).2.1) hlb hk

/-- Explicit `Finset.inf'` bound on the minimum absolute influence value over `{1, ..., n}` along
an `IsFcFWTrajectory` with `h_{μ_k}(x_star k) ≤ 0` for `k ≥ 1` (without `0 < tvDiam X b`). -/
theorem fcFW_trajectory_inf'_abs_influence_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ k ≥ 1, influenceFunction J b (μ k) (x_star k) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν)
    {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ |influenceFunction J b (μ k) (x_star k)|) ≤
      (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt ((2 * L * (tvDiam X b) ^ 2 / b) * (J (μ 1) - J_lb)) := by
  obtain ⟨i, hi_mem, hi_le⟩ := fcFW_trajectory_min_abs_influence_le hb hsm htraj hnonpos hlb hn
  have hgap_nn : 0 ≤ J (μ 1) - J_lb :=
    sub_nonneg.mpr (hlb (μ 1) (isFcFWTrajectory_mem_fixedMassMeasures hb.le htraj 1))
  have hnum_nn : 0 ≤ (2 * L * (tvDiam X b) ^ 2 / b) * (J (μ 1) - J_lb) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hsm.1) (sq_nonneg _)) hb.le) hgap_nn
  rw [(by ring : 2 * L * (tvDiam X b) ^ 2 * (J (μ 1) - J_lb) / (b * (n : ℝ)) =
    ((2 * L * (tvDiam X b) ^ 2 / b) * (J (μ 1) - J_lb)) / (n : ℝ)),
    Real.sqrt_div hnum_nn] at hi_le
  exact (Finset.inf'_le _ hi_mem).trans (hi_le.trans_eq (by ring))

/-- Explicit `Finset.inf'` bound on the minimum absolute influence value over `{1, ..., n}` along
an `IsFcFWSequence`:
`min_{1 ≤ k ≤ n} |h_{μ_k}(x_star k)| ≤ (1 / √n) √((2 L R² / b) (J(μ_1) - J_lb))`. -/
theorem fcFW_inf'_abs_influence_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν)
    {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ |influenceFunction J b (μ k) (x_star k)|) ≤
      (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt ((2 * L * (tvDiam X b) ^ 2 / b) * (J (μ 1) - J_lb)) :=
  fcFW_trajectory_inf'_abs_influence_le hb hsm hfc.toTrajectory
    (fun k _ ↦ (hfc.2.2 k).2.1) hlb hn

/-- Under `L`-smoothness with `0 < L`, `0 < tvDiam X b`, and `h_{μ_k}(x_star k) ≤ 0` for `k ≥ 1`,
an `IsFcFWTrajectory` enters the strict threshold `|h_{μ_{k₀}}(x_star k₀)| < L R² / b` at some
positive iteration `k₀ > 0`. -/
theorem fcFW_trajectory_exists_abs_influence_lt {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    (hL : 0 < L) (hR : 0 < tvDiam X b) {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hnonpos : ∀ k ≥ 1, influenceFunction J b (μ k) (x_star k) ≤ 0)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    ∃ k₀ > 0, |influenceFunction J b (μ k₀) (x_star k₀)| < L * (tvDiam X b) ^ 2 / b := by
  have htend : Tendsto (fun k ↦ |influenceFunction J b (μ k) (x_star k)|) atTop (𝓝 0) := by
    simpa using (fcFW_trajectory_tendsto_influence_zero hb hsm htraj hnonpos hlb).abs
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend).2 (L * (tvDiam X b) ^ 2 / b) (by positivity))
  exact ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), hN _ (le_max_left N 1)⟩

/-- Under `L`-smoothness with `0 < L` and `0 < tvDiam X b`, an `IsFcFWSequence` enters the strict
threshold `|h_{μ_{k₀}}(x_star k₀)| < L R² / b` at some positive iteration `k₀ > 0`. -/
theorem fcFW_exists_abs_influence_lt {X : Set Plane2} {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hR : 0 < tvDiam X b) {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) :
    ∃ k₀ > 0, |influenceFunction J b (μ k₀) (x_star k₀)| < L * (tvDiam X b) ^ 2 / b :=
  fcFW_trajectory_exists_abs_influence_lt hb hL hR hsm hfc.toTrajectory
    (fun k _ ↦ (hfc.2.2 k).2.1) hlb

/-- Sublinear `O(1 / k)` objective convergence rate for an `IsFcFWTrajectory` when each iteration
selects a global minimizer of `influenceFunction` over `X` and `J` satisfies
`IsSmoothFunctional X b L J`. -/
theorem fcFW_trajectory_suboptimality_le_of_isSmoothFunctional {X : Set Plane2} {b L : ℝ}
    (hb : 0 < b) (hL : 0 ≤ L) {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    (hcvx : IsConvexOnMeasures X b J) (hsf : IsSmoothFunctional X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hmin_global : ∀ k : ℕ, ∀ x ∈ X,
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures X b)
    {k : ℕ} (hk : 1 ≤ k) :
    J (μ k) - J μ_opt ≤ 2 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) := by
  have hη_mem : ∀ m : ℕ, (2 : ℝ) / ((m : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := fun m ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have hcand_step : ∀ m : ℕ,
      J (convexCombMeasure (2 / ((m : ℝ) + 2)) (μ m) (scaledDirac b (x_star m))) - J μ_opt ≤
        (1 - 2 / ((m : ℝ) + 2)) * (J (μ m) - J μ_opt) +
          (L / (2 * b)) * (2 / ((m : ℝ) + 2)) ^ 2 * (tvDiam X b) ^ 2 := by
    intro m
    have hμm := isFcFWTrajectory_mem_fixedMassMeasures hb.le htraj m
    have hx := (htraj.2.2 m).1
    have hdir := scaledDirac_mem_fixedMassMeasures hb.le hx
    let η : ℝ := 2 / ((m : ℝ) + 2)
    let ν_cand : Measure Plane2 := convexCombMeasure η (μ m) (scaledDirac b (x_star m))
    have hcand_mem := convexCombMeasure_mem_fixedMassMeasures hμm hdir (hη_mem m)
    have hvm_step : vonMisesDeriv J (μ m) ν_cand =
        η * influenceFunction J b (μ m) (x_star m) := by
      rw [vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb hJ hμm hcand_mem,
        integral_convexCombMeasure (hη_mem m) (integrable_influenceFunction hb.le hJ hμm hμm)
          (integrable_influenceFunction hb.le hJ hμm hdir),
        integral_influenceFunction_self hb.le hJ hμm, mul_zero, zero_add]
      obtain ⟨φ, hφ_meas, -, hdir_φ⟩ := hJ (μ m) hμm
      have h_ae : influenceFunction J b (μ m) =ᵐ[scaledDirac b (x_star m)]
          fun z ↦ b * φ z - ∫ w, φ w ∂(μ m) := by
        filter_upwards [ae_iff.mpr hdir.2.1] with z hz
        exact influenceFunction_eq_of_kernel hb.le hφ_meas hdir_φ hz
      rw [integral_congr_ae h_ae, scaledDirac_def, integral_smul_measure,
        integral_dirac' (fun z ↦ b * φ z - ∫ w, φ w ∂(μ m)) (x_star m)
          (((measurable_const.mul hφ_meas).sub measurable_const).stronglyMeasurable),
        smul_eq_mul, ENNReal.toReal_ofReal hb.le,
        ← influenceFunction_eq_of_kernel hb.le hφ_meas hdir_φ hx]
      dsimp [η]; field_simp [hb.ne']
    have hconv_gap : influenceFunction J b (μ m) (x_star m) ≤ J μ_opt - J (μ m) := by
      obtain ⟨φ, -, -, hdir_φ⟩ := hJ (μ m) hμm
      have hlim := hdir_φ μ_opt hopt
      have hvm_opt_le : vonMisesDeriv J (μ m) μ_opt ≤ J μ_opt - J (μ m) := by
        rw [hlim.vonMisesDeriv_eq]
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [div_le_iff₀ ht.1]
        linarith [hcvx (μ m) hμm μ_opt hopt t ⟨ht.1.le, ht.2.le⟩]
      obtain ⟨_, hvm_eq, hvm_min⟩ := scaledDirac_isMinOn_vonMisesDeriv hb hJ hμm hx (hmin_global m)
      exact (hvm_eq ▸ hvm_min μ_opt hopt).trans hvm_opt_le
    have : IsFiniteMeasure (μ m) := hμm.1
    have : IsFiniteMeasure (scaledDirac b (x_star m)) := hdir.1
    have : IsFiniteMeasure ν_cand := hcand_mem.1
    have htv_step : tvDist X (μ m) ν_cand ≤ η * tvDiam X b := by
      dsimp [ν_cand]
      rw [tvDist_comm, tvDist_convexCombMeasure_left (hη_mem m)]
      exact mul_le_mul_of_nonneg_left (tvDist_le_tvDiam hμm hdir) (hη_mem m).1
    have htv_sq : (tvDist X (μ m) ν_cand) ^ 2 ≤ η ^ 2 * (tvDiam X b) ^ 2 :=
      (sq_le_sq' (by linarith [tvDist_nonneg X (μ m) ν_cand]) htv_step).trans_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_left htv_sq (div_nonneg hL (by positivity) : 0 ≤ L / (2 * b))
    have h2 := mul_le_mul_of_nonneg_left hconv_gap (hη_mem m).1
    have hsmooth := hsf (μ m) hμm ν_cand hcand_mem
    rw [hvm_step] at hsmooth
    linarith
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 := hcand_step 0
    rw [(by norm_num : (2 : ℝ) / ((0 : ℕ) + 2) = 1), convexCombMeasure_one,
      sub_self, zero_mul, zero_add] at h0
    obtain ⟨_, hA1, _, hmin1⟩ := htraj.2.2 0
    have hμ1_le : J (μ 1) ≤ J (scaledDirac b (x_star 0)) :=
      hmin1 _ (hA1 ▸ subset_measureConvexHull _ (mem_insert _ _))
    have hcomp : 0 ≤ 2 * L * (tvDiam X b) ^ 2 / (b * (((1 : ℕ) : ℝ) + 2)) -
        (L / (2 * b)) * 1 ^ 2 * (tvDiam X b) ^ 2 := by
      rw [(by norm_num; field_simp [hb.ne']; ring :
        2 * L * (tvDiam X b) ^ 2 / (b * (((1 : ℕ) : ℝ) + 2)) -
          (L / (2 * b)) * 1 ^ 2 * (tvDiam X b) ^ 2 =
          (L * (tvDiam X b) ^ 2) / (6 * b))]
      exact div_nonneg (mul_nonneg hL (sq_nonneg _)) (by positivity)
    linarith
  | succ k_idx hk_idx ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hk_idx
    let n_idx : ℕ := m' + 1
    obtain ⟨_, hA_next, _, hmin_next⟩ := htraj.2.2 n_idx
    have hμ_next : μ n_idx ∈ measureConvexHull (A (n_idx + 1)) :=
      hA_next ▸ measureConvexHull_mono (subset_insert _ _) (htraj.2.2 m').2.2.1
    have hdir_next : scaledDirac b (x_star n_idx) ∈ measureConvexHull (A (n_idx + 1)) :=
      hA_next ▸ subset_measureConvexHull _ (mem_insert _ _)
    have hμ_le_cand := hmin_next _
      (convexCombMeasure_mem_measureConvexHull hμ_next hdir_next (hη_mem n_idx))
    have hm_step := (sub_le_sub_right hμ_le_cand _).trans (hcand_step n_idx)
    have hrec : (1 - 2 / ((n_idx : ℝ) + 2)) *
        (2 * L * (tvDiam X b) ^ 2 / (b * ((n_idx : ℝ) + 2))) +
        (L / (2 * b)) * (2 / ((n_idx : ℝ) + 2)) ^ 2 * (tvDiam X b) ^ 2 ≤
        2 * L * (tvDiam X b) ^ 2 / (b * (((n_idx + 1 : ℕ) : ℝ) + 2)) := by
      have hm1 : (0 : ℝ) < (n_idx : ℝ) + 2 := by positivity
      have hm2 : (0 : ℝ) < (n_idx : ℝ) + 3 := by positivity
      rw [← sub_nonneg, (by push_cast; field_simp [hb.ne', hm1.ne', hm2.ne']; ring :
        2 * L * (tvDiam X b) ^ 2 / (b * (((n_idx + 1 : ℕ) : ℝ) + 2)) -
          ((1 - 2 / ((n_idx : ℝ) + 2)) * (2 * L * (tvDiam X b) ^ 2 / (b * ((n_idx : ℝ) + 2))) +
            (L / (2 * b)) * (2 / ((n_idx : ℝ) + 2)) ^ 2 * (tvDiam X b) ^ 2) =
          (2 * L * (tvDiam X b) ^ 2) / (b * ((n_idx : ℝ) + 2) ^ 2 * ((n_idx : ℝ) + 3)))]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) (sq_nonneg _)) (by positivity)
    exact hm_step.trans ((add_le_add
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hη_mem n_idx).2)) le_rfl).trans hrec)

/-- Sublinear `O(1 / k)` objective convergence rate for fully-corrective Frank-Wolfe when each
iteration selects a global minimizer of `influenceFunction` over `X` and `J` satisfies
`IsSmoothFunctional X b L J`. -/
theorem fcFW_suboptimality_le_of_isSmoothFunctional {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    (hL : 0 ≤ L) {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    (hcvx : IsConvexOnMeasures X b J) (hsf : IsSmoothFunctional X b L J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    (hmin_global : ∀ k : ℕ, ∀ x ∈ X,
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures X b)
    {k : ℕ} (hk : 1 ≤ k) :
    J (μ k) - J μ_opt ≤ 2 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) :=
  fcFW_trajectory_suboptimality_le_of_isSmoothFunctional hb hL hJ hcvx hsf hfc.toTrajectory
    hmin_global hopt hk

/-- General `O(1 / k)` objective convergence rate for an `IsFcFWTrajectory` under
`IsLSmooth X b L J` and convexity when global influence minimizers are used at each step. -/
theorem fcFW_trajectory_suboptimality_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J) (hcvx : IsConvexOnMeasures X b J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory X b J A μ x_star)
    (hmin_global : ∀ k : ℕ, ∀ x ∈ X,
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures X b)
    {k : ℕ} (hk : 1 ≤ k) :
    J (μ k) - J μ_opt ≤ 4 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) := by
  have hsf2 : IsSmoothFunctional X b (2 * L) J := fun μ₁ h₁ ν₁ h₂ ↦ by
    simpa [(by field_simp [hb.ne'] : (2 * L) / (2 * b) = L / b)] using
      smoothFunctional_le_of_isLSmooth hb hsm h₁ h₂
  simpa [mul_assoc] using (fcFW_trajectory_suboptimality_le_of_isSmoothFunctional hb
    (mul_nonneg zero_le_two hsm.1) hsm.2.1 hcvx hsf2 htraj hmin_global hopt hk).trans_eq (by ring)

/-- General `O(1 / k)` objective convergence rate for fully-corrective Frank-Wolfe under
`IsLSmooth X b L J` and convexity when global influence minimizers are used at each step. -/
theorem fcFW_suboptimality_le {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J) (hcvx : IsConvexOnMeasures X b J)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence X b J A μ x_star)
    (hmin_global : ∀ k : ℕ, ∀ x ∈ X,
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures X b)
    {k : ℕ} (hk : 1 ≤ k) :
    J (μ k) - J μ_opt ≤ 4 * L * (tvDiam X b) ^ 2 / (b * ((k : ℝ) + 2)) :=
  fcFW_trajectory_suboptimality_le hb hsm hcvx hfc.toTrajectory hmin_global hopt hk

end Papers.arxiv_2507_09808
