module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riya Sultana, Khushboo Agarwal, and
   Veeraruna Kavitha, "Queue or lounge: strategic design for strategic customers",
   arXiv:2504.19889 (v1, 2025-04-28), https://arxiv.org/abs/2504.19889. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_19889.SmallNuApproximation
public import Papers.arxiv_2504_19889.StationaryB1

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategic Lounge Design Optimization and Numerical Analysis

Formalization of Section 5 (Introduction, Section 5.1, and Section 5.2) of Riya Sultana,
Khushboo Agarwal, and Veeraruna Kavitha, *Queue or lounge: strategic design for strategic
customers* (`arXiv:2504.19889v1`):

* M/M/1 no-lounge second-moment congestion cost `mm1CongestionCost` (`G_o`) and exact
  queue–lounge second-moment congestion cost `exactCongestionCost` (`\eqref{eqn_cost}`),
  together with positive stationary lounge occupancy `loungeOccupancyPosProb_pos` when `B ≥ 1`.
* Admissible queue-threshold design set `admissibleQueueThresholds` (`\eqref{Eqn_G_star}`,
  `main.tex` lines 1271–1286), collapsing to `{0}` in the high-load / impatient-customer regime
  `μ - λ ≤ ν` (`admissibleQueueThresholds_eq_singleton_zero`).
* **Theorem 2 (`\label{thrm_optimalLF}`):** critical lounge-congestion weight
  `criticalLoungeWeight` (`\overline{\omega} = (3 - ρ) / (1 - ρ)`), exact evaluation
  `exactCongestionCost_b1_zero_sub_mm1`, optimal design decisions
  `exactCongestionCost_b1_zero_lt_mm1_iff` and `optimalHighLoad_design_decision`, and monotonicity
  `criticalLoungeWeight_strictMono`.
* **Section 5.2 approximating congestion cost (`approxCongestionCost`):** proved equal to the
  second moment `∑' s : ApproxState A, (q^2 + ω l^2) π̃_{q,l}` (`approxCongestionCost_eq_tsum`),
  strict antitone marginal lounge cost (`approxLoungeCoeff_strictAnti`), Topkis monotonicity of
  all global minimizers in `ω` (`approxOptimalA_monotone_omega`), algebraic unimodality
  (`approxCongestionCost_unimodal`), exact Section 5.2 numerical benchmarks
  (`benchmark_mm1CongestionCost_values`, `benchmark_optimal_thresholds`), non-convexity and
  non-uniqueness counterexamples (`exists_counterexample_approxCost_nonconvex`,
  `exists_counterexample_approxCost_nonunique_minimizer`), and joint intended-domain non-vacuity
  (`joint_intended_domain_nonvacuity`).

## Main declarations

* `Papers.arxiv_2504_19889.mm1CongestionCost`, `Papers.arxiv_2504_19889.mm1CongestionCost_eq_tsum`:
  M/M/1 second-moment cost `G_o = ρ (1 + ρ) / (1 - ρ)^2`.
* `Papers.arxiv_2504_19889.exactCongestionCost`, `Papers.arxiv_2504_19889.loungeOccupancyPosProb`,
  `Papers.arxiv_2504_19889.loungeOccupancyPosProb_pos`,
  `Papers.arxiv_2504_19889.loungeOccupancyPosProb_b0_eq_zero`,
  `Papers.arxiv_2504_19889.exactCongestionCost_b0_eq_mm1`: exact queue–lounge congestion cost,
  positive lounge utilization for `B ≥ 1`, and reduction to `G_o` at `B = 0` (`no-LF`).
* `Papers.arxiv_2504_19889.admissibleQueueThresholds`,
  `Papers.arxiv_2504_19889.mem_admissibleQueueThresholds_iff`,
  `Papers.arxiv_2504_19889.admissibleQueueThresholds_eq_singleton_zero`,
  `Papers.arxiv_2504_19889.loungeThreshold_pos_eta_iff`,
  `Papers.arxiv_2504_19889.highLoadEtaThresholds`:
  admissible customer-response thresholds.
* `Papers.arxiv_2504_19889.criticalLoungeWeight`,
  `Papers.arxiv_2504_19889.exactCongestionCost_b1_zero_eq`,
  `Papers.arxiv_2504_19889.exactCongestionCost_b1_zero_sub_mm1`,
  `Papers.arxiv_2504_19889.exactCongestionCost_b1_zero_lt_mm1_iff`,
  `Papers.arxiv_2504_19889.optimalHighLoad_design_decision`: Theorem 2 (`\label{thrm_optimalLF}`).
* `Papers.arxiv_2504_19889.approxCongestionCost`,
  `Papers.arxiv_2504_19889.approxCongestionCost_eq_tsum`,
  `Papers.arxiv_2504_19889.approxLoungeCoeff_strictAnti`,
  `Papers.arxiv_2504_19889.approxOptimalA_monotone_omega`,
  `Papers.arxiv_2504_19889.approxCongestionCost_unimodal`: Section 5.2 structural theorems.
* `Papers.arxiv_2504_19889.benchmark_mm1CongestionCost_values`,
  `Papers.arxiv_2504_19889.benchmark_optimal_thresholds`,
  `Papers.arxiv_2504_19889.benchmark_admissible_mem`,
  `Papers.arxiv_2504_19889.exists_counterexample_approxCost_nonconvex`,
  `Papers.arxiv_2504_19889.exists_counterexample_approxCost_nonunique_minimizer`,
  `Papers.arxiv_2504_19889.joint_intended_domain_nonvacuity`:
  benchmarks, Section 5.2 counterexamples, and joint non-vacuity.

## Source correspondence

* `main.tex` (2025-04-28), Section 5:
  * `\eqref{eqn_cost}`, `\eqref{Eqn_G_star}`, `\eqref{eq_loungedesign}`:
    `exactCongestionCost`, `mm1CongestionCost`, `exactCongestionCost_b0_eq_mm1`,
    `admissibleQueueThresholds`, `loungeOccupancyPosProb_pos`, `loungeOccupancyPosProb_b0_eq_zero`.
  * Section 5.1, `\label{thrm_optimalLF}`: `criticalLoungeWeight`,
    `loungeThreshold_pos_eta_iff`, `highLoadEtaThresholds`,
    `exactCongestionCost_b1_zero_sub_mm1`, `exactCongestionCost_b1_zero_lt_mm1_iff`,
    `optimalHighLoad_design_decision`, `criticalLoungeWeight_strictMono`.
  * Section 5.2 (`main.tex` lines 1395–1430): `approxCongestionCost_eq_tsum`,
    `approxOptimalA_monotone_omega`, `approxCongestionCost_unimodal`,
    `benchmark_mm1CongestionCost_values`, `benchmark_optimal_thresholds`,
    `benchmark_admissible_mem`, `exists_counterexample_approxCost_nonconvex`,
    `exists_counterexample_approxCost_nonunique_minimizer`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2504_19889

/-! ### 1. M/M/1 congestion cost, exact design cost, and admissibility -/

section ExactDesignAndHighLoad

/-- No-lounge `M/M/1` second-moment congestion cost `G_o = ρ * (1 + ρ) / (1 - ρ)^2`. -/
noncomputable def mm1CongestionCost (rho : ℝ) : ℝ :=
  rho * (1 + rho) / (1 - rho) ^ 2

/-- Definitional expansion of `QueueLounge.mm1CongestionCost`. -/
theorem mm1CongestionCost_def (rho : ℝ) :
    mm1CongestionCost rho = rho * (1 + rho) / (1 - rho) ^ 2 := rfl

@[simp, grind =]
theorem mm1CongestionCost_eq (rho : ℝ) :
    mm1CongestionCost rho = rho * (1 + rho) / (1 - rho) ^ 2 := rfl

/-- Series identity for the no-lounge `M/M/1` second moment `∑' q, q^2 ρ^q (1 - ρ) = G_o`
when `0 ≤ ρ < 1`. -/
theorem mm1CongestionCost_eq_tsum {rho : ℝ} (h0 : 0 ≤ rho) (h1 : rho < 1) :
    ∑' q : ℕ, (q : ℝ) ^ 2 * rho ^ q * (1 - rho) = mm1CongestionCost rho := by
  have hnorm : ‖rho‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  rw [tsum_mul_right, tsum_sq_mul_geometric_of_norm_lt_one hnorm, mm1CongestionCost_eq]
  have hne : 1 - rho ≠ 0 := sub_ne_zero.mpr h1.ne'
  field_simp [hne]

/-- Positivity of `mm1CongestionCost` for `0 < ρ < 1`. -/
theorem mm1CongestionCost_pos {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) :
    0 < mm1CongestionCost rho := by
  rw [mm1CongestionCost_eq]
  exact div_pos (mul_pos h0 (by linarith)) (sq_pos_of_pos (sub_pos.mpr h1))

/-- Exact weighted stationary second-moment congestion cost of a queue–lounge system with
stationary distribution `stationaryMeasure A B` (`0 < λ < μ`, `0 < ν`). -/
noncomputable def exactCongestionCost (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (omega : ℝ) : ℝ :=
  ∑' s : ActiveState B,
    ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) *
      stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2

/-- Definitional expansion of `QueueLounge.exactCongestionCost`. -/
theorem exactCongestionCost_def (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (omega : ℝ) :
    exactCongestionCost A B hlam hmu hnu hlt omega =
      ∑' s : ActiveState B,
        ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) *
          stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2 := rfl

/-- Stationary probability `P_π(L > 0)` that the lounge is non-empty. -/
noncomputable def loungeOccupancyPosProb (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) : ℝ :=
  ∑' s : ActiveState B,
    if 0 < s.1.2 then stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2 else 0

/-- Definitional expansion of `QueueLounge.loungeOccupancyPosProb`. -/
theorem loungeOccupancyPosProb_def (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    loungeOccupancyPosProb A B hlam hmu hnu hlt =
      ∑' s : ActiveState B,
        if 0 < s.1.2 then stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2 else 0 :=
  rfl

private lemma activeState_singleton_pos {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (s : ActiveState B) :
    0 < stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2 := by
  have hspec := stationaryMeasure_spec A B hlam hmu hnu hlt
  have hprob : IsProbabilityMeasure (stationaryMeasure A B hlam hmu hnu hlt) := hspec.1
  have hirr := isIrreducible_queueLoungeKernel A B hlam hmu hnu
  have hpos := hspec.2.apply_singleton_pos_of_isIrreducible
    (κ := queueLoungeKernel A B hlam.le hmu.le hnu.le) s
  have hlt_top : stationaryMeasure A B hlam hmu hnu hlt {s} < ⊤ := measure_lt_top _ _
  rw [stateProb_of_valid _ s.2, Measure.real_def]
  exact ENNReal.toReal_pos hpos.ne' hlt_top.ne

private lemma summable_stateProb_activeState {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    Summable (fun s : ActiveState B ↦
      stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2) := by
  have hspec := stationaryMeasure_spec A B hlam hmu hnu hlt
  have hprob : IsProbabilityMeasure (stationaryMeasure A B hlam hmu hnu hlt) := hspec.1
  have hfin : ∑' s : ActiveState B, stationaryMeasure A B hlam hmu hnu hlt {s} ≠ ∞ := by
    have h := Measure.tsum_indicator_apply_singleton
      (stationaryMeasure A B hlam hmu hnu hlt) Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact measure_ne_top _ Set.univ
  refine (ENNReal.summable_toReal hfin).congr fun s ↦ ?_
  rw [stateProb_of_valid _ s.2, Measure.real_def]

/-- Whenever `1 ≤ B`, `0 < λ < μ`, and `0 < ν`, the unique irreducible steady state visits the
lounge with strictly positive stationary probability `P_π(L > 0) > 0`. -/
theorem loungeOccupancyPosProb_pos (A : ℕ) {B : ℕ} (hB : 1 ≤ B) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    0 < loungeOccupancyPosProb A B hlam hmu hnu hlt := by
  let s₁ : ActiveState B := ActiveState.mkSucc 0 1 hB
  let f : ActiveState B → ℝ := fun s ↦
    if 0 < s.1.2 then stateProb (stationaryMeasure A B hlam hmu hnu hlt) s.1.1 s.1.2 else 0
  have hsumm : Summable f :=
    (summable_stateProb_activeState hlam hmu hnu hlt).of_nonneg_of_le
      (fun s ↦ by dsimp only [f]; split_ifs <;> [exact stateProb_nonneg _ _ _; exact le_rfl])
      (fun s ↦ by dsimp only [f]; split_ifs <;> [exact le_rfl; exact stateProb_nonneg _ _ _])
  have hle : f s₁ ≤ ∑' s : ActiveState B, f s :=
    hsumm.le_tsum s₁ (fun s _ ↦ by
      dsimp only [f]; split_ifs <;> [exact stateProb_nonneg _ _ _; exact le_rfl])
  have hf1 : 0 < f s₁ := by
    dsimp only [f]
    rw [ite_eq_left (by simp [s₁, ActiveState.mkSucc_val])]
    exact activeState_singleton_pos hlam hmu hnu hlt s₁
  rw [loungeOccupancyPosProb_def]
  exact hf1.trans_le hle

/-- Under `B = 0` (`no-LF`), the lounge never becomes occupied: `P_π(L > 0) = 0`. -/
theorem loungeOccupancyPosProb_b0_eq_zero (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    loungeOccupancyPosProb A 0 hlam hmu hnu hlt = 0 := by
  rw [loungeOccupancyPosProb_def]
  have hzero : ∀ s : ActiveState 0,
      (if 0 < s.1.2 then stateProb (stationaryMeasure A 0 hlam hmu hnu hlt) s.1.1 s.1.2 else 0) =
        0 := fun s ↦ by
    have hs0 : s.1.2 = 0 := Nat.eq_zero_of_le_zero s.2.1
    rw [ite_eq_right (by omega)]
  simp_rw [hzero]
  exact tsum_zero

/-- Under `B = 0` (`no-LF`), `0 < λ < μ`, and `0 < ν`, the exact queue–lounge congestion cost
`exactCongestionCost A 0` reduces identically to the standard `M/M/1` second-moment cost
`G_o = mm1CongestionCost ρ`. -/
theorem exactCongestionCost_b0_eq_mm1 (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (omega : ℝ) :
    exactCongestionCost A 0 hlam hmu hnu hlt omega =
      mm1CongestionCost (loadFactor lam mu) := by
  let π := stationaryMeasure A 0 hlam hmu hnu hlt
  let e : ℕ ≃ ActiveState 0 :=
    { toFun := fun q ↦ ⟨(q, 0), Nat.zero_le 0, fun _ ↦ rfl⟩
      invFun := fun s ↦ s.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ Subtype.ext (Prod.ext rfl (Nat.eq_zero_of_le_zero s.2.1).symm) }
  have hprob : ∀ q : ℕ, stateProb π q 0 =
      (loadFactor lam mu) ^ q * (1 - loadFactor lam mu) := fun q ↦ by
    have hsingle : levelMass π q = π.real {e q} := by
      rw [levelMass_def, tsum_eq_single (e q)]
      · exact ite_eq_left (by simp [e, ActiveState.total_eq])
      · intro s hs
        refine ite_eq_right fun htot ↦ hs ?_
        have hs0 : s.1.2 = 0 := Nat.eq_zero_of_le_zero s.2.1
        rw [ActiveState.total_eq, hs0, add_zero] at htot
        exact Subtype.ext (Prod.ext htot hs0)
    rw [stateProb_of_valid π (⟨Nat.zero_le 0, fun _ ↦ rfl⟩ : 0 ≤ 0 ∧ (q = 0 → 0 = 0))]
    have heq : (⟨(q, 0), ⟨Nat.zero_le 0, fun _ ↦ rfl⟩⟩ : ActiveState 0) = e q := rfl
    rw [heq, ← hsingle]
    exact levelMass_stationary_eq hlam hmu hnu hlt q
  rw [exactCongestionCost_def, ← e.tsum_eq]
  have hterm : ∀ q : ℕ,
      (((e q).1.1 : ℝ) ^ 2 + omega * ((e q).1.2 : ℝ) ^ 2) *
          stateProb (stationaryMeasure A 0 hlam hmu hnu hlt) (e q).1.1 (e q).1.2 =
        (q : ℝ) ^ 2 * (loadFactor lam mu) ^ q * (1 - loadFactor lam mu) := fun q ↦ by
    have he1 : (e q).1.1 = q := rfl
    have he2 : (e q).1.2 = 0 := rfl
    rw [he1, he2]
    change ((q : ℝ) ^ 2 + omega * ((0 : ℕ) : ℝ) ^ 2) * stateProb π q 0 = _
    rw [hprob q, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero, mul_assoc]
  simp_rw [hterm]
  exact mm1CongestionCost_eq_tsum (div_pos hlam hmu).le ((div_lt_one hmu).mpr hlt)

/-- Admissible discrete queue thresholds `{0, ..., ⌈(μ - λ)/ν - 1⌉}`, represented cleanly as
`Finset.range (Int.toNat ⌈(μ - λ)/ν⌉)` so it handles `(μ - λ)/ν ≤ 1` without boundary
off-by-one defects. -/
noncomputable def admissibleQueueThresholds (lam mu nu : ℝ) : Finset ℕ :=
  Finset.range (Int.toNat ⌈(mu - lam) / nu⌉)

/-- Definitional expansion of `QueueLounge.admissibleQueueThresholds`. -/
theorem admissibleQueueThresholds_def (lam mu nu : ℝ) :
    admissibleQueueThresholds lam mu nu = Finset.range (Int.toNat ⌈(mu - lam) / nu⌉) := rfl

/-- Membership characterization: `A ∈ admissibleQueueThresholds ↔ (A : ℝ) < (μ - λ) / ν`. -/
theorem mem_admissibleQueueThresholds_iff (lam mu nu : ℝ) (A : ℕ) :
    A ∈ admissibleQueueThresholds lam mu nu ↔ (A : ℝ) < (mu - lam) / nu := by
  rw [admissibleQueueThresholds_def, Finset.mem_range]
  by_cases hpos : 0 < (mu - lam) / nu
  · have hceil : 0 < ⌈(mu - lam) / nu⌉ := Int.ceil_pos.mpr hpos
    have hcoe : (Int.toNat ⌈(mu - lam) / nu⌉ : ℤ) = ⌈(mu - lam) / nu⌉ :=
      Int.toNat_of_nonneg hceil.le
    constructor
    · intro h
      have hz : (A : ℤ) < ⌈(mu - lam) / nu⌉ := by omega
      exact_mod_cast Int.lt_ceil.mp hz
    · intro h
      have hz : (A : ℤ) < ⌈(mu - lam) / nu⌉ := Int.lt_ceil.mpr (by exact_mod_cast h)
      omega
  · push Not at hpos
    have hceil : ⌈(mu - lam) / nu⌉ ≤ 0 := Int.ceil_le.mpr (by exact_mod_cast hpos)
    have hnat : Int.toNat ⌈(mu - lam) / nu⌉ = 0 := Int.toNat_of_nonpos hceil
    rw [hnat]
    have hnot : ¬ ((A : ℝ) < (mu - lam) / nu) := by
      have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      linarith
    exact iff_of_false (Nat.not_lt_zero A) hnot

/-- Exact match with `{0, ..., Int.toNat ⌈(μ - λ)/ν - 1⌉}` when `λ < μ` and `0 < ν`. -/
theorem admissibleQueueThresholds_eq_Icc {lam mu nu : ℝ} (hlt : lam < mu) (hnu : 0 < nu) :
    admissibleQueueThresholds lam mu nu = Finset.Icc 0 (Int.toNat ⌈(mu - lam) / nu - 1⌉) := by
  have hpos : 0 < (mu - lam) / nu := div_pos (sub_pos.mpr hlt) hnu
  have hceil_pos : 0 < ⌈(mu - lam) / nu⌉ := Int.ceil_pos.mpr hpos
  have hsub : ⌈(mu - lam) / nu - 1⌉ = ⌈(mu - lam) / nu⌉ - 1 := by
    rw [← Int.cast_one, Int.ceil_sub_intCast]
  have hnat : Int.toNat ⌈(mu - lam) / nu⌉ = Int.toNat ⌈(mu - lam) / nu - 1⌉ + 1 := by omega
  ext A
  rw [admissibleQueueThresholds_def, Finset.mem_range, Finset.mem_Icc, hnat]
  omega

/-- In the high-load / impatient-customer regime `λ < μ` and `μ - λ ≤ ν`, the admissible set of
queue thresholds collapses to `{0}`. -/
theorem admissibleQueueThresholds_eq_singleton_zero {lam mu nu : ℝ}
    (hlt : lam < mu) (hnu : 0 < nu) (hreg : mu - lam ≤ nu) :
    admissibleQueueThresholds lam mu nu = {0} := by
  have hgt0 : 0 < (mu - lam) / nu := div_pos (sub_pos.mpr hlt) hnu
  have hle1 : (mu - lam) / nu ≤ 1 := (div_le_one hnu).mpr hreg
  have hceil1 : ⌈(mu - lam) / nu⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num; exact hgt0, by norm_num; exact hle1⟩
  rw [admissibleQueueThresholds_def, hceil1]
  rfl

/-- Characterization of positive lounge threshold under comfort factor `η = β / ν` (for
`0 < μ, ν, α`): `0 < B ↔ η < (μ - λ) * α / (ν * μ)`. -/
theorem loungeThreshold_pos_eta_iff {lam mu nu alpha eta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha) :
    0 < loungeThreshold lam mu nu alpha (nu * eta) ↔
      eta < (mu - lam) * alpha / (nu * mu) := by
  rw [loungeThreshold_eq, sub_pos, queueThreshold_scaling mu nu alpha eta hnu.ne',
    div_lt_div_iff₀ halpha hnu, lt_div_iff₀ (mul_pos hnu hmu)]
  constructor <;> intro h
  · rwa [show eta * (nu * mu) = eta * mu * nu by ring]
  · rwa [show eta * mu * nu = eta * (nu * mu) by ring]

/-- Real customer-response characterization in the high-load regime `0 < μ - λ ≤ ν`: with
`β = ν * η`, any `0 < η < (μ - λ) * α / (ν * μ)` yields integer thresholds `(A_ℤ, B_ℤ) = (0, 1)`. -/
theorem highLoadEtaThresholds {lam mu nu alpha eta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha) (hreg : mu - lam ≤ nu)
    (heta_pos : 0 < eta) (heta_lt : eta < (mu - lam) * alpha / (nu * mu)) :
    intQueueThreshold mu nu alpha (nu * eta) = 0 ∧
      sharpIntLoungeThreshold lam mu nu alpha (nu * eta) = 1 := by
  have hA_pos : 0 < queueThreshold mu nu alpha (nu * eta) := by
    rw [queueThreshold_scaling mu nu alpha eta hnu.ne']
    exact div_pos (mul_pos heta_pos hmu) halpha
  have hB_pos : 0 < loungeThreshold lam mu nu alpha (nu * eta) :=
    (loungeThreshold_pos_eta_iff hmu hnu halpha).mpr heta_lt
  have hA_lt_ratio : queueThreshold mu nu alpha (nu * eta) < (mu - lam) / nu := by
    rw [← sub_pos]; simpa [loungeThreshold_eq] using hB_pos
  have hratio_le1 : (mu - lam) / nu ≤ 1 := (div_le_one hnu).mpr hreg
  have hA_lt1 : queueThreshold mu nu alpha (nu * eta) < 1 := hA_lt_ratio.trans_le hratio_le1
  have hB_le1 : loungeThreshold lam mu nu alpha (nu * eta) ≤ 1 := by
    rw [loungeThreshold_eq]
    linarith [hratio_le1, hA_pos]
  refine ⟨?_, ?_⟩
  · rw [intQueueThreshold_def, Int.floor_eq_iff, Int.cast_zero, zero_add]
    exact ⟨hA_pos.le, hA_lt1⟩
  · rw [sharpIntLoungeThreshold_def, Int.ceil_eq_iff, Int.cast_one, sub_self]
    exact ⟨hB_pos, hB_le1⟩

/-! ### 2. High-load exact optimal LF theorem (Theorem 2, `\label{thrm_optimalLF}`) -/

/-- Critical lounge-congestion weight `\overline{\omega} = (3 - ρ) / (1 - ρ)`. -/
noncomputable def criticalLoungeWeight (rho : ℝ) : ℝ := (3 - rho) / (1 - rho)

/-- Definitional expansion of `QueueLounge.criticalLoungeWeight`. -/
theorem criticalLoungeWeight_def (rho : ℝ) :
    criticalLoungeWeight rho = (3 - rho) / (1 - rho) := rfl

@[simp, grind =]
theorem criticalLoungeWeight_eq (rho : ℝ) :
    criticalLoungeWeight rho = (3 - rho) / (1 - rho) := rfl

/-- Monotonicity of `criticalLoungeWeight` on `(-∞, 1)`: higher load factor `ρ` strictly
raises the critical threshold `\overline{\omega}`. -/
theorem criticalLoungeWeight_strictMono :
    StrictMonoOn criticalLoungeWeight (Set.Iio (1 : ℝ)) := by
  intro r1 hr1 r2 hr2 hlt
  have h1 : 0 < 1 - r1 := sub_pos.mpr hr1
  have h2 : 0 < 1 - r2 := sub_pos.mpr hr2
  rw [criticalLoungeWeight_eq, criticalLoungeWeight_eq, div_lt_div_iff₀ h1 h2]
  nlinarith

private def activeStateOneSplit : ActiveState 1 ≃ Unit ⊕ (ℕ ⊕ ℕ) where
  toFun s := if s.1.1 = 0 then Sum.inl ()
    else if s.1.2 = 0 then Sum.inr (Sum.inl (s.1.1 - 1)) else Sum.inr (Sum.inr (s.1.1 - 1))
  invFun
    | Sum.inl () => ActiveState.zero 1
    | Sum.inr (Sum.inl q) => ActiveState.mkSucc q 0 (Nat.zero_le 1)
    | Sum.inr (Sum.inr q) => ActiveState.mkSucc q 1 le_rfl
  left_inv s := by
    dsimp only; split_ifs with hq0 hl0
    · ext <;> simp [ActiveState.zero_val, hq0, s.lounge_eq_zero_of_queue_zero hq0]
    · ext <;> dsimp only [ActiveState.mkSucc_val] <;> omega
    · have hl1 : s.1.2 = 1 := by have := s.2.1; omega
      ext <;> dsimp only [ActiveState.mkSucc_val] <;> omega
  right_inv x := by
    rcases x with ⟨⟩ | (q | q) <;> simp [ActiveState.zero_val, ActiveState.mkSucc_val]

private lemma activeStateOneSplit_symm_inl :
    activeStateOneSplit.symm (Sum.inl ()) = ActiveState.zero 1 := rfl

private lemma activeStateOneSplit_symm_inr_inl (q : ℕ) :
    activeStateOneSplit.symm (Sum.inr (Sum.inl q)) = ActiveState.mkSucc q 0 (Nat.zero_le 1) := rfl

private lemma activeStateOneSplit_symm_inr_inr (q : ℕ) :
    activeStateOneSplit.symm (Sum.inr (Sum.inr q)) = ActiveState.mkSucc q 1 le_rfl := rfl

private lemma b1_zero_l0_term {lam mu nu : ℝ} (hmu : 0 < mu) (hnu : 0 < nu) (q : ℕ) :
    ((q : ℝ) + 1) ^ 2 * b1StationaryDist 0 lam mu nu (ActiveState.mkSucc q 0 (Nat.zero_le 1)) =
      ((1 - lam / mu) / (mu + nu) * nu) * (((q : ℝ) + 1) ^ 2 * (lam / mu) ^ (q + 1)) +
        if q = 0 then (lam / mu) * ((1 - lam / mu) / (mu + nu)) * mu else 0 := by
  rw [b1StationaryDist_mkSucc_zero]
  cases q with
  | zero =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hne : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
    have hmu0 : mu ≠ 0 := hmu.ne'
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul, zero_add, pow_one]
    field_simp [hne, hmu0]; ring
  | succ k =>
    have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hnot : ¬ (k + 1 < 0 + 1) := by omega
    rw [ite_eq_right hk0, ite_eq_right hnot, ite_eq_right hk0, add_zero]
    push_cast; ring

/-- Exact congestion cost identity for `B = 1, A = 0`, `0 < λ < μ`, and `0 < ν`:
`G(A = 0) = ((ν + ρ μ)/(ν + μ)) * G_o + (ρ^2 μ/(ν + μ)) * (ω + (1 - ρ)/ρ)`. -/
theorem exactCongestionCost_b1_zero_eq {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (omega : ℝ) :
    exactCongestionCost 0 1 hlam hmu hnu hlt omega =
      ((nu + loadFactor lam mu * mu) / (nu + mu)) * mm1CongestionCost (loadFactor lam mu) +
        ((loadFactor lam mu) ^ 2 * mu / (nu + mu)) *
          (omega + (1 - loadFactor lam mu) / loadFactor lam mu) := by
  set r : ℝ := loadFactor lam mu
  set psi : ℝ := (1 - r) / (mu + nu)
  have hr_pos : 0 < r := div_pos hlam hmu
  have hr_lt : r < 1 := (div_lt_one hmu).mpr hlt
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr_pos]
  have hsumm_n2 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n :=
    (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable
  have hsumm_n2_succ : Summable fun q : ℕ ↦ ((q : ℝ) + 1) ^ 2 * r ^ (q + 1) := by
    have h := hsumm_n2.comp_injective Nat.succ_injective
    refine h.congr fun q ↦ by simp [Function.comp_apply]
  have htsum_n2_succ : ∑' q : ℕ, ((q : ℝ) + 1) ^ 2 * r ^ (q + 1) =
      r * (1 + r) / (1 - r) ^ 3 := by
    have hs := hsumm_n2.tsum_eq_zero_add
    rw [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, zero_add] at hs
    have hcon : (∑' q : ℕ, ((q : ℝ) + 1) ^ 2 * r ^ (q + 1)) =
        ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 2 * r ^ (i + 1) :=
      tsum_congr fun q ↦ by push_cast; rfl
    rw [hcon, ← hs, tsum_sq_mul_geometric_of_norm_lt_one hnorm]
  have hsumm_geom : Summable fun q : ℕ ↦ r ^ q := summable_geometric_of_lt_one hr_pos.le hr_lt
  have htsum_geom : ∑' q : ℕ, r ^ q = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_pos.le hr_lt
  let f : ActiveState 1 → ℝ := fun s ↦
    ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) *
      stateProb (stationaryMeasure 0 1 hlam hmu hnu hlt) s.1.1 s.1.2
  have hf_eq : ∀ s : ActiveState 1,
      f s = ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) * b1StationaryDist 0 lam mu nu s :=
    fun s ↦ by dsimp only [f]; rw [stateProb_stationaryMeasure_b1_eq 0 hlam hmu hnu hlt s]
  have hterm0 : ∀ q : ℕ, f (activeStateOneSplit.symm (Sum.inr (Sum.inl q))) =
      (psi * nu) * (((q : ℝ) + 1) ^ 2 * r ^ (q + 1)) +
        if q = 0 then r * psi * mu else 0 := fun q ↦ by
    rw [hf_eq, activeStateOneSplit_symm_inr_inl, ActiveState.mkSucc_val]
    simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    simpa [r, psi, loadFactor_eq] using b1_zero_l0_term (lam := lam) hmu hnu q
  have hterm1 : ∀ q : ℕ, f (activeStateOneSplit.symm (Sum.inr (Sum.inr q))) =
      (r * psi * mu) * (((q : ℝ) + 1) ^ 2 * r ^ (q + 1)) +
        (omega * r ^ 2 * psi * mu) * r ^ q := fun q ↦ by
    rw [hf_eq, activeStateOneSplit_symm_inr_inr, ActiveState.mkSucc_val,
      b1StationaryDist_mkSucc_one, ite_eq_right (Nat.not_lt_zero q)]
    simp only [Nat.cast_one, one_pow, mul_one, Nat.cast_add]
    have hp2 : (lam / mu) ^ (q + 2) = r * r ^ (q + 1) := by
      change r ^ (q + 2) = r * r ^ (q + 1)
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
    have hq2 : (lam / mu) ^ (q + 2) = r ^ 2 * r ^ q := by
      change r ^ (q + 2) = r ^ 2 * r ^ q
      rw [show q + 2 = 2 + q by omega, pow_add]
    simp only [r, psi, loadFactor_eq] at hp2 hq2 ⊢
    rw [add_mul]
    calc ((q : ℝ) + 1) ^ 2 * ((lam / mu) ^ (q + 2) * ((1 - lam / mu) / (mu + nu)) * mu) +
          omega * ((lam / mu) ^ (q + 2) * ((1 - lam / mu) / (mu + nu)) * mu)
        = ((q : ℝ) + 1) ^ 2 * (lam / mu * (lam / mu) ^ (q + 1) *
              ((1 - lam / mu) / (mu + nu)) * mu) +
            omega * ((lam / mu) ^ 2 * (lam / mu) ^ q * ((1 - lam / mu) / (mu + nu)) * mu) := by
            nth_rw 1 [hp2]; rw [hq2]
      _ = (lam / mu * ((1 - lam / mu) / (mu + nu)) * mu) *
              (((q : ℝ) + 1) ^ 2 * (lam / mu) ^ (q + 1)) +
            (omega * (lam / mu) ^ 2 * ((1 - lam / mu) / (mu + nu)) * mu) * (lam / mu) ^ q := by
            ring
  have hs_if : Summable (fun q : ℕ ↦ if q = 0 then r * psi * mu else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun q hq ↦ by
      rw [Finset.mem_singleton] at hq; exact ite_eq_right hq
  have h0_summ : Summable fun q : ℕ ↦ f (activeStateOneSplit.symm (Sum.inr (Sum.inl q))) := by
    simp_rw [hterm0]
    exact (hsumm_n2_succ.mul_left (psi * nu)).add hs_if
  have h1_summ : Summable fun q : ℕ ↦ f (activeStateOneSplit.symm (Sum.inr (Sum.inr q))) := by
    simp_rw [hterm1]
    exact (hsumm_n2_succ.mul_left (r * psi * mu)).add
      (hsumm_geom.mul_left (omega * r ^ 2 * psi * mu))
  have h0_val : ∑' q : ℕ, f (activeStateOneSplit.symm (Sum.inr (Sum.inl q))) =
      (psi * nu) * (r * (1 + r) / (1 - r) ^ 3) + r * psi * mu := by
    simp_rw [hterm0]
    rw [(hsumm_n2_succ.mul_left (psi * nu)).tsum_add hs_if, tsum_mul_left, htsum_n2_succ,
      tsum_ite_eq]
  have h1_val : ∑' q : ℕ, f (activeStateOneSplit.symm (Sum.inr (Sum.inr q))) =
      (r * psi * mu) * (r * (1 + r) / (1 - r) ^ 3) + (omega * r ^ 2 * psi * mu) * (1 - r)⁻¹ := by
    simp_rw [hterm1]
    rw [(hsumm_n2_succ.mul_left (r * psi * mu)).tsum_add
      (hsumm_geom.mul_left (omega * r ^ 2 * psi * mu)),
      tsum_mul_left, tsum_mul_left, htsum_n2_succ, htsum_geom]
  have hprod_summ : Summable fun p : ℕ ⊕ ℕ ↦ f (activeStateOneSplit.symm (Sum.inr p)) :=
    Summable.sum _ h0_summ h1_summ
  have hfin_summ : Summable fun u : Unit ↦ f (activeStateOneSplit.symm (Sum.inl u)) :=
    Summable.of_finite
  rw [exactCongestionCost_def]
  change ∑' s : ActiveState 1, f s = _
  rw [← activeStateOneSplit.symm.tsum_eq,
    Summable.tsum_sum (f := fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦ f (activeStateOneSplit.symm x))
      hfin_summ hprod_summ,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu),
    activeStateOneSplit_symm_inl, hf_eq, ActiveState.zero_val]
  simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul]
  rw [Summable.tsum_sum (f := fun p : ℕ ⊕ ℕ ↦ f (activeStateOneSplit.symm (Sum.inr p)))
    h0_summ h1_summ, h0_val, h1_val, mm1CongestionCost_eq]
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hmne : nu + mu ≠ 0 := (add_pos hnu hmu).ne'
  have hr0 : r ≠ 0 := hr_pos.ne'
  simp only [psi]
  field_simp [h1r, hmne, hr0]
  ring

/-- Exact congestion cost difference for `B = 1, A = 0`, `0 < λ < μ`, and `0 < ν`:
`G(A = 0) - G_o = (ρ^2 μ / (μ + ν)) * (ω - \overline{\omega})`. -/
theorem exactCongestionCost_b1_zero_sub_mm1 {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (omega : ℝ) :
    exactCongestionCost 0 1 hlam hmu hnu hlt omega - mm1CongestionCost (loadFactor lam mu) =
      ((loadFactor lam mu) ^ 2 * mu / (mu + nu)) *
        (omega - criticalLoungeWeight (loadFactor lam mu)) := by
  rw [exactCongestionCost_b1_zero_eq hlam hmu hnu hlt omega, mm1CongestionCost_eq,
    criticalLoungeWeight_eq]
  set r : ℝ := loadFactor lam mu
  have hr_pos : 0 < r := div_pos hlam hmu
  have hr_lt : r < 1 := (div_lt_one hmu).mpr hlt
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hmne : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  have hmne' : nu + mu ≠ 0 := (add_pos hnu hmu).ne'
  have hr0 : r ≠ 0 := hr_pos.ne'
  field_simp [h1r, hmne, hmne', hr0]
  ring

/-- Exact threshold equivalence for `B = 1, A = 0`:
`G(A = 0) < G_o ↔ ω < \overline{\omega}`. -/
theorem exactCongestionCost_b1_zero_lt_mm1_iff {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (omega : ℝ) :
    exactCongestionCost 0 1 hlam hmu hnu hlt omega < mm1CongestionCost (loadFactor lam mu) ↔
      omega < criticalLoungeWeight (loadFactor lam mu) := by
  have hcoeff : 0 < (loadFactor lam mu) ^ 2 * mu / (mu + nu) := by
    rw [loadFactor_eq]
    exact div_pos (mul_pos (sq_pos_of_pos (div_pos hlam hmu)) hmu) (add_pos hmu hnu)
  rw [← sub_lt_zero, exactCongestionCost_b1_zero_sub_mm1 hlam hmu hnu hlt omega,
    mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact sub_lt_zero.mp h2
    · exact absurd hcoeff h1.not_gt
  · intro h
    exact Or.inl ⟨hcoeff, sub_lt_zero.mpr h⟩

/-- Optimal lounge design in the high-load / impatient-customer regime `0 < λ < μ`, `0 < ν`,
and `μ - λ ≤ ν`: the admissible queue-threshold set is `{0}`, `A* = 0` minimizes
`exactCongestionCost A 1` over all admissible thresholds (with `P_π(L > 0) > 0`), and providing
the lounge with `B = 1` strictly outperforms no-lounge (`B = 0`) if and only if
`ω < \overline{\omega} = (3 - ρ) / (1 - ρ)`. -/
theorem optimalHighLoad_design_decision {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hreg : mu - lam ≤ nu)
    (omega : ℝ) :
    admissibleQueueThresholds lam mu nu = {0} ∧
      (∀ A ∈ admissibleQueueThresholds lam mu nu,
        exactCongestionCost 0 1 hlam hmu hnu hlt omega ≤
          exactCongestionCost A 1 hlam hmu hnu hlt omega) ∧
      0 < loungeOccupancyPosProb 0 1 hlam hmu hnu hlt ∧
      (exactCongestionCost 0 1 hlam hmu hnu hlt omega < mm1CongestionCost (loadFactor lam mu) ↔
        omega < criticalLoungeWeight (loadFactor lam mu)) := by
  have hadm := admissibleQueueThresholds_eq_singleton_zero hlt hnu hreg
  refine ⟨hadm, ?_, loungeOccupancyPosProb_pos 0 le_rfl hlam hmu hnu hlt,
    exactCongestionCost_b1_zero_lt_mm1_iff hlam hmu hnu hlt omega⟩
  intro A hA
  rw [hadm, Finset.mem_singleton] at hA
  subst hA
  exact le_rfl

end ExactDesignAndHighLoad

/-! ### 3. Section 5.2 approximating congestion cost, monotonicity, unimodality, and Erratum 3 -/

section ApproximatingDesignAnalysis

/-- Marginal lounge-congestion coefficient `K_L(A, ρ) = (A + 1) * ρ^(A + 2) * (1 + ρ) /
((1 - ρ) * (1 - ρ^(A + 1)))` multiplying `ω` in the approximating congestion cost `G(A)`. -/
noncomputable def approxLoungeCoeff (A : ℕ) (rho : ℝ) : ℝ :=
  (A + 1 : ℝ) * rho ^ (A + 2) * (1 + rho) / ((1 - rho) * (1 - rho ^ (A + 1)))

/-- Definitional expansion of `QueueLounge.approxLoungeCoeff`. -/
theorem approxLoungeCoeff_def (A : ℕ) (rho : ℝ) :
    approxLoungeCoeff A rho =
      (A + 1 : ℝ) * rho ^ (A + 2) * (1 + rho) / ((1 - rho) * (1 - rho ^ (A + 1))) := rfl

/-- Approximating congestion cost `G(A)` computed under the small-`ν` stationary distribution
`\widetilde{\pi}_{q, l}`. -/
noncomputable def approxCongestionCost (A : ℕ) (rho omega : ℝ) : ℝ :=
  (∑ q ∈ Finset.Icc 1 (A + 1), (q : ℝ) ^ 2 * (1 - rho) * rho ^ q) / (1 - rho ^ (A + 1)) +
    omega * approxLoungeCoeff A rho

/-- Definitional expansion of `QueueLounge.approxCongestionCost`. -/
theorem approxCongestionCost_def (A : ℕ) (rho omega : ℝ) :
    approxCongestionCost A rho omega =
      (∑ q ∈ Finset.Icc 1 (A + 1), (q : ℝ) ^ 2 * (1 - rho) * rho ^ q) / (1 - rho ^ (A + 1)) +
        omega * approxLoungeCoeff A rho := rfl

private def approxStateSplit (A : ℕ) : ApproxState A ≃ Unit ⊕ (Fin (A + 1) × ℕ) where
  toFun s :=
    if h0 : s.1.1 = 0 then Sum.inl ()
    else Sum.inr (⟨s.1.1 - 1, by have := s.2.1; omega⟩, s.1.2)
  invFun
    | Sum.inl () => ApproxState.zero A
    | Sum.inr (q, l) => ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)
  left_inv s := by
    dsimp only; split_ifs with h0
    · ext <;> simp [ApproxState.zero_val, h0, s.lounge_eq_zero_of_queue_zero h0]
    · ext
      · simp [ApproxState.mkSucc_val]; omega
      · simp [ApproxState.mkSucc_val]
  right_inv x := by
    rcases x with ⟨⟩ | ⟨q, l⟩
    · simp [ApproxState.zero_val]
    · simp [ApproxState.mkSucc_val]

private lemma approxStateSplit_symm_inl (A : ℕ) :
    (approxStateSplit A).symm (Sum.inl ()) = ApproxState.zero A := rfl

private lemma approxStateSplit_symm_inr (A : ℕ) (q : Fin (A + 1)) (l : ℕ) :
    (approxStateSplit A).symm (Sum.inr (q, l)) =
      ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2) := rfl

private lemma approx_fixed_q_l0_plus_tail {A : ℕ} {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (q : Fin (A + 1)) :
    ∑' l : ℕ, approxStationaryDist A lam mu
        (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) =
      (1 - loadFactor lam mu) * (loadFactor lam mu) ^ (q.1 + 1) /
        (1 - (loadFactor lam mu) ^ (A + 1)) := by
  set r : ℝ := loadFactor lam mu
  have hr_pos : 0 < r := div_pos hlam hmu
  have hr_lt : r < 1 := (div_lt_one hmu).mpr hlt
  have hden : 1 - r ^ (A + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (Nat.succ_ne_zero A))).ne'
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hsumm_geom : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr_pos.le hr_lt
  have htail : ∀ k : ℕ, approxStationaryDist A lam mu
      (ApproxState.mkSucc q.1 (k + 1) (Nat.lt_succ_iff.mp q.2)) =
      (r ^ (A + 2) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * r ^ k := fun k ↦ by
    rw [approxStationaryDist_mkSucc_succ, show A + k + 2 = (A + 2) + k by omega, pow_add]
    simp only [r, loadFactor_eq]
    ring
  have hsumm_all : Summable fun l : ℕ ↦
      approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [htail]
    exact hsumm_geom.mul_left _
  rw [hsumm_all.tsum_eq_zero_add, approxStationaryDist_mkSucc_zero]
  simp_rw [htail]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  have hp : r ^ (A + 2) = r ^ (q.1 + 1) * r ^ (A + 1 - q.1) := by
    rw [← pow_add, show q.1 + 1 + (A + 1 - q.1) = A + 2 by omega]
  change (1 - r) * r ^ (q.1 + 1) * (1 - r ^ (A + 1 - q.1)) / (1 - r ^ (A + 1)) +
      (r ^ (A + 2) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * (1 - r)⁻¹ =
    (1 - r) * r ^ (q.1 + 1) / (1 - r ^ (A + 1))
  rw [hp]
  field_simp [hden, h1r]
  ring

private lemma approx_fixed_q_l_second_moment {A : ℕ} {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (q : Fin (A + 1)) :
    (∑' l : ℕ, (l : ℝ) ^ 2 * approxStationaryDist A lam mu
        (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2))) =
      (loadFactor lam mu) ^ (A + 2) * (1 + loadFactor lam mu) /
        ((1 - loadFactor lam mu) * (1 - (loadFactor lam mu) ^ (A + 1))) := by
  set r : ℝ := loadFactor lam mu
  have hr_pos : 0 < r := div_pos hlam hmu
  have hr_lt : r < 1 := (div_lt_one hmu).mpr hlt
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr_pos]
  have hden : 1 - r ^ (A + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (Nat.succ_ne_zero A))).ne'
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hsumm_n2 : Summable fun l : ℕ ↦ (l : ℝ) ^ 2 * r ^ l :=
    (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable
  have hterm : ∀ l : ℕ, (l : ℝ) ^ 2 * approxStationaryDist A lam mu
      (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) =
      (r ^ (A + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * ((l : ℝ) ^ 2 * r ^ l) := fun l ↦ by
    cases l with
    | zero => simp
    | succ k =>
      rw [approxStationaryDist_mkSucc_succ, show A + k + 2 = (A + 1) + (k + 1) by omega]
      simp only [r, loadFactor_eq, pow_add]
      ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_sq_mul_geometric_of_norm_lt_one hnorm,
    show A + 2 = (A + 1) + 1 by omega, pow_succ]
  field_simp [hden, h1r]
  ring

/-- Stationary second-moment identity: under `0 < λ < μ`, `approxCongestionCost A (λ / μ) ω`
equals `∑' s : ApproxState A, (q^2 + ω l^2) * π̃_{q,l}` for `stationaryApproxMeasure A`. -/
theorem approxCongestionCost_eq_tsum (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (omega : ℝ) :
    ∑' s : ApproxState A,
      ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) *
        approxStateProb (stationaryApproxMeasure A hlam hmu hlt) s.1.1 s.1.2 =
      approxCongestionCost A (loadFactor lam mu) omega := by
  set r : ℝ := loadFactor lam mu
  have hr_pos : 0 < r := div_pos hlam hmu
  have hr_lt : r < 1 := (div_lt_one hmu).mpr hlt
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr_pos]
  let f : ApproxState A → ℝ := fun s ↦
    ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) *
      approxStateProb (stationaryApproxMeasure A hlam hmu hlt) s.1.1 s.1.2
  have hf_eq : ∀ s : ApproxState A,
      f s = ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) * approxStationaryDist A lam mu s :=
    fun s ↦ by
      dsimp only [f]
      rw [approxStateProb_stationary_eq A hlam hmu hlt s.1.1 s.1.2, dite_eq_left s.2]
  have hsumm_n2 : Summable fun l : ℕ ↦ (l : ℝ) ^ 2 * r ^ l :=
    (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable
  have hsumm_geom : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr_pos.le hr_lt
  have hsumm_row : ∀ q : Fin (A + 1), Summable fun l : ℕ ↦
      f ((approxStateSplit A).symm (Sum.inr (q, l))) := fun q ↦ by
    have hq1 : Summable fun l : ℕ ↦
        approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) := by
      rw [← summable_nat_add_iff 1]
      have hsub : ∀ k : ℕ, approxStationaryDist A lam mu
          (ApproxState.mkSucc q.1 (k + 1) (Nat.lt_succ_iff.mp q.2)) =
          (r ^ (A + 2) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * r ^ k := fun k ↦ by
        rw [approxStationaryDist_mkSucc_succ, show A + k + 2 = (A + 2) + k by omega, pow_add]
        simp only [r, loadFactor_eq]
        ring
      simp_rw [hsub]
      exact hsumm_geom.mul_left _
    have hq2 : Summable fun l : ℕ ↦ (l : ℝ) ^ 2 *
        approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) := by
      have hsub : ∀ l : ℕ, (l : ℝ) ^ 2 * approxStationaryDist A lam mu
          (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) =
          (r ^ (A + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * ((l : ℝ) ^ 2 * r ^ l) := fun l ↦ by
        cases l with
        | zero => simp
        | succ k =>
          rw [approxStationaryDist_mkSucc_succ, show A + k + 2 = (A + 1) + (k + 1) by omega]
          simp only [r, loadFactor_eq, pow_add]
          ring
      simp_rw [hsub]
      exact hsumm_n2.mul_left _
    have hadd := (hq1.mul_left (((q.1 : ℝ) + 1) ^ 2)).add (hq2.mul_left omega)
    refine hadd.congr fun l ↦ ?_
    rw [approxStateSplit_symm_inr, hf_eq, ApproxState.mkSucc_val]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hprod_summ : Summable fun p : Fin (A + 1) × ℕ ↦
      f ((approxStateSplit A).symm (Sum.inr p)) := by
    have hsum_rows : Summable fun p : Fin (A + 1) × ℕ ↦
        ∑ q : Fin (A + 1), if p.1 = q then f ((approxStateSplit A).symm (Sum.inr (q, p.2)))
          else 0 := by
      refine summable_sum fun q _ ↦ ?_
      have hinj : Function.Injective (fun l : ℕ ↦ (q, l)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
      have hsub : Summable (Function.extend (fun l : ℕ ↦ (q, l))
          (fun l ↦ f ((approxStateSplit A).symm (Sum.inr (q, l)))) 0) :=
        (summable_extend_zero hinj).mpr (hsumm_row q)
      refine hsub.congr fun p ↦ ?_
      by_cases hp : p.1 = q
      · rw [ite_eq_left hp]
        have hp_eq : p = (q, p.2) := Prod.ext hp rfl
        conv_lhs => rw [hp_eq]
        exact hinj.extend_apply _ 0 p.2
      · rw [ite_eq_right hp]
        refine Function.extend_apply' _ _ _ ?_
        rintro ⟨l, rfl⟩
        exact hp rfl
    refine hsum_rows.congr fun p ↦ ?_
    rw [Finset.sum_eq_single p.1]
    · rw [ite_eq_left rfl]
    · intro q _ hne
      exact ite_eq_right hne.symm
    · intro h
      exact absurd (Finset.mem_univ p.1) h
  have hfin_summ : Summable fun u : Unit ↦ f ((approxStateSplit A).symm (Sum.inl u)) :=
    Summable.of_finite
  change ∑' s : ApproxState A, f s = _
  rw [← (approxStateSplit A).symm.tsum_eq,
    Summable.tsum_sum (f := fun x ↦ f ((approxStateSplit A).symm x)) hfin_summ hprod_summ,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu),
    approxStateSplit_symm_inl, hf_eq, ApproxState.zero_val]
  simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul]
  rw [hprod_summ.tsum_prod' hsumm_row, tsum_fintype]
  have hrow_val : ∀ q : Fin (A + 1),
      (∑' l : ℕ, f ((approxStateSplit A).symm (Sum.inr (q, l)))) =
        ((q.1 : ℝ) + 1) ^ 2 * ((1 - r) * r ^ (q.1 + 1) / (1 - r ^ (A + 1))) +
          omega * (r ^ (A + 2) * (1 + r) / ((1 - r) * (1 - r ^ (A + 1)))) := fun q ↦ by
    have hq1 : Summable fun l : ℕ ↦
        approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) := by
      rw [← summable_nat_add_iff 1]
      have hsub : ∀ k : ℕ, approxStationaryDist A lam mu
          (ApproxState.mkSucc q.1 (k + 1) (Nat.lt_succ_iff.mp q.2)) =
          (r ^ (A + 2) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * r ^ k := fun k ↦ by
        rw [approxStationaryDist_mkSucc_succ, show A + k + 2 = (A + 2) + k by omega,
          pow_add]
        simp only [r, loadFactor_eq]
        ring
      simp_rw [hsub]
      exact hsumm_geom.mul_left _
    have hq2 : Summable fun l : ℕ ↦ (l : ℝ) ^ 2 *
        approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) := by
      have hsub : ∀ l : ℕ, (l : ℝ) ^ 2 * approxStationaryDist A lam mu
          (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) =
          (r ^ (A + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) * ((l : ℝ) ^ 2 * r ^ l) := fun l ↦ by
        cases l with
        | zero => simp
        | succ k =>
          rw [approxStationaryDist_mkSucc_succ, show A + k + 2 = (A + 1) + (k + 1) by omega]
          simp only [r, loadFactor_eq, pow_add]
          ring
      simp_rw [hsub]
      exact hsumm_n2.mul_left _
    have hsplit : ∀ l : ℕ, f ((approxStateSplit A).symm (Sum.inr (q, l))) =
        ((q.1 : ℝ) + 1) ^ 2 *
          approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2)) +
        omega * ((l : ℝ) ^ 2 *
          approxStationaryDist A lam mu (ApproxState.mkSucc q.1 l (Nat.lt_succ_iff.mp q.2))) :=
      fun l ↦ by
        rw [approxStateSplit_symm_inr, hf_eq, ApproxState.mkSucc_val]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    simp_rw [hsplit]
    rw [(hq1.mul_left (((q.1 : ℝ) + 1) ^ 2)).tsum_add (hq2.mul_left omega),
      tsum_mul_left, tsum_mul_left,
      approx_fixed_q_l0_plus_tail hlam hmu hlt q,
      approx_fixed_q_l_second_moment hlam hmu hlt q]
  simp_rw [hrow_val]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    approxCongestionCost_def, approxLoungeCoeff_def]
  have hsum_q : (∑ q : Fin (A + 1),
      ((q.1 : ℝ) + 1) ^ 2 * ((1 - r) * r ^ (q.1 + 1) / (1 - r ^ (A + 1)))) =
      (∑ q ∈ Finset.Icc 1 (A + 1), (q : ℝ) ^ 2 * (1 - r) * r ^ q) / (1 - r ^ (A + 1)) := by
    rw [Finset.sum_div, Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * ((1 - r) * r ^ (k + 1) / (1 - r ^ (A + 1))))]
    refine Finset.sum_bij' (fun k _ ↦ k + 1) (fun q _ ↦ q - 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun q hq ↦ by rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega)
      (fun q hq ↦ by rw [Finset.mem_Icc] at hq; omega)
      (fun k _ ↦ by push_cast; ring)
  rw [hsum_q]
  push_cast
  ring

private lemma sum_Icc_sq_geom_identity (A : ℕ) {rho : ℝ} (h1 : rho ≠ 1) :
    ∑ q ∈ Finset.Icc 1 (A + 1), (q : ℝ) ^ 2 * (1 - rho) * rho ^ q =
      mm1CongestionCost rho * (1 - rho ^ (A + 1)) -
        (A + 1 : ℝ) * rho ^ (A + 2) * ((A + 1 : ℝ) + 2 / (1 - rho)) := by
  have h1r : 1 - rho ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [mm1CongestionCost_eq]
  induction A with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul,
      pow_one]
    field_simp [h1r]
    ring
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast
    rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, pow_succ rho (k + 1),
      pow_succ rho (k + 2)]
    field_simp [h1r]
    ring

private noncomputable def approxK (A : ℕ) (rho : ℝ) : ℝ :=
  (A + 1 : ℝ) * rho ^ (A + 2) / (1 - rho ^ (A + 1))

private noncomputable def approxC (A : ℕ) (rho : ℝ) : ℝ :=
  (A + 1 : ℝ) + 2 / (1 - rho)

private noncomputable def approxW (rho omega : ℝ) : ℝ :=
  omega * (1 + rho) / (1 - rho)

private noncomputable def approxR (A : ℕ) (rho : ℝ) : ℝ :=
  approxC A rho - approxK (A + 1) rho / (approxK A rho - approxK (A + 1) rho)

private lemma approxCongestionCost_sub_mm1 (A : ℕ) {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1)
    (omega : ℝ) :
    approxCongestionCost A rho omega - mm1CongestionCost rho =
      approxK A rho * (approxW rho omega - approxC A rho) := by
  have h1r : 1 - rho ≠ 0 := (sub_pos.mpr h1).ne'
  have hden : 1 - rho ^ (A + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero A))).ne'
  rw [approxCongestionCost_def, approxLoungeCoeff_def, sum_Icc_sq_geom_identity A h1.ne,
    approxK, approxC, approxW]
  field_simp [h1r, hden]
  ring

private lemma approxK_pos (A : ℕ) {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) :
    0 < approxK A rho := by
  rw [approxK]
  exact div_pos (mul_pos (by positivity) (pow_pos h0 _))
    (sub_pos.mpr (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero A)))

private lemma approxK_strictAnti_succ (A : ℕ) {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) :
    approxK (A + 1) rho < approxK A rho := by
  have hden0 : 0 < 1 - rho ^ (A + 1) := sub_pos.mpr (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero A))
  have hden1 : 0 < 1 - rho ^ (A + 2) := sub_pos.mpr (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero _))
  rw [approxK, approxK, show A + 1 + 1 = A + 2 by omega, show A + 1 + 2 = A + 3 by omega,
    div_lt_div_iff₀ hden1 hden0]
  have hdiff : ((A + 1 : ℝ) * rho ^ (A + 2)) * (1 - rho ^ (A + 2)) -
      ((A + 2 : ℝ) * rho ^ (A + 3)) * (1 - rho ^ (A + 1)) =
      rho ^ (A + 2) * ((1 - rho) * ∑ k ∈ Finset.range (A + 1), (1 - rho ^ (k + 1))) := by
    clear hden0 hden1
    induction A with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, mul_add, pow_succ rho (m + 2)]
      have hid : rho ^ (m + 2) * ((1 - rho) * ∑ k ∈ Finset.range (m + 1), (1 - rho ^ (k + 1))) =
          ((m + 1 : ℝ) * rho ^ (m + 2)) * (1 - rho ^ (m + 2)) -
            ((m + 2 : ℝ) * rho ^ (m + 3)) * (1 - rho ^ (m + 1)) := ih.symm
      calc (((m + 1 : ℕ) + 1 : ℝ) * rho ^ (m + 1 + 2)) * (1 - rho ^ (m + 1 + 2)) -
            (((m + 1 : ℕ) + 2 : ℝ) * rho ^ (m + 1 + 3)) * (1 - rho ^ (m + 1 + 1))
          = rho * (rho ^ (m + 2) *
              ((1 - rho) * ∑ k ∈ Finset.range (m + 1), (1 - rho ^ (k + 1)))) +
            rho ^ (m + 1 + 2) * ((1 - rho) * (1 - rho ^ (m + 1 + 1))) := by
              rw [hid]
              push_cast
              rw [show rho ^ (m + 1 + 2) = rho ^ (m + 2) * rho by rw [pow_succ],
                show rho ^ (m + 1 + 3) = rho ^ (m + 3) * rho by rw [pow_succ],
                show rho ^ (m + 1 + 1) = rho ^ (m + 2) by rfl]
              ring
        _ = (rho ^ (m + 2) * rho) * ((1 - rho) * ∑ k ∈ Finset.range (m + 1), (1 - rho ^ (k + 1))) +
            (rho ^ (m + 2) * rho) * ((1 - rho) * (1 - rho ^ (m + 1 + 1))) := by
              rw [show rho ^ (m + 1 + 2) = rho ^ (m + 2) * rho by rw [pow_succ]]; ring
  have heq_rhs : ((A + 1 : ℝ) * rho ^ (A + 2)) * (1 - rho ^ (A + 2)) -
      ((A + 2 : ℝ) * rho ^ (A + 3)) * (1 - rho ^ (A + 1)) =
      ((A + 1 : ℝ) * rho ^ (A + 2)) * (1 - rho ^ (A + 2)) -
      (((A + 1 : ℕ) + 1 : ℝ) * rho ^ (A + 3)) * (1 - rho ^ (A + 1)) := by
    push_cast; ring
  rw [← sub_pos, ← heq_rhs, hdiff]
  refine mul_pos (pow_pos h0 _) (mul_pos (sub_pos.mpr h1) (Finset.sum_pos (fun k _ ↦ ?_) ?_))
  · exact sub_pos.mpr (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero k))
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos A)⟩

/-- Strict antitone monotonicity of `A ↦ approxLoungeCoeff A ρ` for `0 < ρ < 1`:
higher queue threshold `A` lowers the marginal congestion weight of `ω` in `G(A)`, yielding
Topkis decreasing differences (`G(A, ω)` is submodular in `(A, -ω)`). -/
theorem approxLoungeCoeff_strictAnti {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) :
    StrictAnti (fun A ↦ approxLoungeCoeff A rho) := by
  refine strictAnti_nat_of_succ_lt fun A ↦ ?_
  have h1r : 0 < 1 + rho := by linarith
  have hpos : 0 < (1 + rho) / (1 - rho) := div_pos h1r (sub_pos.mpr h1)
  have hrew : ∀ B : ℕ, approxLoungeCoeff B rho = ((1 + rho) / (1 - rho)) * approxK B rho := by
    intro B
    rw [approxLoungeCoeff_def, approxK]
    have h1' : 1 - rho ≠ 0 := (sub_pos.mpr h1).ne'
    have h2 : 1 - rho ^ (B + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero B))).ne'
    field_simp [h1', h2]
  rw [hrew, hrew]
  exact mul_lt_mul_of_pos_left (approxK_strictAnti_succ A h0 h1) hpos

/-- Monotonicity of optimal thresholds with respect to `ω`: for every `0 < ρ < 1` and `ω₁ < ω₂`,
any global minimizer `A₁*` under `ω₁` and any global minimizer `A₂*` under `ω₂` over a shared
subset `S ⊆ ℕ` satisfy `A₁* ≤ A₂*`. -/
theorem approxOptimalA_monotone_omega {rho omega1 omega2 : ℝ} (h0 : 0 < rho) (h1 : rho < 1)
    (homega : omega1 < omega2) {S : Finset ℕ} {A1 A2 : ℕ}
    (hA1_mem : A1 ∈ S) (hA2_mem : A2 ∈ S)
    (hmin1 : ∀ A ∈ S, approxCongestionCost A1 rho omega1 ≤ approxCongestionCost A rho omega1)
    (hmin2 : ∀ A ∈ S, approxCongestionCost A2 rho omega2 ≤ approxCongestionCost A rho omega2) :
    A1 ≤ A2 := by
  by_contra hlt
  push Not at hlt
  have hopt1 := hmin1 A2 hA2_mem
  have hopt2 := hmin2 A1 hA1_mem
  have hdiff : 0 ≤ (omega2 - omega1) * (approxLoungeCoeff A1 rho - approxLoungeCoeff A2 rho) := by
    have heq : (omega2 - omega1) * (approxLoungeCoeff A1 rho - approxLoungeCoeff A2 rho) =
        (approxCongestionCost A1 rho omega2 - approxCongestionCost A2 rho omega2) -
          (approxCongestionCost A1 rho omega1 - approxCongestionCost A2 rho omega1) := by
      simp only [approxCongestionCost_def]
      ring
    linarith [sub_nonpos.mpr hopt1, sub_nonneg.mpr hopt2]
  have hneg : (omega2 - omega1) * (approxLoungeCoeff A1 rho - approxLoungeCoeff A2 rho) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr homega)
      (sub_neg.mpr (approxLoungeCoeff_strictAnti h0 h1 hlt))
  exact hneg.not_ge hdiff

private lemma approxCongestionCost_succ_sub (A : ℕ) {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1)
    (omega : ℝ) :
    approxCongestionCost (A + 1) rho omega - approxCongestionCost A rho omega =
      (approxK A rho - approxK (A + 1) rho) * (approxR A rho - approxW rho omega) := by
  have hk_ne : approxK A rho - approxK (A + 1) rho ≠ 0 :=
    (sub_pos.mpr (approxK_strictAnti_succ A h0 h1)).ne'
  have heq : approxCongestionCost (A + 1) rho omega - approxCongestionCost A rho omega =
      (approxCongestionCost (A + 1) rho omega - mm1CongestionCost rho) -
        (approxCongestionCost A rho omega - mm1CongestionCost rho) := by ring
  rw [heq, approxCongestionCost_sub_mm1 (A + 1) h0 h1 omega,
    approxCongestionCost_sub_mm1 A h0 h1 omega]
  have hC : approxC (A + 1) rho = approxC A rho + 1 := by
    rw [approxC, approxC]; push_cast; ring
  rw [approxR, hC]
  field_simp [hk_ne]
  ring

private lemma approxPoly_pos_aux (n : ℕ) (hn : 1 ≤ n) {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) :
    0 < (n : ℝ) * (n + 1 : ℝ) - 2 * (n : ℝ) * (n + 2 : ℝ) * rho +
        (n + 1 : ℝ) * (n + 2 : ℝ) * rho ^ 2 - 2 * rho ^ (n + 2) := by
  have hid : (n : ℝ) * (n + 1 : ℝ) - 2 * (n : ℝ) * (n + 2 : ℝ) * rho +
        (n + 1 : ℝ) * (n + 2 : ℝ) * rho ^ 2 - 2 * rho ^ (n + 2) =
      (1 - rho) ^ 3 *
        ∑ k ∈ Finset.range n, (((n - k : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) * rho ^ k := by
    clear hn h0 h1
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ k ∈ Finset.range (m + 1),
          (((m + 1 - k : ℕ) : ℝ) * ((m + 1 - k + 1 : ℕ) : ℝ)) * rho ^ k =
          ((m + 1 : ℝ) * (m + 2 : ℝ)) +
            rho * ∑ j ∈ Finset.range m,
              (((m - j : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) * rho ^ j := by
        rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by simp only [Nat.sub_zero, pow_zero, mul_one]; push_cast; ring)
          (Finset.sum_congr rfl fun j hj ↦ ?_)
        rw [Finset.mem_range] at hj
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub, pow_succ']
        push_cast
        ring
      rw [hsplit]
      have h_alg :
          ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) -
              2 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 2 : ℝ) * rho +
              ((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ) * rho ^ 2 -
              2 * rho ^ ((m + 1) + 2) =
          (1 - rho) ^ 3 * ((m + 1 : ℝ) * (m + 2 : ℝ)) +
            rho * ((m : ℝ) * (m + 1 : ℝ) - 2 * (m : ℝ) * (m + 2 : ℝ) * rho +
              (m + 1 : ℝ) * (m + 2 : ℝ) * rho ^ 2 - 2 * rho ^ (m + 2)) := by
        push_cast
        rw [show rho ^ (m + 1 + 2) = rho * rho ^ (m + 2) by rw [pow_succ']]
        ring
      calc ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) -
              2 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 2 : ℝ) * rho +
              ((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ) * rho ^ 2 -
              2 * rho ^ ((m + 1) + 2)
          = (1 - rho) ^ 3 * ((m + 1 : ℝ) * (m + 2 : ℝ)) +
              rho * ((m : ℝ) * (m + 1 : ℝ) - 2 * (m : ℝ) * (m + 2 : ℝ) * rho +
                (m + 1 : ℝ) * (m + 2 : ℝ) * rho ^ 2 - 2 * rho ^ (m + 2)) := h_alg
        _ = (1 - rho) ^ 3 * ((m + 1 : ℝ) * (m + 2 : ℝ)) +
              rho * ((1 - rho) ^ 3 * ∑ j ∈ Finset.range m,
                (((m - j : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) * rho ^ j) := by rw [ih]
        _ = (1 - rho) ^ 3 * (((m + 1 : ℝ) * (m + 2 : ℝ)) +
              rho * ∑ j ∈ Finset.range m,
                (((m - j : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) * rho ^ j) := by ring
  rw [hid]
  refine mul_pos (pow_pos (sub_pos.mpr h1) 3) (Finset.sum_pos (fun k hk ↦ ?_) ?_)
  · rw [Finset.mem_range] at hk
    have hpos1 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    have hpos2 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k + 1)
    exact mul_pos (mul_pos hpos1 hpos2) (pow_pos h0 k)
  · exact ⟨0, Finset.mem_range.mpr hn⟩

private lemma approxR_strictMono (A : ℕ) {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) :
    approxR A rho < approxR (A + 1) rho := by
  have h1d : 0 < approxK A rho - approxK (A + 1) rho :=
    sub_pos.mpr (approxK_strictAnti_succ A h0 h1)
  have h2d : 0 < approxK (A + 1) rho - approxK (A + 2) rho :=
    sub_pos.mpr (approxK_strictAnti_succ (A + 1) h0 h1)
  have hC : approxC (A + 1) rho = approxC A rho + 1 := by
    rw [approxC, approxC]; push_cast; ring
  have hsub : approxR (A + 1) rho - approxR A rho =
      (approxK A rho * (approxK (A + 1) rho - approxK (A + 2) rho) -
        approxK (A + 2) rho * (approxK A rho - approxK (A + 1) rho)) /
        ((approxK A rho - approxK (A + 1) rho) * (approxK (A + 1) rho - approxK (A + 2) rho)) := by
    rw [approxR, approxR, hC]
    field_simp [h1d.ne', h2d.ne']
    ring
  rw [← sub_pos, hsub]
  refine div_pos ?_ (mul_pos h1d h2d)
  have hk0 : 0 < approxK A rho := approxK_pos A h0 h1
  have hk1 : 0 < approxK (A + 1) rho := approxK_pos (A + 1) h0 h1
  have hk2 : 0 < approxK (A + 2) rho := approxK_pos (A + 2) h0 h1
  have hinv : (approxK (A + 2) rho)⁻¹ - 2 * (approxK (A + 1) rho)⁻¹ + (approxK A rho)⁻¹ =
      ((approxK A rho * (approxK (A + 1) rho - approxK (A + 2) rho) -
        approxK (A + 2) rho * (approxK A rho - approxK (A + 1) rho)) /
        (approxK A rho * approxK (A + 1) rho * approxK (A + 2) rho)) := by
    field_simp [hk0.ne', hk1.ne', hk2.ne']
    ring
  have hinv_eq : (approxK (A + 2) rho)⁻¹ - 2 * (approxK (A + 1) rho)⁻¹ + (approxK A rho)⁻¹ =
      (((A + 1 : ℕ) : ℝ) * (((A + 1 : ℕ) : ℝ) + 1) -
          2 * ((A + 1 : ℕ) : ℝ) * (((A + 1 : ℕ) : ℝ) + 2) * rho +
          (((A + 1 : ℕ) : ℝ) + 1) * (((A + 1 : ℕ) : ℝ) + 2) * rho ^ 2 -
          2 * rho ^ ((A + 1) + 2)) /
        ((A + 1 : ℝ) * (A + 2 : ℝ) * (A + 3 : ℝ) * rho ^ (A + 4)) := by
    have hr0 : rho ≠ 0 := h0.ne'
    rw [approxK, approxK, approxK, inv_div, inv_div, inv_div,
      show A + 1 + 1 = A + 2 by omega, show A + 1 + 2 = A + 3 by omega,
      show A + 2 + 1 = A + 3 by omega, show A + 2 + 2 = A + 4 by omega,
      show (A + 1 : ℕ) + 2 = A + 3 by omega]
    push_cast
    rw [show rho ^ (A + 4) = rho ^ (A + 1) * rho ^ 3 by rw [← pow_add],
      show rho ^ (A + 2) = rho ^ (A + 1) * rho by rw [pow_succ],
      show rho ^ (A + 3) = rho ^ (A + 1) * rho ^ 2 by rw [← pow_add]]
    field_simp [hr0]
    ring
  have hinv_pos :
      0 < (approxK (A + 2) rho)⁻¹ - 2 * (approxK (A + 1) rho)⁻¹ + (approxK A rho)⁻¹ := by
    rw [hinv_eq]
    exact div_pos (approxPoly_pos_aux (A + 1) (Nat.succ_pos A) h0 h1)
      (mul_pos (by positivity) (pow_pos h0 _))
  rw [hinv, div_pos_iff] at hinv_pos
  exact hinv_pos.elim And.left fun ⟨_, hneg⟩ ↦ absurd (mul_pos (mul_pos hk0 hk1) hk2) hneg.not_gt

/-- **Strict discrete unimodality of `A ↦ approxCongestionCost A ρ ω`:** for every `0 < ρ < 1`
and `ω : ℝ`: (1) if `G(A + 1) ≤ G(A)`, then `G(k + 1) < G(k)` for every `k < A`, and
(2) if `G(A) ≤ G(A + 1)`, then `G(k) < G(k + 1)` for every `k > A`. -/
theorem approxCongestionCost_unimodal {rho : ℝ} (h0 : 0 < rho) (h1 : rho < 1) (omega : ℝ) :
    (∀ A k : ℕ, k < A →
      approxCongestionCost (A + 1) rho omega ≤ approxCongestionCost A rho omega →
      approxCongestionCost (k + 1) rho omega < approxCongestionCost k rho omega) ∧
    (∀ A k : ℕ, A < k →
      approxCongestionCost A rho omega ≤ approxCongestionCost (A + 1) rho omega →
      approxCongestionCost k rho omega < approxCongestionCost (k + 1) rho omega) := by
  have hR : StrictMono (fun B ↦ approxR B rho) :=
    strictMono_nat_of_lt_succ fun B ↦ approxR_strictMono B h0 h1
  refine ⟨fun A k hk hle ↦ ?_, fun A k hk hle ↦ ?_⟩
  · have hposA : 0 < approxK A rho - approxK (A + 1) rho :=
      sub_pos.mpr (approxK_strictAnti_succ A h0 h1)
    have hposk : 0 < approxK k rho - approxK (k + 1) rho :=
      sub_pos.mpr (approxK_strictAnti_succ k h0 h1)
    have hsub : approxCongestionCost (A + 1) rho omega - approxCongestionCost A rho omega ≤ 0 :=
      sub_nonpos.mpr hle
    rw [approxCongestionCost_succ_sub A h0 h1 omega] at hsub
    have hRA : approxR A rho ≤ approxW rho omega :=
      sub_nonpos.mp ((mul_nonpos_iff.mp hsub).elim (fun ⟨_, hb⟩ ↦ hb)
        (fun ⟨ha, _⟩ ↦ absurd hposA ha.not_gt))
    have hRk : approxR k rho < approxW rho omega := (hR hk).trans_le hRA
    rw [← sub_neg, approxCongestionCost_succ_sub k h0 h1 omega]
    exact mul_neg_of_pos_of_neg hposk (sub_neg.mpr hRk)
  · have hposA : 0 < approxK A rho - approxK (A + 1) rho :=
      sub_pos.mpr (approxK_strictAnti_succ A h0 h1)
    have hposk : 0 < approxK k rho - approxK (k + 1) rho :=
      sub_pos.mpr (approxK_strictAnti_succ k h0 h1)
    have hsub : 0 ≤ approxCongestionCost (A + 1) rho omega - approxCongestionCost A rho omega :=
      sub_nonneg.mpr hle
    rw [approxCongestionCost_succ_sub A h0 h1 omega] at hsub
    have hRA : approxW rho omega ≤ approxR A rho :=
      sub_nonneg.mp ((mul_nonneg_iff.mp hsub).elim (fun ⟨_, hb⟩ ↦ hb)
        (fun ⟨ha, _⟩ ↦ absurd hposA ha.not_gt))
    have hRk : approxW rho omega < approxR k rho := hRA.trans_lt (hR hk)
    rw [← sub_pos, approxCongestionCost_succ_sub k h0 h1 omega]
    exact mul_pos hposk (sub_pos.mpr hRk)

/-- Exact `M/M/1` baseline congestion costs `G_o`: at `ρ ∈ {2/5, 11/20, 7/10}`, `G_o` equals
`14/9`, `341/81`, and `119/9` respectively. -/
theorem benchmark_mm1CongestionCost_values :
    mm1CongestionCost (2 / 5) = 14 / 9 ∧
      mm1CongestionCost (11 / 20) = 341 / 81 ∧
      mm1CongestionCost (7 / 10) = 119 / 9 := by
  simp only [mm1CongestionCost_eq]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private lemma approxCongestionCost_bench_04 :
    approxCongestionCost 0 (2 / 5) (6 / 5) = 86 / 75 ∧
      approxCongestionCost 1 (2 / 5) (6 / 5) = 614 / 525 := by
  simp only [approxCongestionCost_def, approxLoungeCoeff_def]
  have hs0 : Finset.Icc 1 (0 + 1) = {1} := by decide
  have hs1 : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
  rw [hs0, hs1, Finset.sum_singleton, Finset.sum_pair (by decide)]
  refine ⟨by norm_num, by norm_num⟩

private lemma approxCongestionCost_bench_055 :
    approxCongestionCost 0 (11 / 20) (6 / 5) = 8987 / 2700 ∧
      approxCongestionCost 1 (11 / 20) (6 / 5) = 65021 / 20925 ∧
      approxCongestionCost 2 (11 / 20) (6 / 5) = 2080397 / 666900 := by
  simp only [approxCongestionCost_def, approxLoungeCoeff_def]
  have hs0 : Finset.Icc 1 (0 + 1) = {1} := by decide
  have hs1 : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
  have hs2 : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
  rw [hs0, hs1, hs2, Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_insert
    (by decide), Finset.sum_pair (by decide)]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private lemma approxCongestionCost_bench_07 :
    approxCongestionCost 3 (7 / 10) (6 / 5) = 1862021 / 189975 ∧
      approxCongestionCost 4 (7 / 10) (6 / 5) = 8137171 / 831930 ∧
      approxCongestionCost 5 (7 / 10) (6 / 5) = 73064747 / 7352925 := by
  simp only [approxCongestionCost_def, approxLoungeCoeff_def]
  have hs3 : Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} := by decide
  have hs4 : Finset.Icc 1 (4 + 1) = {1, 2, 3, 4, 5} := by decide
  have hs5 : Finset.Icc 1 (5 + 1) = {1, 2, 3, 4, 5, 6} := by decide
  rw [hs3, hs4, hs5]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private lemma approxCongestionCost_strict_lt_right {rho omega : ℝ} (h0 : 0 < rho)
    (h1 : rho < 1) {k0 : ℕ}
    (hlt : approxCongestionCost k0 rho omega < approxCongestionCost (k0 + 1) rho omega) :
    ∀ n : ℕ, k0 < n → approxCongestionCost k0 rho omega < approxCongestionCost n rho omega := by
  have hinc := (approxCongestionCost_unimodal h0 h1 omega).2
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hm
    · exact hlt
    · exact (ih hm).trans (hinc k0 m hm hlt.le)

private lemma approxCongestionCost_strict_lt_left {rho omega : ℝ} (h0 : 0 < rho)
    (h1 : rho < 1) {k0 : ℕ} (hk0 : 1 ≤ k0)
    (hlt : approxCongestionCost k0 rho omega < approxCongestionCost (k0 - 1) rho omega) :
    ∀ n : ℕ, n < k0 → approxCongestionCost k0 rho omega < approxCongestionCost n rho omega := by
  have hdec := (approxCongestionCost_unimodal h0 h1 omega).1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k0 ≠ 0)
  rw [Nat.succ_sub_one] at hlt
  intro n hn
  have hchain : ∀ d : ℕ, n + d ≤ k' + 1 →
      approxCongestionCost (n + d) rho omega < approxCongestionCost n rho omega ∨ d = 0 := by
    intro d hd
    induction d with
    | zero => exact Or.inr rfl
    | succ m ih =>
      have hstep : approxCongestionCost (n + m + 1) rho omega <
          approxCongestionCost (n + m) rho omega := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hd) with hm | hm
        · have hm' : n + m = k' := by omega
          rw [hm']; exact hlt
        · exact hdec k' (n + m) (by omega) hlt.le
      rcases ih (by omega) with hlt_m | rfl
      · exact Or.inl (hstep.trans hlt_m)
      · exact Or.inl hstep
  rcases hchain (k' + 1 - n) (by omega) with hres | hzero
  · rwa [Nat.add_sub_cancel' (le_of_lt hn)] at hres
  · omega

/-- Global optimal threshold verification at `ω = 6/5`: the global minimizer of
`A ↦ approxCongestionCost A ρ (6 / 5)` over all `A : ℕ` is uniquely `A* = 0` for `ρ = 2/5`,
`A* = 1` for `ρ = 11/20`, and `A* = 4` for `ρ = 7/10`, each strictly below `G_o`. -/
theorem benchmark_optimal_thresholds :
    (∀ A : ℕ, A ≠ 0 →
        approxCongestionCost 0 (2 / 5) (6 / 5) < approxCongestionCost A (2 / 5) (6 / 5)) ∧
      approxCongestionCost 0 (2 / 5) (6 / 5) < mm1CongestionCost (2 / 5) ∧
      (∀ A : ℕ, A ≠ 1 →
        approxCongestionCost 1 (11 / 20) (6 / 5) < approxCongestionCost A (11 / 20) (6 / 5)) ∧
      approxCongestionCost 1 (11 / 20) (6 / 5) < mm1CongestionCost (11 / 20) ∧
      (∀ A : ℕ, A ≠ 4 →
        approxCongestionCost 4 (7 / 10) (6 / 5) < approxCongestionCost A (7 / 10) (6 / 5)) ∧
      approxCongestionCost 4 (7 / 10) (6 / 5) < mm1CongestionCost (7 / 10) := by
  obtain ⟨h40, h41⟩ := approxCongestionCost_bench_04
  obtain ⟨h550, h551, h552⟩ := approxCongestionCost_bench_055
  obtain ⟨h73, h74, h75⟩ := approxCongestionCost_bench_07
  obtain ⟨hgo4, hgo55, hgo7⟩ := benchmark_mm1CongestionCost_values
  have hu4 := approxCongestionCost_strict_lt_right (rho := 2 / 5) (omega := 6 / 5)
    (by norm_num) (by norm_num) (by rw [h40, h41]; norm_num)
  have hu55_r := approxCongestionCost_strict_lt_right (rho := 11 / 20) (omega := 6 / 5)
    (by norm_num) (by norm_num) (by rw [h551, h552]; norm_num)
  have hu55_l := approxCongestionCost_strict_lt_left (rho := 11 / 20) (omega := 6 / 5)
    (by norm_num) (by norm_num) (k0 := 1) le_rfl (by rw [h551, h550]; norm_num)
  have hu7_r := approxCongestionCost_strict_lt_right (rho := 7 / 10) (omega := 6 / 5)
    (by norm_num) (by norm_num) (by rw [h74, h75]; norm_num)
  have hu7_l := approxCongestionCost_strict_lt_left (rho := 7 / 10) (omega := 6 / 5)
    (by norm_num) (by norm_num) (k0 := 4) (by omega) (by rw [h74, h73]; norm_num)
  refine ⟨fun A hne ↦ hu4 A (Nat.pos_of_ne_zero hne), by rw [h40, hgo4]; norm_num,
    fun A hne ↦ ?_, by rw [h551, hgo55]; norm_num,
    fun A hne ↦ ?_, by rw [h74, hgo7]; norm_num⟩
  · rcases lt_trichotomy A 1 with hlt | rfl | hgt
    · exact hu55_l A hlt
    · exact absurd rfl hne
    · exact hu55_r A hgt
  · rcases lt_trichotomy A 4 with hlt | rfl | hgt
    · exact hu7_l A hlt
    · exact absurd rfl hne
    · exact hu7_r A hgt

/-- Admissibility check for the benchmark thresholds (`μ = 5/2, ν = 1/10`): `A* = 0, 1, 4` at
`ρ = 2/5, 11/20, 7/10` (as well as the non-convexity witness points `2, 3, 4` at `ρ = 2/5`) all
lie inside `admissibleQueueThresholds`. -/
theorem benchmark_admissible_mem :
    0 ∈ admissibleQueueThresholds 1 (5 / 2) (1 / 10) ∧
      1 ∈ admissibleQueueThresholds (11 / 8) (5 / 2) (1 / 10) ∧
      4 ∈ admissibleQueueThresholds (7 / 4) (5 / 2) (1 / 10) ∧
      2 ∈ admissibleQueueThresholds 1 (5 / 2) (1 / 10) ∧
      3 ∈ admissibleQueueThresholds 1 (5 / 2) (1 / 10) ∧
      4 ∈ admissibleQueueThresholds 1 (5 / 2) (1 / 10) := by
  simp only [mem_admissibleQueueThresholds_iff]
  norm_num

/-- Non-convexity counterexample for `A ↦ approxCongestionCost A ρ ω`: at `(ρ, ω) = (2/5, 6/5)`
the second difference `G(4) - 2 G(3) + G(2)` equals `-950192 / 40812135 < 0`, and at
`(ρ, ω) = (1/5, 6/5)` the second difference `G(2) - 2 G(1) + G(0)` equals `-2 / 155 < 0`. -/
theorem exists_counterexample_approxCost_nonconvex :
    (approxCongestionCost 4 (2 / 5) (6 / 5) - 2 * approxCongestionCost 3 (2 / 5) (6 / 5) +
        approxCongestionCost 2 (2 / 5) (6 / 5) = -(950192 / 40812135)) ∧
      (approxCongestionCost 2 (1 / 5) (6 / 5) - 2 * approxCongestionCost 1 (1 / 5) (6 / 5) +
        approxCongestionCost 0 (1 / 5) (6 / 5) = -(2 / 155)) := by
  simp only [approxCongestionCost_def, approxLoungeCoeff_def]
  have hs0 : Finset.Icc 1 (0 + 1) = {1} := by decide
  have hs1 : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
  have hs2 : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
  have hs3 : Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} := by decide
  have hs4 : Finset.Icc 1 (4 + 1) = {1, 2, 3, 4, 5} := by decide
  rw [hs0, hs1, hs2, hs3, hs4]
  refine ⟨by norm_num [Finset.sum_insert, Finset.sum_singleton],
    by norm_num [Finset.sum_insert, Finset.sum_singleton]⟩

/-- Non-uniqueness counterexample for minimizers of `A ↦ approxCongestionCost A ρ ω`: there exist
valid positive parameters `(λ, μ, ν, ω)` with `λ < μ` for which both `A = 0` and `A = 1` lie in
`admissibleQueueThresholds` and globally minimize `approxCongestionCost A (λ / μ) ω` strictly
below `mm1CongestionCost (λ / μ)`. -/
theorem exists_counterexample_approxCost_nonunique_minimizer :
    ∃ (lam mu nu omega : ℝ),
      0 < lam ∧ 0 < mu ∧ 0 < nu ∧ lam < mu ∧ 0 < omega ∧
      0 ∈ admissibleQueueThresholds lam mu nu ∧
      1 ∈ admissibleQueueThresholds lam mu nu ∧
      approxCongestionCost 0 (loadFactor lam mu) omega =
        approxCongestionCost 1 (loadFactor lam mu) omega ∧
      (∀ A : ℕ, approxCongestionCost 0 (loadFactor lam mu) omega ≤
        approxCongestionCost A (loadFactor lam mu) omega) ∧
      approxCongestionCost 0 (loadFactor lam mu) omega <
        mm1CongestionCost (loadFactor lam mu) := by
  refine ⟨1, 5 / 2, 1 / 10, 9 / 7, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_admissibleQueueThresholds_iff]; norm_num
  · rw [mem_admissibleQueueThresholds_iff]; norm_num
  · simp only [loadFactor_eq, approxCongestionCost_def, approxLoungeCoeff_def]
    have hs0 : Finset.Icc 1 (0 + 1) = {1} := by decide
    have hs1 : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
    rw [hs0, hs1]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  · have hrho : loadFactor 1 (5 / 2) = 2 / 5 := by norm_num [loadFactor_eq]
    have h01 : approxCongestionCost 0 (2 / 5) (9 / 7) = 6 / 5 ∧
        approxCongestionCost 1 (2 / 5) (9 / 7) = 6 / 5 ∧
        approxCongestionCost 2 (2 / 5) (9 / 7) = 50 / 39 := by
      simp only [approxCongestionCost_def, approxLoungeCoeff_def]
      have hs0 : Finset.Icc 1 (0 + 1) = {1} := by decide
      have hs1 : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
      have hs2 : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
      rw [hs0, hs1, hs2]
      refine ⟨by norm_num [Finset.sum_insert, Finset.sum_singleton],
        by norm_num [Finset.sum_insert, Finset.sum_singleton],
        by norm_num [Finset.sum_insert, Finset.sum_singleton]⟩
    have h12 : approxCongestionCost 1 (2 / 5) (9 / 7) <
        approxCongestionCost 2 (2 / 5) (9 / 7) := by
      rw [h01.2.1, h01.2.2]; norm_num
    have hright := approxCongestionCost_strict_lt_right (rho := 2 / 5) (omega := 9 / 7)
      (by norm_num) (by norm_num) h12
    intro A
    rw [hrho]
    rcases Nat.lt_trichotomy A 1 with hlt0 | rfl | hgt1
    · have hA0 : A = 0 := by omega
      subst hA0; exact le_rfl
    · rw [h01.1, h01.2.1]
    · exact (le_of_eq (by rw [h01.1, h01.2.1])).trans (hright A hgt1).le
  · simp only [loadFactor_eq, approxCongestionCost_def, approxLoungeCoeff_def,
      mm1CongestionCost_eq]
    have hs0 : Finset.Icc 1 (0 + 1) = {1} := by decide
    rw [hs0]
    norm_num [Finset.sum_singleton]

/-- Joint intended-domain non-vacuity check: exhibits explicit non-degenerate parameters
`(λ, μ, ν, α, β, ω) = (3/2, 2, 2/3, 5, 1/3, 2)` (`ν ≠ 1`, `0 < λ < μ`, `0 < β < α`,
`μ - λ ≤ ν`, `ρ < Δ`, `(A_ℤ, B_ℤ) = (0, 1)`, `P_π(L > 0) > 0`, `G(A=0) < G_o`, and
`G_approx(0)` matching its exact second moment), verifying joint consistency across customer
choice, exact stationary occupancy, high-load design, and approximating cost moments. -/
theorem joint_intended_domain_nonvacuity :
    ∃ (lam mu nu alpha beta omega : ℝ),
      ∃ (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu),
        0 < beta ∧ beta < alpha ∧
        mu - lam ≤ nu ∧
        loadFactor lam mu < comfortThreshold alpha beta ∧
        customerAction lam mu nu alpha beta 1 0 = 2 ∧
        customerAction lam mu nu alpha beta 1 1 = 1 ∧
        intQueueThreshold mu nu alpha beta = 0 ∧
        sharpIntLoungeThreshold lam mu nu alpha beta = 1 ∧
        admissibleQueueThresholds lam mu nu = {0} ∧
        0 < loungeOccupancyPosProb 0 1 hlam hmu hnu hlt ∧
        exactCongestionCost 0 1 hlam hmu hnu hlt omega < mm1CongestionCost (loadFactor lam mu) ∧
        ∑' s : ApproxState 0,
          ((s.1.1 : ℝ) ^ 2 + omega * (s.1.2 : ℝ) ^ 2) *
            approxStateProb (stationaryApproxMeasure 0 hlam hmu hlt) s.1.1 s.1.2 =
          approxCongestionCost 0 (loadFactor lam mu) omega := by
  refine ⟨3 / 2, 2, 2 / 3, 5, 1 / 3, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num [loadFactor_eq, comfortThreshold_eq], ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [customerAction_eq_lounge_iff (by norm_num) (by norm_num) (by norm_num) 1 0,
      queueThreshold_eq, loungeThreshold_eq, queueThreshold_eq]
    norm_num
  · rw [customerAction_eq (by norm_num) (by norm_num) (by norm_num) 1 1]
    have hnot : ¬ (queueThreshold 2 (2 / 3) 5 (1 / 3) < ((1 : ℕ) : ℝ) ∧
        ((1 : ℕ) : ℝ) < loungeThreshold (3 / 2) 2 (2 / 3) 5 (1 / 3)) := by
      rw [queueThreshold_eq, loungeThreshold_eq, queueThreshold_eq]
      norm_num
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  · have hpair := highLoadEtaThresholds (lam := 3 / 2) (mu := 2) (nu := 2 / 3) (alpha := 5)
      (eta := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [show (1 / 3 : ℝ) = (2 / 3) * (1 / 2) by norm_num]
    exact hpair.1
  · have hpair := highLoadEtaThresholds (lam := 3 / 2) (mu := 2) (nu := 2 / 3) (alpha := 5)
      (eta := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [show (1 / 3 : ℝ) = (2 / 3) * (1 / 2) by norm_num]
    exact hpair.2
  · exact admissibleQueueThresholds_eq_singleton_zero (by norm_num) (by norm_num) (by norm_num)
  · exact loungeOccupancyPosProb_pos 0 le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · rw [exactCongestionCost_b1_zero_lt_mm1_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2, criticalLoungeWeight_eq, loadFactor_eq]
    norm_num
  · exact approxCongestionCost_eq_tsum 0 (by norm_num) (by norm_num) (by norm_num) 2

end ApproximatingDesignAnalysis

end Papers.arxiv_2504_19889

end
