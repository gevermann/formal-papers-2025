module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05906.GlobalOpt

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Strategic Queues with Priority Classes: Global Social Welfare and Optimality

This module continues the formalization of Section 5 (`\label{se:global-optimization}`) of
Maurizio D'Andrea and Marco Scarsini, "Strategic Queues with Priority Classes"
(`arXiv:2502.05906v2`), under standard Lean axioms, building on the threshold theory and
2D priority Markov chain in `Papers.«arxiv-2502.05906».GlobalOpt`.

## Main declarations

* `Papers.«arxiv-2502.05906».globalOptWelfare`: stationary two-class net social welfare per unit
  time under the threshold policy `(K_A, K_B)`.
* `Papers.«arxiv-2502.05906».globalOptClassBResidualWelfare`: class-`B` residual surplus weight
  `W_B^{(0)}(K_B)`.
* `Papers.«arxiv-2502.05906».globalOptWelfare_eq_naor_add`: exact decomposition
  `W(K_A, K_B) = W_A(K_A) + W_B^{(0)}(K_B) / Z_A(K_A)`.
* `Papers.«arxiv-2502.05906».globalOptWelfare_succ_right_sub`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_maximized_right`: exact `K_B`-increment identity and
  global optimality of `K_B = B^*` over `K_B ≤ K_A` for every fixed `K_A ≥ B^*`.
* `Papers.«arxiv-2502.05906».globalOptWelfare_succ_left_sub`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_maximized_left_of_lamB_zero`: exact `K_A`-increment
  identity showing the class-`B` externality shift on class-`A` admissions, and recovery of `M_A^*`
  optimality at `λ_B = 0`.
* `Papers.«arxiv-2502.05906».globalOptAThresholdAdj`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_maximized_joint`: repaired `B`-adjusted class-`A`
  threshold and full joint optimality over all `K_B ≤ K_A` when `0 < C_A ≤ C_B` and `0 ≤ R_B ≤ R_A`.
* `Papers.«arxiv-2502.05906».globalOpt_joint_threshold_counterexample`,
  `Papers.«arxiv-2502.05906».globalOpt_below_BThreshold_counterexample`: explicit counterexamples
  showing that `(M_A^*, B^*)` fails to maximize two-class welfare when `λ_B > 0`, and that
  `K_A < B^*` can dominate `K_A ≥ B^*` when `C_B > C_A` despite `R_A / C_A > R_B / C_B`.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 5,
`\label{se:global-optimization}`):
* Social planner objective and threshold pair `(K_A, K_B)`: `globalOptWelfare`,
  `globalOptWelfare_eq_naor_add`, `globalOptWelfare_maximized_right`,
  `globalOptWelfare_maximized_left_of_lamB_zero`, `globalOptWelfare_maximized_joint`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 3. Two-Class Social Welfare, Exact Marginal Formulas, and Joint Optimality -/

section GlobalOptWelfare

/-- Steady-state two-class net social welfare per unit time under the threshold policy
`(K_A, K_B)` with stationary law `globalOptStationaryPMF lamA lamB mu K_A K_B`:
`R_A * T_A - C_A * E[n_A] + R_B * T_B - C_B * E[n_B]`. -/
noncomputable def globalOptWelfare (R_A C_A R_B C_B lamA lamB mu : ℝ) (K_A K_B : ℕ) : ℝ :=
  let π := globalOptStationaryPMF lamA lamB mu K_A K_B
  R_A * (lamA * ∑ q ∈ Finset.univ.filter
      (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 < K_A), (π q).toReal) -
    C_A * (∑ q : GlobalOptState K_A K_B, (q.1.1.1 : ℝ) * (π q).toReal) +
    R_B * (mu * ∑ q ∈ Finset.univ.filter
      (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1), (π q).toReal) -
    C_B * (∑ q : GlobalOptState K_A K_B, (q.1.2.1 : ℝ) * (π q).toReal)

/-- Definitional expansion of `globalOptWelfare`. -/
theorem globalOptWelfare_def (R_A C_A R_B C_B lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B =
      let π := globalOptStationaryPMF lamA lamB mu K_A K_B
      R_A * (lamA * ∑ q ∈ Finset.univ.filter
          (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 < K_A), (π q).toReal) -
        C_A * (∑ q : GlobalOptState K_A K_B, (q.1.1.1 : ℝ) * (π q).toReal) +
        R_B * (mu * ∑ q ∈ Finset.univ.filter
          (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1), (π q).toReal) -
        C_B * (∑ q : GlobalOptState K_A K_B, (q.1.2.1 : ℝ) * (π q).toReal) :=
  (rfl)

/-- Class-`B` residual welfare factor `W_B^{(0)}(K_B)` such that
`W(K_A, K_B) = W_A(K_A) + W_B^{(0)}(K_B) / Z_A(K_A)` for every `K_B ≤ K_A`. -/
noncomputable def globalOptClassBResidualWelfare
    (R_B C_B lamA lamB mu : ℝ) (K_B : ℕ) : ℝ :=
  let ρ_A : ℝ := lamA / mu
  let ρ : ℝ := (lamA + lamB) / mu
  let Z_A : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ_A ^ r
  let Z : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ ^ r
  let N_A : ℝ := ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ_A ^ r
  let N : ℝ := ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ ^ r
  R_B * mu * (1 - Z_A / Z) - C_B * (Z_A * N / Z - N_A)

/-- Definitional expansion of `globalOptClassBResidualWelfare`. -/
theorem globalOptClassBResidualWelfare_def (R_B C_B lamA lamB mu : ℝ) (K_B : ℕ) :
    globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B =
      let ρ_A : ℝ := lamA / mu
      let ρ : ℝ := (lamA + lamB) / mu
      let Z_A : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ_A ^ r
      let Z : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ ^ r
      let N_A : ℝ := ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ_A ^ r
      let N : ℝ := ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ ^ r
      R_B * mu * (1 - Z_A / Z) - C_B * (Z_A * N / Z - N_A) :=
  (rfl)

/-- At `K_B = 0`, no class-`B` customers are admitted so `W_B^{(0)}(0) = 0`. -/
@[simp]
theorem globalOptClassBResidualWelfare_zero (R_B C_B lamA lamB mu : ℝ) :
    globalOptClassBResidualWelfare R_B C_B lamA lamB mu 0 = 0 := by
  simp [globalOptClassBResidualWelfare_def]

/-- When `λ_B = 0` (`0 < λ_A`, `0 < μ`), `W_B^{(0)}(K_B) = 0` for all `K_B`. -/
@[simp]
theorem globalOptClassBResidualWelfare_lamB_zero (R_B C_B : ℝ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (K_B : ℕ) :
    globalOptClassBResidualWelfare R_B C_B lamA 0 mu K_B = 0 := by
  have hZ : ∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r ≠ 0 := by
    have h1 : (1 : ℝ) ≤ ∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r := by
      simpa only [pow_zero] using Finset.single_le_sum (f := fun r ↦ (lamA / mu) ^ r)
        (fun r _ ↦ pow_nonneg (div_pos hlamA hmu).le r)
        (Finset.mem_range.mpr (Nat.zero_lt_succ K_B))
    linarith
  simp only [globalOptClassBResidualWelfare_def, add_zero]
  field_simp [hZ]
  ring

/-- Repaired class-`A` admission threshold `K_A^*(K_B)` accounting for the negative externality
`W_B^{(0)}(K_B)` imposed on future class-`B` surplus. -/
noncomputable def globalOptAThresholdAdj
    (R_A C_A R_B C_B lamA lamB mu : ℝ) (K_B : ℕ) : ℕ :=
  max K_B (Nat.floor (gammaThreshold (lamA / mu)
    ((R_A * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B) / C_A)))

/-- Definitional expansion of `globalOptAThresholdAdj`. -/
theorem globalOptAThresholdAdj_def (R_A C_A R_B C_B lamA lamB mu : ℝ) (K_B : ℕ) :
    globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu K_B =
      max K_B (Nat.floor (gammaThreshold (lamA / mu)
        ((R_A * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B) / C_A))) :=
  (rfl)

/-- `K_B ≤ globalOptAThresholdAdj ... K_B` holds unconditionally. -/
theorem le_globalOptAThresholdAdj (R_A C_A R_B C_B lamA lamB mu : ℝ) (K_B : ℕ) :
    K_B ≤ globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu K_B :=
  le_max_left _ _

private lemma range_geomSum_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    0 < ∑ r ∈ Finset.range (K + 1), ρ ^ r := by
  have h1 : (1 : ℝ) ≤ ∑ r ∈ Finset.range (K + 1), ρ ^ r := by
    simpa only [pow_zero] using Finset.single_le_sum (f := fun r ↦ ρ ^ r)
      (fun r _ ↦ pow_nonneg hρ r) (Finset.mem_range.mpr (Nat.zero_lt_succ K))
  linarith

private lemma gammaThreshold_eq_zero_of_nonpos (ρ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    gammaThreshold ρ y = 0 := by
  rcases eq_or_lt_of_le hy with rfl | hy_lt
  · exact gammaThreshold_zero ρ
  · have h : ¬ (0 < ρ ∧ 0 ≤ y) := fun h' ↦ absurd h'.2 (not_le.mpr hy_lt)
    rw [gammaThreshold_def, dite_eq_right h]

private lemma gamma_natCast_succ_eq_sum (ρ : ℝ) (k : ℕ) :
    gamma ρ (k + 1) =
      ((k + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (k + 1), ρ ^ r -
        ∑ r ∈ Finset.range (k + 1), (r : ℝ) * ρ ^ r := by
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, gamma_natCast_eq_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← sub_mul, ← Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj))]

private lemma globalOpt_pmf_toReal_sum_one {K_A K_B : ℕ} (π : PMF (GlobalOptState K_A K_B)) :
    ∑ q : GlobalOptState K_A K_B, (π q).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun q _ ↦ π.apply_ne_top q)]
  have hts : ∑ q : GlobalOptState K_A K_B, π q = 1 := by
    simpa only [tsum_fintype] using π.tsum_coe
  rw [hts, ENNReal.toReal_one]

private lemma globalOpt_arrivalsA_eq_naorThroughput {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    lamA * ∑ q ∈ Finset.univ.filter
        (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 < K_A),
        (globalOptStationaryPMF lamA lamB mu K_A K_B q).toReal =
      naorThroughput lamA mu K_A := by
  classical
  set π := globalOptStationaryPMF lamA lamB mu K_A K_B
  have hinv := globalOptStationaryPMF_invariant hlamA hlamB hmu hKB
  have hpart :
      (Finset.univ : Finset (GlobalOptState K_A K_B)) =
        Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 < K_A) ∪
        Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = K_A) := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 < K_A))
        (Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = K_A)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  have hsum1 := globalOpt_pmf_toReal_sum_one π
  rw [hpart, Finset.sum_union hdisj,
    globalOpt_marginalA_nat hlamA hlamB hmu hKB hinv le_rfl] at hsum1
  have hlt :
      ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 < K_A), (π q).toReal =
        1 - (lamA / mu) ^ K_A / ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r := by
    linarith
  rw [hlt, naorThroughput_def, Fin.sum_univ_eq_sum_range]

private lemma globalOpt_meanA_eq_naorMeanQueueLength {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    ∑ q : GlobalOptState K_A K_B, (q.1.1.1 : ℝ) *
        (globalOptStationaryPMF lamA lamB mu K_A K_B q).toReal =
      naorMeanQueueLength lamA mu K_A := by
  classical
  set π := globalOptStationaryPMF lamA lamB mu K_A K_B
  have hinv := globalOptStationaryPMF_invariant hlamA hlamB hmu hKB
  have hfib :
      ∑ q : GlobalOptState K_A K_B, (q.1.1.1 : ℝ) * (π q).toReal =
        ∑ i ∈ Finset.range (K_A + 1), (i : ℝ) *
          ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = i),
            (π q).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (GlobalOptState K_A K_B)))
      (t := Finset.range (K_A + 1)) (g := fun q : GlobalOptState K_A K_B ↦ q.1.1.1)
      (fun q _ ↦ Finset.mem_range.mpr q.1.1.isLt) (fun q ↦ (q.1.1.1 : ℝ) * (π q).toReal)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2]
  rw [hfib]
  have hsum :
      ∑ i ∈ Finset.range (K_A + 1), (i : ℝ) *
          ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = i),
            (π q).toReal =
        ∑ i ∈ Finset.range (K_A + 1),
          ((i : ℝ) * (lamA / mu) ^ i / ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [globalOpt_marginalA_nat hlamA hlamB hmu hKB hinv
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_div_assoc']
  rw [hsum, ← Finset.sum_div, naorMeanQueueLength_def,
    Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * (lamA / mu) ^ j) (K_A + 1),
    Fin.sum_univ_eq_sum_range (fun r ↦ (lamA / mu) ^ r) (K_A + 1)]

private lemma globalOpt_meanB_eq {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    ∑ q : GlobalOptState K_A K_B, (q.1.2.1 : ℝ) *
        (globalOptStationaryPMF lamA lamB mu K_A K_B q).toReal =
      ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) *
        (∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ((lamA + lamB) / mu) ^ r) /
          (∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r) -
        ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * (lamA / mu) ^ r) /
        (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := by
  classical
  set π := globalOptStationaryPMF lamA lamB mu K_A K_B
  have hinv := globalOptStationaryPMF_invariant hlamA hlamB hmu hKB
  set ρ_A : ℝ := lamA / mu
  set ρ : ℝ := (lamA + lamB) / mu
  set Z_AK : ℝ := ∑ r ∈ Finset.range (K_A + 1), ρ_A ^ r
  set Z_AB : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ_A ^ r
  set Z_B : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ ^ r
  have hZAK_pos : 0 < Z_AK := range_geomSum_pos (div_pos hlamA hmu).le K_A
  have hZB_pos : 0 < Z_B :=
    range_geomSum_pos (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu).le K_B
  have hsplit :
      ∑ q : GlobalOptState K_A K_B, (q.1.2.1 : ℝ) * (π q).toReal =
        ∑ q : GlobalOptState K_A K_B, ((q.1.1.1 + q.1.2.1 : ℕ) : ℝ) * (π q).toReal -
          ∑ q : GlobalOptState K_A K_B, (q.1.1.1 : ℝ) * (π q).toReal := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    push_cast
    ring
  have htot_fib :
      ∑ q : GlobalOptState K_A K_B, ((q.1.1.1 + q.1.2.1 : ℕ) : ℝ) * (π q).toReal =
        ∑ k ∈ Finset.range (K_A + 1), (k : ℝ) *
          ∑ q ∈ Finset.univ.filter
            (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k), (π q).toReal := by
    have hmap : ∀ q ∈ (Finset.univ : Finset (GlobalOptState K_A K_B)),
        q.1.1.1 + q.1.2.1 ∈ Finset.range (K_A + 1) := fun q _ ↦ by
      rw [Finset.mem_range]
      rcases q.2 with h0 | hle
      · have hqA := q.1.1.isLt; omega
      · omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun q ↦ ((q.1.1.1 + q.1.2.1 : ℕ) : ℝ) * (π q).toReal)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2]
  have htot_eq :
      ∑ q : GlobalOptState K_A K_B, ((q.1.1.1 + q.1.2.1 : ℕ) : ℝ) * (π q).toReal =
        (Z_AB * (∑ k ∈ Finset.range (K_B + 1), (k : ℝ) * ρ ^ k) / Z_B +
          ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) * ρ_A ^ k) / Z_AK := by
    rw [htot_fib, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hKB)]
    have h1 :
        ∑ k ∈ Finset.range (K_B + 1), (k : ℝ) *
            ∑ q ∈ Finset.univ.filter
              (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k), (π q).toReal =
          (Z_AB * (∑ k ∈ Finset.range (K_B + 1), (k : ℝ) * ρ ^ k) / Z_B) / Z_AK := by
      have hcongr :
          ∑ k ∈ Finset.range (K_B + 1), (k : ℝ) *
              ∑ q ∈ Finset.univ.filter
                (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k), (π q).toReal =
            ∑ k ∈ Finset.range (K_B + 1),
              ((Z_AB / Z_AK) * ((k : ℝ) * ρ ^ k / Z_B)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [globalOpt_marginalTot_le hlamA hlamB hmu hKB hinv
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
        change (k : ℝ) * ((Z_AB / Z_AK) * (ρ ^ k / Z_B)) =
          (Z_AB / Z_AK) * ((k : ℝ) * ρ ^ k / Z_B)
        ring
      rw [hcongr, ← Finset.mul_sum, ← Finset.sum_div]
      field_simp [hZAK_pos.ne', hZB_pos.ne']
    have h2 :
        ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) *
            ∑ q ∈ Finset.univ.filter
              (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k), (π q).toReal =
          (∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) * ρ_A ^ k) / Z_AK := by
      have hcongr :
          ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) *
              ∑ q ∈ Finset.univ.filter
                (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k), (π q).toReal =
            ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), ((k : ℝ) * ρ_A ^ k / Z_AK) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmem := Finset.mem_Ico.mp hk
        rw [globalOpt_marginalTot_gt hlamA hlamB hmu hKB hinv
          (Nat.lt_of_succ_le hmem.1) (Nat.le_of_lt_succ hmem.2)]
        change (k : ℝ) * (ρ_A ^ k / Z_AK) = (k : ℝ) * ρ_A ^ k / Z_AK
        ring
      rw [hcongr, ← Finset.sum_div]
    rw [h1, h2, ← add_div]
  have hmeanA_eq :
      ∑ q : GlobalOptState K_A K_B, (q.1.1.1 : ℝ) * (π q).toReal =
        (∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ_A ^ r +
          ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) * ρ_A ^ k) / Z_AK := by
    rw [globalOpt_meanA_eq_naorMeanQueueLength hlamA hlamB hmu hKB, naorMeanQueueLength_def,
      Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * ρ_A ^ j) (K_A + 1),
      Fin.sum_univ_eq_sum_range (fun r ↦ ρ_A ^ r) (K_A + 1),
      ← Finset.sum_range_add_sum_Ico (fun j ↦ (j : ℝ) * ρ_A ^ j) (Nat.succ_le_succ hKB)]
  rw [hsplit, htot_eq, hmeanA_eq]
  change (Z_AB * (∑ k ∈ Finset.range (K_B + 1), (k : ℝ) * ρ ^ k) / Z_B +
        ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) * ρ_A ^ k) / Z_AK -
      (∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ_A ^ r +
        ∑ k ∈ Finset.Ico (K_B + 1) (K_A + 1), (k : ℝ) * ρ_A ^ k) / Z_AK =
    (Z_AB * (∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ ^ r) / Z_B -
      ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ_A ^ r) / Z_AK
  field_simp [hZAK_pos.ne', hZB_pos.ne']
  ring

/-- **Exact Welfare Decomposition**: for `0 < λ_A`, `0 ≤ λ_B`, `0 < μ`, and `K_B ≤ K_A`,
`W(K_A, K_B) = W_A(K_A) + W_B^{(0)}(K_B) / Z_A(K_A)`. -/
theorem globalOptWelfare_eq_naor_add {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu)
    {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B =
      naorSocialWelfare R_A C_A lamA mu K_A +
        globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B /
          ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r := by
  have hinv := globalOptStationaryPMF_invariant hlamA hlamB hmu hKB
  rw [globalOptWelfare_def]
  dsimp only
  rw [globalOpt_arrivalsA_eq_naorThroughput hlamA hlamB hmu hKB,
    globalOpt_meanA_eq_naorMeanQueueLength hlamA hlamB hmu hKB,
    globalOpt_throughputB hlamA hlamB hmu hKB hinv,
    globalOpt_meanB_eq hlamA hlamB hmu hKB,
    naorSocialWelfare_def, globalOptClassBResidualWelfare_def]
  have hZAK_pos : 0 < ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r :=
    range_geomSum_pos (div_pos hlamA hmu).le K_A
  field_simp [hZAK_pos.ne']
  ring

private lemma globalOptClassB_diff_factor_nonneg {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (K_B : ℕ) :
    0 ≤ (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) *
        ((lamA + lamB) / mu) ^ (K_B + 1) /
        ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r -
      (lamA / mu) ^ (K_B + 1) := by
  set ρ_A : ℝ := lamA / mu
  set ρ : ℝ := (lamA + lamB) / mu
  have hρA_nn : 0 ≤ ρ_A := (div_pos hlamA hmu).le
  have hρ_le : ρ_A ≤ ρ := div_le_div_of_nonneg_right (by linarith) hmu.le
  have hZB_pos : 0 < ∑ r ∈ Finset.range (K_B + 1), ρ ^ r :=
    range_geomSum_pos (hρA_nn.trans hρ_le) K_B
  rw [sub_nonneg, le_div_iff₀ hZB_pos, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr_le : r ≤ K_B := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have h1 : ρ_A ^ (K_B + 1) * ρ ^ r =
      (ρ_A ^ r * ρ ^ r) * ρ_A ^ (K_B + 1 - r) := by
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
  have h2 : ρ_A ^ r * ρ ^ (K_B + 1) =
      (ρ_A ^ r * ρ ^ r) * ρ ^ (K_B + 1 - r) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρA_nn hρ_le (K_B + 1 - r))
    (mul_nonneg (pow_nonneg hρA_nn r) (pow_nonneg (hρA_nn.trans hρ_le) r))

private lemma globalOptClassB_diff_factor_pos {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 < lamB) (hmu : 0 < mu) (K_B : ℕ) :
    0 < (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) *
        ((lamA + lamB) / mu) ^ (K_B + 1) /
        ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r -
      (lamA / mu) ^ (K_B + 1) := by
  set ρ_A : ℝ := lamA / mu
  set ρ : ℝ := (lamA + lamB) / mu
  have hρA_nn : 0 ≤ ρ_A := (div_pos hlamA hmu).le
  have hρ_lt : ρ_A < ρ := div_lt_div_of_pos_right (by linarith) hmu
  have hZB_pos : 0 < ∑ r ∈ Finset.range (K_B + 1), ρ ^ r :=
    range_geomSum_pos (hρA_nn.trans hρ_lt.le) K_B
  rw [sub_pos, lt_div_iff₀ hZB_pos, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K_B), ?_⟩
  · have hr_le : r ≤ K_B := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have h1 : ρ_A ^ (K_B + 1) * ρ ^ r = (ρ_A ^ r * ρ ^ r) * ρ_A ^ (K_B + 1 - r) := by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : ρ_A ^ r * ρ ^ (K_B + 1) = (ρ_A ^ r * ρ ^ r) * ρ ^ (K_B + 1 - r) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρA_nn hρ_lt.le (K_B + 1 - r))
      (mul_nonneg (pow_nonneg hρA_nn r) (pow_nonneg (hρA_nn.trans hρ_lt.le) r))
  · simp only [pow_zero, mul_one, one_mul]
    exact pow_lt_pow_left₀ hρ_lt hρA_nn (Nat.succ_ne_zero K_B)

/-- Exact finite difference `W_B^{(0)}(K_B + 1) - W_B^{(0)}(K_B)` in terms of `gamma`. -/
theorem globalOptClassBResidualWelfare_succ_sub {R_B C_B lamA lamB mu : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (hCB : C_B ≠ 0) (K_B : ℕ) :
    globalOptClassBResidualWelfare R_B C_B lamA lamB mu (K_B + 1) -
        globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B =
      (C_B / ∑ r ∈ Finset.range (K_B + 2), ((lamA + lamB) / mu) ^ r) *
        ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) *
          ((lamA + lamB) / mu) ^ (K_B + 1) /
          ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r -
          (lamA / mu) ^ (K_B + 1)) *
        (R_B * mu / C_B - gamma ((lamA + lamB) / mu) (K_B + 1)) := by
  set ρ_A : ℝ := lamA / mu
  set ρ : ℝ := (lamA + lamB) / mu
  set Z_A0 : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ_A ^ r
  set Z_A1 : ℝ := ∑ r ∈ Finset.range (K_B + 2), ρ_A ^ r
  set Z0 : ℝ := ∑ r ∈ Finset.range (K_B + 1), ρ ^ r
  set Z1 : ℝ := ∑ r ∈ Finset.range (K_B + 2), ρ ^ r
  set N_A0 : ℝ := ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ_A ^ r
  set N_A1 : ℝ := ∑ r ∈ Finset.range (K_B + 2), (r : ℝ) * ρ_A ^ r
  set N0 : ℝ := ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ρ ^ r
  set N1 : ℝ := ∑ r ∈ Finset.range (K_B + 2), (r : ℝ) * ρ ^ r
  have hZ0_pos : 0 < Z0 :=
    range_geomSum_pos (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu).le K_B
  have hZ1_pos : 0 < Z1 :=
    range_geomSum_pos (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu).le (K_B + 1)
  have hZA1 : Z_A1 = Z_A0 + ρ_A ^ (K_B + 1) := Finset.sum_range_succ (fun r ↦ ρ_A ^ r) (K_B + 1)
  have hZ1 : Z1 = Z0 + ρ ^ (K_B + 1) := Finset.sum_range_succ (fun r ↦ ρ ^ r) (K_B + 1)
  have hNA1 : N_A1 = N_A0 + ((K_B + 1 : ℕ) : ℝ) * ρ_A ^ (K_B + 1) :=
    Finset.sum_range_succ (fun r ↦ (r : ℝ) * ρ_A ^ r) (K_B + 1)
  have hN1 : N1 = N0 + ((K_B + 1 : ℕ) : ℝ) * ρ ^ (K_B + 1) :=
    Finset.sum_range_succ (fun r ↦ (r : ℝ) * ρ ^ r) (K_B + 1)
  have hgam : gamma ρ (K_B + 1) = ((K_B + 1 : ℕ) : ℝ) * Z0 - N0 :=
    gamma_natCast_succ_eq_sum ρ K_B
  rw [globalOptClassBResidualWelfare_def, globalOptClassBResidualWelfare_def]
  change (R_B * mu * (1 - Z_A1 / Z1) - C_B * (Z_A1 * N1 / Z1 - N_A1)) -
      (R_B * mu * (1 - Z_A0 / Z0) - C_B * (Z_A0 * N0 / Z0 - N_A0)) =
    (C_B / Z1) * (Z_A0 * ρ ^ (K_B + 1) / Z0 - ρ_A ^ (K_B + 1)) *
      (R_B * mu / C_B - gamma ρ (K_B + 1))
  rw [hZA1, hZ1, hNA1, hN1, hgam]
  have hZ0p : Z0 + ρ ^ (K_B + 1) ≠ 0 := hZ1 ▸ hZ1_pos.ne'
  field_simp [hCB, hZ0_pos.ne', hZ0p]
  ring

/-- `0 ≤ W_B^{(0)}(K_B)` whenever `0 ≤ R_B`, `0 < C_B`, and `K_B ≤ B^*`. -/
theorem globalOptClassBResidualWelfare_nonneg_of_le {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_B : ℕ}
    (hKB : K_B ≤ globalOptBThreshold R_B C_B lamA lamB mu) :
    0 ≤ globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B := by
  set ρ : ℝ := (lamA + lamB) / mu
  have hρ : 0 < ρ := div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu
  have hy : 0 ≤ R_B * mu / C_B := div_nonneg (mul_nonneg hRB hmu.le) hCB.le
  induction K_B with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ globalOptBThreshold R_B C_B lamA lamB mu := Nat.le_of_succ_le hKB
    have hih := ih hk_le
    have hns : ((k + 1 : ℕ) : ℝ) ≤ gammaThreshold ρ (R_B * mu / C_B) := by
      have hfloor := Nat.floor_le (gammaThreshold_nonneg ρ (R_B * mu / C_B))
      rw [globalOptBThreshold_def, naorSocialOptThreshold_def] at hKB
      exact (Nat.cast_le.mpr hKB).trans hfloor
    have hgam : gamma ρ (k + 1) ≤ R_B * mu / C_B := calc
      gamma ρ (k + 1) = gamma ρ ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ gamma ρ (gammaThreshold ρ (R_B * mu / C_B)) :=
        (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg _)
          (gammaThreshold_nonneg ρ (R_B * mu / C_B)) hns
      _ = R_B * mu / C_B := gamma_gammaThreshold hρ hy
    have hdiff := globalOptClassBResidualWelfare_succ_sub (R_B := R_B) hlamA hlamB hmu hCB.ne' k
    have hZ1_pos : 0 < ∑ r ∈ Finset.range (k + 2), ρ ^ r := range_geomSum_pos hρ.le (k + 1)
    have hfac := globalOptClassB_diff_factor_nonneg hlamA hlamB hmu k
    have hnonneg : 0 ≤ globalOptClassBResidualWelfare R_B C_B lamA lamB mu (k + 1) -
        globalOptClassBResidualWelfare R_B C_B lamA lamB mu k := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg (div_nonneg hCB.le hZ1_pos.le) hfac) (sub_nonneg.mpr hgam)
    linarith

/-- Exact right-hand marginal welfare increment `W(K_A, K_B + 1) - W(K_A, K_B)` for
`K_B + 1 ≤ K_A`. -/
theorem globalOptWelfare_succ_right_sub {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (hCB : C_B ≠ 0)
    {K_A K_B : ℕ} (hKB : K_B + 1 ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (K_B + 1) -
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B =
      (C_B / ((∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) *
          ∑ r ∈ Finset.range (K_B + 2), ((lamA + lamB) / mu) ^ r)) *
        ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) *
          ((lamA + lamB) / mu) ^ (K_B + 1) /
          ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r -
          (lamA / mu) ^ (K_B + 1)) *
        (R_B * mu / C_B - gamma ((lamA + lamB) / mu) (K_B + 1)) := by
  rw [globalOptWelfare_eq_naor_add hlamA hlamB hmu hKB,
    globalOptWelfare_eq_naor_add hlamA hlamB hmu (Nat.le_of_succ_le hKB)]
  have h1 :
      (naorSocialWelfare R_A C_A lamA mu K_A +
          globalOptClassBResidualWelfare R_B C_B lamA lamB mu (K_B + 1) /
            ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) -
        (naorSocialWelfare R_A C_A lamA mu K_A +
          globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B /
            ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) =
        (globalOptClassBResidualWelfare R_B C_B lamA lamB mu (K_B + 1) -
          globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B) /
          ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r := by ring
  rw [h1, globalOptClassBResidualWelfare_succ_sub hlamA hlamB hmu hCB K_B]
  ring

private lemma globalOpt_B_gamma_le {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B) (hCB : 0 < C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {n : ℕ}
    (hn : n < globalOptBThreshold R_B C_B lamA lamB mu) :
    gamma ((lamA + lamB) / mu) (n + 1) ≤ R_B * mu / C_B := by
  set ρ : ℝ := (lamA + lamB) / mu
  have hρ : 0 < ρ := div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu
  have hy : 0 ≤ R_B * mu / C_B := div_nonneg (mul_nonneg hRB hmu.le) hCB.le
  have hfloor := Nat.floor_le (gammaThreshold_nonneg ρ (R_B * mu / C_B))
  rw [globalOptBThreshold_def, naorSocialOptThreshold_def] at hn
  have hns : ((n + 1 : ℕ) : ℝ) ≤ gammaThreshold ρ (R_B * mu / C_B) :=
    (Nat.cast_le.mpr hn).trans hfloor
  calc
    gamma ρ (n + 1) = gamma ρ ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ gamma ρ (gammaThreshold ρ (R_B * mu / C_B)) :=
      (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg _)
        (gammaThreshold_nonneg ρ (R_B * mu / C_B)) hns
    _ = R_B * mu / C_B := gamma_gammaThreshold hρ hy

private lemma globalOpt_B_gamma_gt {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B) (hCB : 0 < C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {n : ℕ}
    (hn : globalOptBThreshold R_B C_B lamA lamB mu ≤ n) :
    R_B * mu / C_B < gamma ((lamA + lamB) / mu) (n + 1) := by
  set ρ : ℝ := (lamA + lamB) / mu
  have hρ : 0 < ρ := div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu
  have hy : 0 ≤ R_B * mu / C_B := div_nonneg (mul_nonneg hRB hmu.le) hCB.le
  have hlt := Nat.lt_floor_add_one (gammaThreshold ρ (R_B * mu / C_B))
  rw [← naorSocialOptThreshold_def, ← globalOptBThreshold_def] at hlt
  have hns : gammaThreshold ρ (R_B * mu / C_B) < ((n + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlt (by exact_mod_cast Nat.succ_le_succ hn)
  calc
    R_B * mu / C_B = gamma ρ (gammaThreshold ρ (R_B * mu / C_B)) :=
      (gamma_gammaThreshold hρ hy).symm
    _ < gamma ρ ((n + 1 : ℕ) : ℝ) :=
      strictMonoOn_gamma hρ (gammaThreshold_nonneg ρ (R_B * mu / C_B)) (Nat.cast_nonneg _) hns
    _ = gamma ρ (n + 1) := by push_cast; rfl

/-- Right-hand monotonicity: for `K_B < B^*` and `K_B + 1 ≤ K_A`,
`W(K_A, K_B) ≤ W(K_A, K_B + 1)`. -/
theorem globalOptWelfare_mono_right {R_A C_A R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    (hKB : K_B < globalOptBThreshold R_B C_B lamA lamB mu) (hKA : K_B + 1 ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (K_B + 1) := by
  have hdiff := globalOptWelfare_succ_right_sub (R_A := R_A) (C_A := C_A) (R_B := R_B)
    hlamA hlamB hmu hCB.ne' hKA
  have hZA_pos : 0 < ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r :=
    range_geomSum_pos (div_pos hlamA hmu).le K_A
  have hZB1_pos : 0 < ∑ r ∈ Finset.range (K_B + 2), ((lamA + lamB) / mu) ^ r :=
    range_geomSum_pos (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu).le (K_B + 1)
  have hgam := globalOpt_B_gamma_le hRB hCB hlamA hlamB hmu hKB
  have hfac := globalOptClassB_diff_factor_nonneg hlamA hlamB hmu K_B
  have hnonneg :
      0 ≤ globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (K_B + 1) -
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (div_nonneg hCB.le (mul_pos hZA_pos hZB1_pos).le) hfac)
      (sub_nonneg.mpr hgam)
  linarith

/-- Strict right-hand antitonicity: when `0 < λ_B` and `B^* ≤ K_B < K_A`,
`W(K_A, K_B + 1) < W(K_A, K_B)`. -/
theorem globalOptWelfare_strictAnti_right {R_A C_A R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    (hKB : globalOptBThreshold R_B C_B lamA lamB mu ≤ K_B) (hKA : K_B + 1 ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (K_B + 1) <
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B := by
  have hdiff := globalOptWelfare_succ_right_sub (R_A := R_A) (C_A := C_A) (R_B := R_B)
    hlamA hlamB.le hmu hCB.ne' hKA
  have hZA_pos : 0 < ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r :=
    range_geomSum_pos (div_pos hlamA hmu).le K_A
  have hZB1_pos : 0 < ∑ r ∈ Finset.range (K_B + 2), ((lamA + lamB) / mu) ^ r :=
    range_geomSum_pos (div_pos (add_pos hlamA hlamB) hmu).le (K_B + 1)
  have hgam := globalOpt_B_gamma_gt hRB hCB hlamA hlamB.le hmu hKB
  have hfac := globalOptClassB_diff_factor_pos hlamA hlamB hmu K_B
  have hneg :
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (K_B + 1) -
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B < 0 := by
    rw [hdiff]
    exact mul_neg_of_pos_of_neg
      (mul_pos (div_pos hCB (mul_pos hZA_pos hZB1_pos)) hfac) (sub_neg.mpr hgam)
  linarith

/-- Right-hand antitonicity: for `B^* ≤ K_B` and `K_B + 1 ≤ K_A`,
`W(K_A, K_B + 1) ≤ W(K_A, K_B)`. -/
theorem globalOptWelfare_antitone_right {R_A C_A R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    (hKB : globalOptBThreshold R_B C_B lamA lamB mu ≤ K_B) (hKA : K_B + 1 ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (K_B + 1) ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B := by
  rcases eq_or_lt_of_le hlamB with rfl | hlamB_pos
  · rw [globalOptWelfare_eq_naor_add hlamA le_rfl hmu hKA,
      globalOptWelfare_eq_naor_add hlamA le_rfl hmu (Nat.le_of_succ_le hKA)]
    simp [globalOptClassBResidualWelfare_lamB_zero _ _ hlamA hmu]
  · exact (globalOptWelfare_strictAnti_right hRB hCB hlamA hlamB_pos hmu hKB hKA).le

private lemma globalOptWelfare_mono_right_range {R_A C_A R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A a b : ℕ}
    (hab : a ≤ b) (hbB : b ≤ globalOptBThreshold R_B C_B lamA lamB mu) (hbA : b ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A a ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  have hclimb : ∀ k : ℕ, a + k ≤ globalOptBThreshold R_B C_B lamA lamB mu → a + k ≤ K_A →
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A a ≤
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (a + k) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hkB hkA
      have h1 := ih (Nat.le_of_succ_le hkB) (Nat.le_of_succ_le hkA)
      have h2 := globalOptWelfare_mono_right (R_A := R_A) (C_A := C_A) hRB hCB hlamA hlamB hmu
        (by omega : a + k < globalOptBThreshold R_B C_B lamA lamB mu) (by omega : a + k + 1 ≤ K_A)
      simpa only [Nat.add_assoc] using h1.trans h2
  simpa only [← hd] using hclimb d (hd ▸ hbB) (hd ▸ hbA)

/-- **Global Right-Hand Optimality**: for every fixed `K_A ≥ B^*` and every `K_B ≤ K_A`,
`W(K_A, K_B) ≤ W(K_A, B^*)`. -/
theorem globalOptWelfare_maximized_right {R_A C_A R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    (hB_le : globalOptBThreshold R_B C_B lamA lamB mu ≤ K_A) (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A
        (globalOptBThreshold R_B C_B lamA lamB mu) := by
  set B := globalOptBThreshold R_B C_B lamA lamB mu
  rcases le_or_gt K_B B with hle | hgt
  · exact globalOptWelfare_mono_right_range hRB hCB hlamA hlamB hmu hle le_rfl hB_le
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hanti : ∀ k : ℕ, B + k ≤ K_A →
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A (B + k) ≤
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A B := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := globalOptWelfare_antitone_right (R_A := R_A) (C_A := C_A) hRB hCB hlamA hlamB
          hmu (Nat.le_add_right B k) hk
        simpa only [Nat.add_assoc] using h2.trans h1
    simpa only [← hd] using hanti d (hd ▸ hKB)

/-- When `K_B ≤ K_A ≤ B^*`, raising `K_B` to the diagonal `K_A` never lowers welfare:
`W(K_A, K_B) ≤ W(K_A, K_A)`. -/
theorem globalOptWelfare_le_diag_of_le_BThreshold {R_A C_A R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    (hKB : K_B ≤ K_A) (hKA : K_A ≤ globalOptBThreshold R_B C_B lamA lamB mu) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_A :=
  globalOptWelfare_mono_right_range hRB hCB hlamA hlamB hmu hKB hKA le_rfl

/-- Exact left-hand marginal welfare increment `W(K_A + 1, K_B) - W(K_A, K_B)` for `K_B ≤ K_A`,
showing the negative externality `W_B^{(0)}(K_B)` imposed on class-`B` surplus. -/
theorem globalOptWelfare_succ_left_sub {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (hCA : C_A ≠ 0)
    {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu (K_A + 1) K_B -
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B =
      (C_A * (lamA / mu) ^ (K_A + 1) /
        ((∑ r ∈ Finset.range (K_A + 2), (lamA / mu) ^ r) *
          ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r)) *
        ((R_A * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B) / C_A -
          gamma (lamA / mu) (K_A + 1)) := by
  set ρ_A : ℝ := lamA / mu
  set Z0 : ℝ := ∑ r ∈ Finset.range (K_A + 1), ρ_A ^ r
  set Z1 : ℝ := ∑ r ∈ Finset.range (K_A + 2), ρ_A ^ r
  have hZ0_pos : 0 < Z0 := range_geomSum_pos (div_pos hlamA hmu).le K_A
  have hZ1_pos : 0 < Z1 := range_geomSum_pos (div_pos hlamA hmu).le (K_A + 1)
  have hZ1 : Z1 = Z0 + ρ_A ^ (K_A + 1) := Finset.sum_range_succ (fun r ↦ ρ_A ^ r) (K_A + 1)
  rw [globalOptWelfare_eq_naor_add hlamA hlamB hmu (Nat.le_succ_of_le hKB),
    globalOptWelfare_eq_naor_add hlamA hlamB hmu hKB]
  set G : ℝ := globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B
  have hsplit :
      (naorSocialWelfare R_A C_A lamA mu (K_A + 1) + G / Z1) -
          (naorSocialWelfare R_A C_A lamA mu K_A + G / Z0) =
        (naorSocialWelfare R_A C_A lamA mu (K_A + 1) - naorSocialWelfare R_A C_A lamA mu K_A) +
          G * (1 / Z1 - 1 / Z0) := by ring
  have hinv_diff : 1 / Z1 - 1 / Z0 = -(ρ_A ^ (K_A + 1) / (Z1 * Z0)) := by
    rw [hZ1]
    have hZ0p : Z0 + ρ_A ^ (K_A + 1) ≠ 0 := hZ1 ▸ hZ1_pos.ne'
    field_simp [hZ0_pos.ne', hZ0p]
    ring
  rw [hsplit, naorSocialWelfare_succ_sub hlamA hmu hCA K_A, hinv_diff]
  change (C_A * ρ_A ^ (K_A + 1) / (Z1 * Z0)) * (R_A * mu / C_A - gamma ρ_A (K_A + 1)) +
      G * -(ρ_A ^ (K_A + 1) / (Z1 * Z0)) =
    (C_A * ρ_A ^ (K_A + 1) / (Z1 * Z0)) * ((R_A * mu - G) / C_A - gamma ρ_A (K_A + 1))
  field_simp [hCA, hZ1_pos.ne', hZ0_pos.ne']
  ring

/-- When `λ_B = 0`, two-class welfare reduces exactly to `naorSocialWelfare R_A C_A lamA mu K_A`. -/
theorem globalOptWelfare_eq_naor_of_lamB_zero {R_A C_A R_B C_B lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA 0 mu K_A K_B =
      naorSocialWelfare R_A C_A lamA mu K_A := by
  rw [globalOptWelfare_eq_naor_add hlamA le_rfl hmu hKB,
    globalOptClassBResidualWelfare_lamB_zero _ _ hlamA hmu, zero_div, add_zero]

/-- When `λ_B = 0`, `K_A = M_A^*` maximizes `W(K_A, K_B)` over all `K_B ≤ K_A`. -/
theorem globalOptWelfare_maximized_left_of_lamB_zero {R_A C_A R_B C_B lamA mu : ℝ}
    (hRA : 0 ≤ R_A) (hCA : 0 < C_A) (hlamA : 0 < lamA) (hmu : 0 < mu)
    {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA 0 mu K_A K_B ≤
      globalOptWelfare R_A C_A R_B C_B lamA 0 mu
        (globalOptAThreshold R_A C_A lamA mu)
        (min K_B (globalOptAThreshold R_A C_A lamA mu)) := by
  rw [globalOptWelfare_eq_naor_of_lamB_zero hlamA hmu hKB,
    globalOptWelfare_eq_naor_of_lamB_zero hlamA hmu (min_le_right _ _),
    globalOptAThreshold_def]
  exact naorSocialOptThreshold_maximizes hRA hCA hlamA hmu K_A

/-- Whenever `0 ≤ W_B^{(0)}(K_B)`, the adjusted threshold never exceeds `M_A^*`. -/
theorem globalOptAThresholdAdj_le_AThreshold {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hRA : 0 ≤ R_A) (hCA : 0 < C_A) (hlamA : 0 < lamA) (hmu : 0 < mu) {K_B : ℕ}
    (hKBM : K_B ≤ globalOptAThreshold R_A C_A lamA mu)
    (hG : 0 ≤ globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B) :
    globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu K_B ≤
      globalOptAThreshold R_A C_A lamA mu := by
  rw [globalOptAThresholdAdj_def, max_le_iff]
  refine ⟨hKBM, ?_⟩
  rw [globalOptAThreshold_def, naorSocialOptThreshold_def]
  refine Nat.floor_mono ?_
  set ρ_A : ℝ := lamA / mu
  have hρA : 0 < ρ_A := div_pos hlamA hmu
  set y : ℝ := R_A * mu / C_A
  set y' : ℝ := (R_A * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B) / C_A
  have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg hRA hmu.le) hCA.le
  have hy'_le : y' ≤ y := div_le_div_of_nonneg_right (sub_le_self _ hG) hCA.le
  rcases le_or_gt 0 y' with hy'_nn | hy'_neg
  · by_contra! hgt
    have h1 := strictMonoOn_gamma hρA (gammaThreshold_nonneg ρ_A y)
      (gammaThreshold_nonneg ρ_A y') hgt
    rw [gamma_gammaThreshold hρA hy_nn, gamma_gammaThreshold hρA hy'_nn] at h1
    linarith
  · rw [gammaThreshold_eq_zero_of_nonpos ρ_A hy'_neg.le]
    exact gammaThreshold_nonneg ρ_A y

/-- For fixed `K_B`, `globalOptAThresholdAdj ... K_B` maximizes `K_A ↦ W(K_A, K_B)` over all
`K_A ≥ K_B`. -/
theorem globalOptWelfare_maximized_left_adj {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hCA : 0 < C_A) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu)
    {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu
        (globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu K_B) K_B := by
  set ρ_A : ℝ := lamA / mu
  have hρA : 0 < ρ_A := div_pos hlamA hmu
  set G : ℝ := globalOptClassBResidualWelfare R_B C_B lamA lamB mu K_B
  set y' : ℝ := (R_A * mu - G) / C_A
  set xstar : ℝ := gammaThreshold ρ_A y'
  set Kstar : ℕ := globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu K_B
  have hpref : ∀ n : ℕ,
      0 < C_A * ρ_A ^ (n + 1) /
        ((∑ r ∈ Finset.range (n + 2), ρ_A ^ r) *
          ∑ r ∈ Finset.range (n + 1), ρ_A ^ r) := fun n ↦
    div_pos (mul_pos hCA (pow_pos hρA (n + 1)))
      (mul_pos (range_geomSum_pos hρA.le (n + 1)) (range_geomSum_pos hρA.le n))
  have hstep_le : ∀ n : ℕ, K_B ≤ n → n < Kstar →
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu n K_B ≤
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu (n + 1) K_B := by
    intro n hnKB hnlt
    have hKstar_eq : Kstar = max K_B (Nat.floor xstar) := rfl
    have hn_floor : n < Nat.floor xstar := by omega
    have hy'_nn : 0 ≤ y' := by
      by_contra! hy_neg
      have hx0 : xstar = 0 := gammaThreshold_eq_zero_of_nonpos ρ_A hy_neg.le
      rw [hx0, Nat.floor_zero] at hn_floor
      omega
    have hns : ((n + 1 : ℕ) : ℝ) ≤ xstar :=
      (Nat.cast_le.mpr hn_floor).trans (Nat.floor_le (gammaThreshold_nonneg ρ_A y'))
    have hgam : gamma ρ_A (n + 1) ≤ y' := calc
      gamma ρ_A (n + 1) = gamma ρ_A ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ gamma ρ_A xstar :=
        (strictMonoOn_gamma hρA).monotoneOn (Nat.cast_nonneg _)
          (gammaThreshold_nonneg ρ_A y') hns
      _ = y' := gamma_gammaThreshold hρA hy'_nn
    have hdiff := globalOptWelfare_succ_left_sub (R_A := R_A) (R_B := R_B) (C_B := C_B)
      hlamA hlamB hmu hCA.ne' hnKB
    have hpos :
        0 ≤ globalOptWelfare R_A C_A R_B C_B lamA lamB mu (n + 1) K_B -
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu n K_B := by
      rw [hdiff]
      exact mul_nonneg (hpref n).le (sub_nonneg.mpr hgam)
    linarith
  have hstep_ge : ∀ n : ℕ, Kstar ≤ n →
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu (n + 1) K_B ≤
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu n K_B := by
    intro n hnge
    have hKBn : K_B ≤ n := (le_globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu K_B).trans hnge
    have hfloor_le : Nat.floor xstar ≤ n := (le_max_right K_B _).trans hnge
    have hx_lt : xstar < ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one xstar) (by exact_mod_cast Nat.succ_le_succ hfloor_le)
    have hgam : y' < gamma ρ_A (n + 1) := by
      rcases le_or_gt 0 y' with hy'_nn | hy'_neg
      · calc
          y' = gamma ρ_A xstar := (gamma_gammaThreshold hρA hy'_nn).symm
          _ < gamma ρ_A ((n + 1 : ℕ) : ℝ) :=
            strictMonoOn_gamma hρA (gammaThreshold_nonneg ρ_A y') (Nat.cast_nonneg _) hx_lt
          _ = gamma ρ_A (n + 1) := by push_cast; rfl
      · have hgn : (0 : ℝ) ≤ gamma ρ_A (n + 1) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            le_trans (Nat.cast_nonneg (n + 1)) (natCast_le_gamma_of_nonneg hρA.le (n + 1))
        exact lt_of_lt_of_le hy'_neg hgn
    have hdiff := globalOptWelfare_succ_left_sub (R_A := R_A) (R_B := R_B) (C_B := C_B)
      hlamA hlamB hmu hCA.ne' hKBn
    have hneg :
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu (n + 1) K_B -
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu n K_B ≤ 0 := by
      rw [hdiff]
      exact mul_nonpos_of_nonneg_of_nonpos (hpref n).le (sub_nonpos.mpr hgam.le)
    linarith
  rcases le_or_gt K_A Kstar with hle | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hmono : ∀ d : ℕ, K_A + d ≤ Kstar →
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu (K_A + d) K_B := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hkd
        have h1 := ih (Nat.le_of_succ_le hkd)
        have h2 := hstep_le (K_A + d) (by omega) (by omega)
        simpa only [Nat.add_assoc] using h1.trans h2
    simpa only [← hd] using hmono d hd.symm.le
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hanti : ∀ d : ℕ,
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu (Kstar + d) K_B ≤
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu Kstar K_B := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hstep_ge (Kstar + d) (Nat.le_add_right Kstar d)
        simpa only [Nat.add_assoc] using h1.trans ih
    simpa only [← hd] using hanti d

private lemma globalOptClassBResidualWelfare_margin_ge {R_B C_B lamA lamB mu : ℝ}
    (hRB : 0 ≤ R_B) (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu)
    {k : ℕ} (hk : k < globalOptBThreshold R_B C_B lamA lamB mu) :
    C_B * gamma (lamA / mu) (k + 1) ≤
      R_B * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu k := by
  set ρ_A : ℝ := lamA / mu
  set ρ : ℝ := (lamA + lamB) / mu
  set Z_A : ℝ := ∑ r ∈ Finset.range (k + 1), ρ_A ^ r
  set Z : ℝ := ∑ r ∈ Finset.range (k + 1), ρ ^ r
  set N_A : ℝ := ∑ r ∈ Finset.range (k + 1), (r : ℝ) * ρ_A ^ r
  set N : ℝ := ∑ r ∈ Finset.range (k + 1), (r : ℝ) * ρ ^ r
  have hZA_nn : 0 ≤ Z_A := (range_geomSum_pos (div_pos hlamA hmu).le k).le
  have hZ_pos : 0 < Z :=
    range_geomSum_pos (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu).le k
  have hgam_B := globalOpt_B_gamma_le hRB hCB hlamA hlamB hmu hk
  have hRB_ge : C_B * (((k + 1 : ℕ) : ℝ) * Z - N) ≤ R_B * mu := by
    rw [← gamma_natCast_succ_eq_sum ρ k]
    linarith [(le_div_iff₀ hCB).mp hgam_B]
  have hmul : (Z_A / Z) * (C_B * (((k + 1 : ℕ) : ℝ) * Z - N)) ≤ (Z_A / Z) * (R_B * mu) :=
    mul_le_mul_of_nonneg_left hRB_ge (div_nonneg hZA_nn hZ_pos.le)
  rw [gamma_natCast_succ_eq_sum ρ_A k, globalOptClassBResidualWelfare_def]
  change C_B * (((k + 1 : ℕ) : ℝ) * Z_A - N_A) ≤
    R_B * mu - (R_B * mu * (1 - Z_A / Z) - C_B * (Z_A * N / Z - N_A))
  have hid :
      (Z_A / Z) * (C_B * (((k + 1 : ℕ) : ℝ) * Z - N)) + C_B * (Z_A * N / Z - N_A) =
        C_B * (((k + 1 : ℕ) : ℝ) * Z_A - N_A) := by
    field_simp [hZ_pos.ne']
    ring
  have hid2 :
      (Z_A / Z) * (R_B * mu) + C_B * (Z_A * N / Z - N_A) =
        R_B * mu - (R_B * mu * (1 - Z_A / Z) - C_B * (Z_A * N / Z - N_A)) := by
    ring
  linarith

private lemma globalOptWelfare_diag_step {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hRB : 0 ≤ R_B) (hRA : R_B ≤ R_A) (hCA : 0 < C_A) (hCAB : C_A ≤ C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {k : ℕ}
    (hk : k < globalOptBThreshold R_B C_B lamA lamB mu) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu k k ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu (k + 1) (k + 1) := by
  have h1 :
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu k k ≤
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu (k + 1) k := by
    have hdiff := globalOptWelfare_succ_left_sub (R_A := R_A) (R_B := R_B) (C_B := C_B)
      hlamA hlamB hmu hCA.ne' le_rfl (K_A := k)
    have hρA : 0 < lamA / mu := div_pos hlamA hmu
    have hpref :
        0 ≤ C_A * (lamA / mu) ^ (k + 1) /
          ((∑ r ∈ Finset.range (k + 2), (lamA / mu) ^ r) *
            ∑ r ∈ Finset.range (k + 1), (lamA / mu) ^ r) :=
      div_nonneg (mul_nonneg hCA.le (pow_nonneg hρA.le (k + 1)))
        (mul_pos (range_geomSum_pos hρA.le (k + 1)) (range_geomSum_pos hρA.le k)).le
    have hgam_nn : 0 ≤ gamma (lamA / mu) (k + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        le_trans (Nat.cast_nonneg (k + 1)) (natCast_le_gamma_of_nonneg hρA.le (k + 1))
    have hmarg := globalOptClassBResidualWelfare_margin_ge hRB (hCA.trans_le hCAB)
      hlamA hlamB hmu hk
    have hmarg' :
        C_A * gamma (lamA / mu) (k + 1) ≤
          R_A * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu k := by
      have hCA_CB := mul_le_mul_of_nonneg_right hCAB hgam_nn
      have hRA_RB := mul_le_mul_of_nonneg_right hRA hmu.le
      linarith
    have hsub :
        gamma (lamA / mu) (k + 1) ≤
          (R_A * mu - globalOptClassBResidualWelfare R_B C_B lamA lamB mu k) / C_A :=
      (le_div_iff₀ hCA).mpr (by simpa only [mul_comm] using hmarg')
    have hnonneg :
        0 ≤ globalOptWelfare R_A C_A R_B C_B lamA lamB mu (k + 1) k -
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu k k := by
      rw [hdiff]
      exact mul_nonneg hpref (sub_nonneg.mpr hsub)
    linarith
  have h2 := globalOptWelfare_mono_right (R_A := R_A) (C_A := C_A) hRB (hCA.trans_le hCAB)
    hlamA hlamB hmu hk (le_refl (k + 1))
  exact h1.trans h2

/-- **Sharp Joint Optimality**: when `0 < C_A ≤ C_B` and `0 ≤ R_B ≤ R_A`, the threshold pair
`(globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu B^*, B^*)` globally maximizes two-class
welfare `globalOptWelfare` over **all** `K_B ≤ K_A`. -/
theorem globalOptWelfare_maximized_joint {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hRB : 0 ≤ R_B) (hRA : R_B ≤ R_A) (hCA : 0 < C_A) (hCAB : C_A ≤ C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu
        (globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu
          (globalOptBThreshold R_B C_B lamA lamB mu))
        (globalOptBThreshold R_B C_B lamA lamB mu) := by
  set B := globalOptBThreshold R_B C_B lamA lamB mu
  have hCB : 0 < C_B := hCA.trans_le hCAB
  have hB_opt :
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu B B ≤
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu
          (globalOptAThresholdAdj R_A C_A R_B C_B lamA lamB mu B) B :=
    globalOptWelfare_maximized_left_adj hCA hlamA hlamB hmu (le_refl B)
  rcases le_or_gt B K_A with hB_le | hlt_B
  · exact (globalOptWelfare_maximized_right hRB hCB hlamA hlamB hmu hB_le hKB).trans
      (globalOptWelfare_maximized_left_adj hCA hlamA hlamB hmu hB_le)
  · have hdiag : globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B ≤
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_A :=
      globalOptWelfare_le_diag_of_le_BThreshold hRB hCB hlamA hlamB hmu hKB hlt_B.le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt_B.le
    have hclimb : ∀ d : ℕ, K_A + d ≤ B →
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_A ≤
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu (K_A + d) (K_A + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hkd
        have h1 := ih (Nat.le_of_succ_le hkd)
        have h2 := globalOptWelfare_diag_step hRB hRA hCA hCAB hlamA hlamB hmu
          (by omega : K_A + d < B)
        simpa only [Nat.add_assoc] using h1.trans h2
    have hKB_B := hclimb d hd.symm.le
    rw [← hd] at hKB_B
    exact (hdiag.trans hKB_B).trans hB_opt

private lemma floor_gammaThreshold_eq {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) (k : ℕ)
    (hle : gamma ρ k ≤ y) (hlt : y < gamma ρ (k + 1)) :
    Nat.floor (gammaThreshold ρ y) = k := by
  have hx_nn := gammaThreshold_nonneg ρ y
  have hgx : gamma ρ (gammaThreshold ρ y) = y := gamma_gammaThreshold hρ hy
  refine (Nat.floor_eq_iff hx_nn).mpr ⟨?_, ?_⟩
  · by_contra! h
    have := strictMonoOn_gamma hρ hx_nn (Nat.cast_nonneg k) h
    linarith
  · by_contra! h
    have h1 := (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg (k + 1)) hx_nn
      (by exact_mod_cast h)
    push_cast at h1
    linarith

private lemma globalOptWelfare_unfold_eval {R_A C_A R_B C_B lamA lamB mu : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B =
      (R_A * (lamA * (1 - (lamA / mu) ^ K_A /
          ∑ i ∈ Finset.range (K_A + 1), (lamA / mu) ^ i)) -
        C_A * ((∑ j ∈ Finset.range (K_A + 1), (j : ℝ) * (lamA / mu) ^ j) /
          ∑ i ∈ Finset.range (K_A + 1), (lamA / mu) ^ i)) +
      (R_B * mu * (1 - (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
          ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r) -
        C_B * ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) *
            (∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * ((lamA + lamB) / mu) ^ r) /
            (∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r) -
          ∑ r ∈ Finset.range (K_B + 1), (r : ℝ) * (lamA / mu) ^ r)) /
        ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r := by
  rw [globalOptWelfare_eq_naor_add hlamA hlamB hmu hKB, naorSocialWelfare_def,
    naorThroughput_def, naorMeanQueueLength_def, globalOptClassBResidualWelfare_def,
    Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * (lamA / mu) ^ j) (K_A + 1),
    Fin.sum_univ_eq_sum_range (fun i ↦ (lamA / mu) ^ i) (K_A + 1)]

/-- **Counterexample to Section 5 Joint-Threshold Optimality**: at `R_A = 11 / 5`, `C_A = 1`,
`R_B = 2`, `C_B = 1`, `λ_A = 1`, `λ_B = 1`, `μ = 2`, all standing and Section 5 hypotheses hold
(`0 < λ_A, λ_B, μ`, `C_A ≤ R_A μ`, `C_B ≤ R_B μ`, `R_B / C_B < R_A / C_A`, and `C_A = C_B`), the
thresholds are `M_A^* = 3` and `B^* = 2`, yet `W(3, 2) = 407 / 225 < 193 / 105 = W(2, 2)`. -/
theorem globalOpt_joint_threshold_counterexample :
    let R_A : ℝ := 11 / 5
    let C_A : ℝ := 1
    let R_B : ℝ := 2
    let C_B : ℝ := 1
    let lamA : ℝ := 1
    let lamB : ℝ := 1
    let mu : ℝ := 2
    0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ C_A ≤ R_A * mu ∧ C_B ≤ R_B * mu ∧
      R_B / C_B < R_A / C_A ∧
      globalOptAThreshold R_A C_A lamA mu = 3 ∧
      globalOptBThreshold R_B C_B lamA lamB mu = 2 ∧
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu 3 2 = 407 / 225 ∧
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu 2 2 = 193 / 105 ∧
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu 3 2 <
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu 2 2 := by
  dsimp only
  have hMA : globalOptAThreshold (11 / 5) 1 1 2 = 3 := by
    rw [globalOptAThreshold_def, naorSocialOptThreshold_def]
    exact floor_gammaThreshold_eq (by norm_num) (by norm_num) 3
      (by rw [gamma_eq_of_ne_one (by norm_num)]; norm_num)
      (by rw [gamma_eq_of_ne_one (by norm_num)]; norm_num)
  have hB : globalOptBThreshold 2 1 1 1 2 = 2 := by
    rw [globalOptBThreshold_def, naorSocialOptThreshold_def]
    exact floor_gammaThreshold_eq (by norm_num) (by norm_num) 2
      (by rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, gamma_one_eq]; norm_num)
      (by rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, gamma_one_eq]; norm_num)
  have hW32 : globalOptWelfare (11 / 5) 1 2 1 1 1 2 3 2 = 407 / 225 := by
    rw [globalOptWelfare_unfold_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hW22 : globalOptWelfare (11 / 5) 1 2 1 1 1 2 2 2 = 193 / 105 := by
    rw [globalOptWelfare_unfold_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hMA, hB, hW32, hW22, ?_⟩
  rw [hW32, hW22]
  norm_num

/-- **Counterexample with `C_B > C_A` and `K_A < B^*` dominating**: at `R_A = 2`, `C_A = 1`,
`R_B = 28`, `C_B = 16`, `λ_A = 1`, `λ_B = 1`, `μ = 2`, all standing and Section 5 hypotheses hold
(`R_B / C_B = 7 / 4 < 2 = R_A / C_A`), `B^* = 2`, `M_A^* = 2`, yet `W(1, 1) = 23 / 3` strictly
exceeds `W(K_A, K_B) ≤ 160 / 21` for every pair `(K_A, K_B)` with `2 ≤ K_A` and `K_B ≤ K_A`. -/
theorem globalOpt_below_BThreshold_counterexample :
    let R_A : ℝ := 2
    let C_A : ℝ := 1
    let R_B : ℝ := 28
    let C_B : ℝ := 16
    let lamA : ℝ := 1
    let lamB : ℝ := 1
    let mu : ℝ := 2
    0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ C_A ≤ R_A * mu ∧ C_B ≤ R_B * mu ∧
      R_B / C_B < R_A / C_A ∧
      globalOptBThreshold R_B C_B lamA lamB mu = 2 ∧
      globalOptAThreshold R_A C_A lamA mu = 2 ∧
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu 1 1 = 23 / 3 ∧
      globalOptWelfare R_A C_A R_B C_B lamA lamB mu 2 2 = 160 / 21 ∧
      ∀ K_A K_B : ℕ, 2 ≤ K_A → K_B ≤ K_A →
        globalOptWelfare R_A C_A R_B C_B lamA lamB mu K_A K_B <
          globalOptWelfare R_A C_A R_B C_B lamA lamB mu 1 1 := by
  dsimp only
  have hB : globalOptBThreshold 28 16 1 1 2 = 2 := by
    rw [globalOptBThreshold_def, naorSocialOptThreshold_def]
    exact floor_gammaThreshold_eq (by norm_num) (by norm_num) 2
      (by rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, gamma_one_eq]; norm_num)
      (by rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, gamma_one_eq]; norm_num)
  have hMA : globalOptAThreshold 2 1 1 2 = 2 := by
    rw [globalOptAThreshold_def, naorSocialOptThreshold_def]
    exact floor_gammaThreshold_eq (by norm_num) (by norm_num) 2
      (by rw [gamma_eq_of_ne_one (by norm_num)]; norm_num)
      (by rw [gamma_eq_of_ne_one (by norm_num)]; norm_num)
  have hW11 : globalOptWelfare 2 1 28 16 1 1 2 1 1 = 23 / 3 := by
    rw [globalOptWelfare_unfold_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hW22 : globalOptWelfare 2 1 28 16 1 1 2 2 2 = 160 / 21 := by
    rw [globalOptWelfare_unfold_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hG2 : globalOptClassBResidualWelfare 28 16 1 1 2 2 = 34 / 3 := by
    rw [globalOptClassBResidualWelfare_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hAdj2 : globalOptAThresholdAdj 2 1 28 16 1 1 2 2 = 2 := by
    rw [globalOptAThresholdAdj_def, hG2,
      gammaThreshold_eq_zero_of_nonpos _ (by norm_num), Nat.floor_zero]
    rfl
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hB, hMA, hW11, hW22, fun K_A K_B hKA hKB ↦ ?_⟩
  have h1 : globalOptWelfare 2 1 28 16 1 1 2 K_A K_B ≤
      globalOptWelfare 2 1 28 16 1 1 2 K_A 2 := by
    rw [← hB]
    exact globalOptWelfare_maximized_right (R_A := 2) (C_A := 1) (R_B := 28)
      (C_B := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hB.symm ▸ hKA) hKB
  have h2 : globalOptWelfare 2 1 28 16 1 1 2 K_A 2 ≤
      globalOptWelfare 2 1 28 16 1 1 2 2 2 := by
    have h2' := globalOptWelfare_maximized_left_adj (R_A := 2) (C_A := 1)
      (R_B := 28) (C_B := 16) (lamA := 1) (lamB := 1) (mu := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hKA
    rwa [hAdj2] at h2'
  have hlt : globalOptWelfare 2 1 28 16 1 1 2 2 2 <
      globalOptWelfare 2 1 28 16 1 1 2 1 1 := by
    rw [hW22, hW11]
    norm_num
  exact lt_of_le_of_lt (h1.trans h2) hlt

end GlobalOptWelfare

end Papers.arxiv_2502_05906
