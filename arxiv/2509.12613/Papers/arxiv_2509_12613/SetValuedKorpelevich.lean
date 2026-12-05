module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.SetValuedCore
public import Papers.arxiv_2509_12613.Korpelevich
public import Papers.arxiv_2509_12613.KorpelevichInvAvg

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Set-Valued Korpelevich Expected Infeasibility and Convergence Rates

Expected infeasibility bounds `B_mv * 𝔼[‖xHat - xTil‖]` and Section 7 set-valued convergence
rates for Algorithm 1 (Modified Stochastic Korpelevich Method) under step-size weighting
`γ_k = α_k` (diminishing and constant step sizes) and inverse step-size weighting `γ_k = α_k⁻¹`.

## Main results

- `integral_norm_weightedAvg_sub_projected_feasIter_le`: general expected norm infeasibility bound
  for weighted averages of `feasIter` iterates under an arbitrary sample schedule `Nseq`.
- `setValued_infeas_part1`, `setValued_infeas_part2`: set-valued infeasibility bounds
  `B * 𝔼[‖xHat - xTil‖]` for arbitrary schedules and polynomial root schedules
  `N_t = ⌈t ^ (r⁻¹)⌉` (`1 ≤ r`).
- `kor_expectation_weighted_mv`: general weighted expectation bound for `modDualGapMV` under
  Algorithm 1 relative to a measurable selection `sel` of `F`.
- `thm_Kor1_mv_capped`, `thm_Kor1_mv_decay_of_le`: diminishing step-size convergence rates for
  set-valued Korpelevich (`\label{thm_Kor1}` for set-valued `F`).
- `thm_Kor1_mv_const_capped`, `thm_Kor1_mv_const_of_le`: constant step-size convergence rates for
  set-valued Korpelevich (`\label{thm_Kor1}` for set-valued `F`).
- `thm_Kor2_mv_capped`, `thm_Kor2_mv_of_le`: inverse step-size weighted `O(1 / √T)` convergence
  rates for set-valued Korpelevich (`\label{thm_Kor2}` for set-valued `F`).

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`), Section 7
(`\label{sec:multi_valued_F}`, lines 1454–1473).
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section SetValuedInfeasibilityBounds

variable {H α Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
  {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
  (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
  (hsel_meas : Measurable (Function.uncurry subgradSel))
  (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
  (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
    subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
  (hMg_pos : 0 < M_g)
  (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
  (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
  {T : ℕ} {γ : ℕ → ℝ} (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t)
  (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
  {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
  {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
  (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α)
  (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)

include hYcl hYconv hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam
  hγ_nonneg hγ_sum hmFilt hv_meas hv_mem hc_pos hq_lt

/-- Expected norm infeasibility bound for weighted averages of `feasIter` iterates under any
sample-size schedule `Nseq`:
`𝔼[‖xHat - xTil‖] ≤ √D * (∑ t ∈ Icc 1 T, γ_t * (√(1 - q)) ^ (N_t)) / ∑ t ∈ Icc 1 T, γ_t`. -/
theorem integral_norm_weightedAvg_sub_projected_feasIter_le (Nseq : ℕ → ℕ)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let x : ℕ → Ω → H := fun t s ↦
      feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    ∫ s, ‖weightedAvg T γ (fun t ↦ x t s) -
        projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)‖ ∂P ≤
      Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
        ∑ t ∈ Finset.Icc 1 T, γ t := by
  intro x q
  obtain ⟨x₀, hx₀⟩ := hSne
  have hYne : Y.Nonempty := ⟨x₀, feasibleSet_subset_base Y g hx₀⟩
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hx_meas : ∀ t ∈ Finset.Icc 1 T, Measurable (x t) := fun t ht ↦
    measurable_feasIter (hmFilt t ht) d₀ β hg_meas hsel_meas (hv_meas t ht)
      fun j hj1 hjN ↦ hω_meas t ht j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  have hx_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, x t s ∈ Y := fun t ht s ↦
    feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem t ht s) (fun i ↦ ω t i s) (Nseq t)
  let xHat : Ω → H := fun s ↦ weightedAvg T γ (fun t ↦ x t s)
  let xTil : Ω → H := fun s ↦ projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)
  have hpath : ∀ s : Ω,
      ‖xHat s - xTil s‖ ≤
        (1 / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) (feasibleSet Y g) := fun s ↦
    (norm_weightedAvg_sub_projected_le ⟨x₀, hx₀⟩ hScl hSconv (fun t ↦ x t s)
      hγ_nonneg hγ_sum).trans_eq (by ring)
  have h_term_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ γ t * Metric.infDist (x t s) (feasibleSet Y g)) P := fun t ht ↦
    (integrable_infDist_of_mem ⟨x₀, hx₀⟩ (feasibleSet_subset_base Y g) hdiam (hx_meas t ht)
      (ae_of_all P (hx_mem t ht))).const_mul (γ t)
  have h_rhs_int : Integrable (fun s ↦ (1 / ∑ t ∈ Finset.Icc 1 T, γ t) *
      ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) (feasibleSet Y g)) P :=
    (MeasureTheory.integrable_finsetSum (Finset.Icc 1 T) h_term_int).const_mul _
  have h_lhs_int : Integrable (fun s ↦ ‖xHat s - xTil s‖) P := by
    have hmeas : Measurable (fun s ↦ ‖xHat s - xTil s‖) :=
      continuous_norm.measurable.comp
        ((measurable_weightedAvg T γ hx_meas).sub
          (measurable_projectedWeightedAvg (feasibleSet Y g) T γ hx_meas))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.sqrt D) (ae_of_all P fun s ↦ ?_)
    have hHat : xHat s ∈ Y :=
      weightedAvg_mem_of_convex hYconv hγ_nonneg hγ_sum fun t ht ↦ hx_mem t ht s
    have hTil : xTil s ∈ Y := feasibleSet_subset_base Y g
      (projectedWeightedAvg_mem ⟨x₀, hx₀⟩ hScl hSconv (fun t ↦ x t s) hγ_nonneg hγ_sum)
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      norm_sub_le_sqrt_diam hdiam hHat hTil
  have hdist : ∀ t ∈ Finset.Icc 1 T,
      ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ∂P ≤
        (Real.sqrt (1 - q)) ^ (Nseq t) * Real.sqrt D := fun t ht ↦
    integral_infDist_le hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd
      ⟨x₀, hx₀⟩ hdiam (hmFilt t ht) (hv_meas t ht) (hv_mem t ht) (hω_meas t ht) (hω_indep t ht)
      hc_pos hq_lt (hc_reg t ht)
  have hsum_le :
      ∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ∂P ≤
        Real.sqrt D * ∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hdist t ht) (hγ_nonneg t ht)
    linarith [show γ t * ((Real.sqrt (1 - q)) ^ (Nseq t) * Real.sqrt D) =
      Real.sqrt D * (γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) by ring]
  calc ∫ s, ‖xHat s - xTil s‖ ∂P
      ≤ ∫ s, (1 / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) (feasibleSet Y g) ∂P :=
        integral_mono_ae h_lhs_int h_rhs_int (ae_of_all P hpath)
    _ = (1 / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ∂P := by
        rw [integral_const_mul, MeasureTheory.integral_finsetSum _ h_term_int]
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
    _ = (∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ∂P) /
          ∑ t ∈ Finset.Icc 1 T, γ t := by ring
    _ ≤ Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t :=
        div_le_div_of_nonneg_right hsum_le hγ_sum.le

/-- Set-valued infeasibility bound (part 1) for any sample-size schedule `Nseq` and `0 ≤ B`:
`B * 𝔼[‖xHat - xTil‖] ≤ B * √D * max_{1 ≤ t ≤ T} (√(1 - q)) ^ (N_t)`. -/
theorem setValued_infeas_part1 {B : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T) (Nseq : ℕ → ℕ)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let x := fun t s ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    let q := β * (2 - β) / (c * M_g ^ 2)
    B * ∫ s, ‖weightedAvg T γ (fun t ↦ x t s) -
        projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)‖ ∂P ≤
      B * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) (fun t ↦ (Real.sqrt (1 - q)) ^ (Nseq t))
    := by
  intro x q
  have hbase := integral_norm_weightedAvg_sub_projected_feasIter_le (P := P) hYcl hYconv d₀
    hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hγ_nonneg hγ_sum hmFilt
    hv_meas hv_mem ω hc_pos hq_lt Nseq hω_meas hω_indep hc_reg
  let mSup := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
    (fun t ↦ (Real.sqrt (1 - q)) ^ (Nseq t))
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t) ≤
      (∑ t ∈ Finset.Icc 1 T, γ t) * mSup := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t ↦ (Real.sqrt (1 - q)) ^ (Nseq t)) ht) (hγ_nonneg t ht)
  have hdiv : (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
      ∑ t ∈ Finset.Icc 1 T, γ t ≤ mSup :=
    (div_le_iff₀ hγ_sum).mpr (hsum_le.trans_eq (mul_comm _ _))
  calc B * ∫ s, ‖weightedAvg T γ (fun t ↦ x t s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)‖ ∂P
      ≤ B * (Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t) :=
        mul_le_mul_of_nonneg_left hbase hB
    _ = B * Real.sqrt D * ((∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t) := by ring
    _ ≤ B * Real.sqrt D * mSup :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hB (Real.sqrt_nonneg D))

/-- Set-valued infeasibility bound (part 2) for the polynomial sample-size schedule
`N_t = ⌈t ^ (r⁻¹)⌉` (`1 ≤ r`) and `0 ≤ B`:
`B * 𝔼[‖xHat - xTil‖] ≤ B * √D * ((max γ / ∑ γ) * (2 ^ r * Γ(r + 1) / (log (1 / (1 - q))) ^ r))`.
-/
theorem setValued_infeas_part2 {B r : ℝ} (hB : 0 ≤ B) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (r⁻¹))), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (r⁻¹))),
        Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (r⁻¹))), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil ((t : ℝ) ^ (r⁻¹))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let x := fun t s ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    B * ∫ s, ‖weightedAvg T γ (fun t ↦ x t s) -
        projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)‖ ∂P ≤
      B * Real.sqrt D *
        (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
          (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r)) := by
  intro Nseq q x
  have hbase := integral_norm_weightedAvg_sub_projected_feasIter_le (P := P) hYcl hYconv d₀
    hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hγ_nonneg hγ_sum hmFilt
    hv_meas hv_mem ω hc_pos hq_lt Nseq hω_meas hω_indep hc_reg
  let γmax := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ
  have hγmax_nn : 0 ≤ γmax :=
    (hγ_nonneg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).trans
      (Finset.le_sup' γ (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t) ≤
      γmax * ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nseq t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' γ ht)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  have hgam : ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nseq t) ≤
      2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r := by
    simpa only [Nseq, one_div] using sum_sqrt_one_sub_pow_ceil_rpow_le hq₀ hq_lt hr T
  have hdiv : (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
      ∑ t ∈ Finset.Icc 1 T, γ t ≤
      (γmax / ∑ t ∈ Finset.Icc 1 T, γ t) *
        (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hsum_le.trans (mul_le_mul_of_nonneg_left hgam hγmax_nn))
      hγ_sum.le
  calc B * ∫ s, ‖weightedAvg T γ (fun t ↦ x t s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)‖ ∂P
      ≤ B * (Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t) :=
        mul_le_mul_of_nonneg_left hbase hB
    _ = B * Real.sqrt D * ((∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t) := by ring
    _ ≤ B * Real.sqrt D * ((γmax / ∑ t ∈ Finset.Icc 1 T, γ t) *
          (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r)) :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hB (Real.sqrt_nonneg D))

end SetValuedInfeasibilityBounds

section SetValuedKorpelevichPathSums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sum_Icc_sub_succ_mv (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k + 1)) = f 1 - f (n + 1) := by
  have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hm1, hmn⟩ ↦ ⟨m - 1, by omega, by omega⟩,
      fun ⟨i, hin, hm⟩ ↦ by subst hm; exact ⟨Nat.succ_pos i, hin⟩⟩
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  exact Finset.sum_range_sub' (fun k ↦ f (k + 1)) n

private lemma kor_path_sum_normal_mv {S : Set H} {T : ℕ} (hT : 1 ≤ T)
    {D c₁ c₂ : ℝ} {αseq a b F_t D_t I_t E_t : ℕ → ℝ} {xIt : ℕ → H} {x fx : H}
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (ha1 : a 1 ≤ D) (hb1 : b 1 ≤ D) (haT : 0 ≤ a (T + 1)) (hbT : 0 ≤ b (T + 1))
    (hstep : ∀ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ ≤
        a k - a (k + 1) + b k - b (k + 1) - c₁ * F_t k + c₂ * D_t k +
          2 * αseq k * I_t k + E_t k * (αseq k) ^ 2) :
    2 * (∑ k ∈ Finset.Icc 1 T, αseq k) * ⟪fx, projectedWeightedAvg S T αseq xIt - x⟫_ℝ ≤
      2 * D - c₁ * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) * F_t k +
        c₂ * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) * D_t k +
        2 * ∑ k ∈ Finset.Icc 1 T, αseq k * I_t k +
        ∑ k ∈ Finset.Icc 1 T, (αseq k * αseq k) * E_t k := by
  have hα_sum_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 :=
    (Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hlhs : ∑ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, αseq k) * ⟪fx, projectedWeightedAvg S T αseq xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hα_sum_ne fx (fun k ↦ Optimization.metricProj S (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ a k + b k
  have htele : ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) ≤ 2 * D := by
    rw [sum_Icc_sub_succ_mv φ T]; dsimp [φ]; linarith
  have hsum := Finset.sum_le_sum fun k hk ↦ show
      2 * αseq k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ ≤
        (φ k - φ (k + 1)) - c₁ * ((αseq k / αseq k) * F_t k) + c₂ * ((αseq k / αseq k) * D_t k) +
          2 * (αseq k * I_t k) + (αseq k * αseq k) * E_t k by
    have hk_step := hstep k hk
    rw [div_self (hα_pos k hk).ne', one_mul, one_mul]
    have hsq : αseq k * αseq k = (αseq k) ^ 2 := (sq _).symm
    dsimp [φ]; linarith
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

private lemma kor_path_sum_inv_mv {S : Set H} {T : ℕ} (hT : 1 ≤ T)
    {D c₁ c₂ : ℝ} {αseq a b F_t D_t I_t E_t : ℕ → ℝ} {xIt : ℕ → H} {x fx : H}
    (hant : Antitone αseq) (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (ha : ∀ k ∈ Finset.Icc 1 T, a k ≤ D) (hb : ∀ k ∈ Finset.Icc 1 T, b k ≤ D)
    (haT : 0 ≤ a (T + 1)) (hbT : 0 ≤ b (T + 1))
    (hstep : ∀ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ ≤
        a k - a (k + 1) + b k - b (k + 1) - c₁ * F_t k + c₂ * D_t k +
          2 * αseq k * I_t k + E_t k * (αseq k) ^ 2) :
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, projectedWeightedAvg S T γ xIt - x⟫_ℝ ≤
      2 * D * (αseq T)⁻¹ ^ 2 - c₁ * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * F_t k +
        c₂ * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * D_t k +
        2 * ∑ k ∈ Finset.Icc 1 T, γ k * I_t k +
        ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) * E_t k := by
  intro γ
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 :=
    (Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hα_pos k hk))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hlhs : ∑ k ∈ Finset.Icc 1 T,
      2 * γ k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, projectedWeightedAvg S T γ xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hγ_sum_ne fx (fun k ↦ Optimization.metricProj S (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ a k + b k
  have hsum := Finset.sum_le_sum fun k hk ↦ show
      2 * γ k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ ≤
        (((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) +
          ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k) -
          c₁ * ((γ k / αseq k) * F_t k) + c₂ * ((γ k / αseq k) * D_t k) +
          2 * (γ k * I_t k) + (γ k * αseq k) * E_t k by
    have hαk_ne : αseq k ≠ 0 := (hα_pos k hk).ne'
    have hmul := mul_le_mul_of_nonneg_left (hstep k hk) (inv_nonneg.mpr (sq_nonneg (αseq k)))
    have hL : ((αseq k) ^ 2)⁻¹ * (2 * αseq k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ) =
        2 * γ k * ⟪fx, Optimization.metricProj S (xIt k) - x⟫_ℝ := by
      dsimp [γ]; field_simp [hαk_ne]
    have hR : ((αseq k) ^ 2)⁻¹ * (a k - a (k + 1) + b k - b (k + 1) - c₁ * F_t k + c₂ * D_t k +
          2 * αseq k * I_t k + E_t k * (αseq k) ^ 2) =
        (((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) +
          ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k) -
          c₁ * ((γ k / αseq k) * F_t k) + c₂ * ((γ k / αseq k) * D_t k) +
          2 * (γ k * I_t k) + (γ k * αseq k) * E_t k := by
      dsimp [φ, γ]; field_simp [hαk_ne]; ring
    linarith
  have hφ_bd : ∀ k ∈ Finset.Icc 1 T, φ k ≤ 2 * D := fun k hk ↦ by
    dsimp [φ]; linarith [ha k hk, hb k hk]
  have htele : ∑ k ∈ Finset.Icc 1 T,
      ((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) ≤ 2 * D * (αseq 0)⁻¹ ^ 2 := by
    have hcongr : ∑ k ∈ Finset.Icc 1 T,
        ((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) =
        (αseq 0)⁻¹ ^ 2 * φ 1 - (αseq T)⁻¹ ^ 2 * φ (T + 1) := by
      simpa only [Nat.add_sub_cancel, Nat.sub_self] using
        sum_Icc_sub_succ_mv (fun k ↦ (αseq (k - 1))⁻¹ ^ 2 * φ k) T
    rw [hcongr]
    have hψ0 : (αseq 0)⁻¹ ^ 2 * φ 1 ≤ 2 * D * (αseq 0)⁻¹ ^ 2 := by
      nlinarith [hφ_bd 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩), sq_nonneg (αseq 0)⁻¹]
    have hφT : 0 ≤ φ (T + 1) := add_nonneg haT hbT
    linarith [mul_nonneg (sq_nonneg (αseq T)⁻¹) hφT]
  have hdiff_sum := sum_inv_sq_sub_mul_le hα_pos hant hφ_bd
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  linarith

end SetValuedKorpelevichPathSums

section SetValuedKorpelevichExpectation

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measurable_restrict_Icc_T {T : ℕ} {ξ : ℕ → Ω → Ξ}
    (h : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ k)) :
    ∀ j ∈ Finset.Icc 1 T, Measurable (ξ j) := fun j hj ↦
  h j (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ T)⟩)

private lemma kor_feas_cancel_mv {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {Fhat : H → Ξ → H} (hFhat_meas : Measurable (Function.uncurry Fhat))
    {T : ℕ} (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let vIt : ℕ → Ω → H := fun k s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let ζ : ℝ := q / (1 - q)
    let feasTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k / αseq k) *
      ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2
    let distTerm : ℕ → Ω → ℝ := fun k s ↦
      (γ k / αseq k) * Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, feasTerm k s) P) ∧
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, distTerm k s) P) ∧
    (ζ * ∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P -
      (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P ≤ 0) := by
  intro xIt vIt q ζ feasTerm distTerm
  obtain ⟨xStar, hxStar⟩ := hSne
  have hYne : Y.Nonempty := ⟨xStar, feasibleSet_subset_base Y g hxStar⟩
  have hξ₁_T := measurable_restrict_Icc_T hξ₁_meas
  have hξ₂_T := measurable_restrict_Icc_T hξ₂_meas
  have hx_meas : ∀ k ∈ Finset.Icc 1 T, Measurable (xIt k) := fun k hk ↦
    (measurable_korpelevichX_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω
      hx₀_meas k).mono
      (korFiltU_le hm₀ hξ₁_T hξ₂_T hω_meas (Finset.mem_Icc.mp hk).2) le_rfl
  have hx_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, xIt k s ∈ Y := fun k _ s ↦
    korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
  have hmV_le : ∀ k ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1) ≤ mΩ := fun k hk ↦
    korFiltV_le hm₀ hξ₁_meas hξ₂_meas hω_meas (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hv_filt : ∀ k ∈ Finset.Icc 1 T, Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] (vIt k) :=
    fun k hk ↦ by
      have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      have hv1 := measurable_korpelevichV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω hx₀_meas (k - 1)
      have heq : vIt k = fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) ((k - 1) + 1) := by
        ext s; dsimp [vIt]; rw [← hk_eq]
      rwa [heq]
  have hv_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, vIt k s ∈ Y := fun k _ s ↦
    korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
  have h_g_int : ∀ k ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq k),
      Integrable (fun s ↦ (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2) P :=
    fun k hk i hi ↦ by
      have hz_meas : Measurable (fun s ↦
          feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1)) :=
        measurable_feasIter (hmV_le k hk) d₀ β hg_meas hsel_meas (hv_filt k hk)
          fun j hj1 hji ↦ hω_meas k hk j (Finset.mem_Icc.mpr ⟨hj1,
            hji.trans ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)⟩)
      have hz_mem : ∀ s,
          feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1) ∈ Y := fun s ↦
        feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem k hk s) (fun j ↦ ω k j s) (i - 1)
      exact integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩
        (hω_meas k hk i hi) hz_meas (ae_of_all P hz_mem)
  have h_feas_int : ∀ k ∈ Finset.Icc 1 T, Integrable (feasTerm k) P := fun k hk ↦
    (MeasureTheory.integrable_finsetSum (Finset.Icc 1 (Nseq k)) (h_g_int k hk)).const_mul _
  have h_dist_int : ∀ k ∈ Finset.Icc 1 T, Integrable (distTerm k) P := fun k hk ↦
    (integrable_infDist_sq_of_mem ⟨xStar, hxStar⟩ (feasibleSet_subset_base Y g) hdiam
      (hx_meas k hk) (ae_of_all P (hx_mem k hk))).const_mul _
  refine ⟨by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_feas_int,
    by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_dist_int, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ h_dist_int, MeasureTheory.integral_finsetSum _ h_feas_int,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun k hk ↦ ?_
  have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hce := thm_inf_updates_condExp_sum (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam (hmV_le k hk) (hv_filt k hk)
    (hv_mem k hk) (hω_meas k hk) (hω_indep k hk) hc_pos hq_lt (hc_reg k hk)
  have hxIt_pt : ∀ s, feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (Nseq k) =
      xIt k s := fun s ↦ by
    dsimp [xIt, vIt]; conv_rhs => rw [hk_eq, korpelevichX_succ, ← hk_eq]
  dsimp only at hce
  simp_rw [hxIt_pt] at hce
  have hint_ce := integral_mono_ae (integrable_condExp.const_mul _)
    ((MeasureTheory.integrable_finsetSum _ fun _ _ ↦ integrable_condExp).const_mul _)
    (hce.mono fun s hs ↦ by simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hs)
  rw [integral_const_mul, integral_const_mul, integral_condExp (hmV_le k hk),
    MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_condExp)] at hint_ce
  have hsum_ce : ∑ i ∈ Finset.Icc 1 (Nseq k), ∫ s,
      P[fun s ↦ (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
        korFiltV m₀ ξ₁ ξ₂ ω Nseq (k - 1)] s ∂P =
      ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P := by
    rw [MeasureTheory.integral_finsetSum _ (h_g_int k hk)]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_condExp (hmV_le k hk)
  rw [hsum_ce] at hint_ce
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hζ_le : ζ ≤ (1 - q)⁻¹ ^ Nseq k - 1 := by
    have hpow : (1 - q)⁻¹ ≤ (1 - q)⁻¹ ^ Nseq k :=
      le_self_pow₀ ((one_le_inv₀ h1q_pos).mpr (by linarith))
        (Nat.one_le_iff_ne_zero.mp (hN_pos k hk))
    have hζ_eq : ζ = (1 - q)⁻¹ - 1 := by dsimp [ζ]; field_simp [h1q_pos.ne']; ring
    linarith
  have hcomb : ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P ≤
      (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_right hζ_le (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (by simpa [smul_eq_mul] using hint_ce)
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (hγ_pos k hk).le (hα_pos k hk).le)
  have hd_eq : ∫ s, distTerm k s ∂P =
      (γ k / αseq k) * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P :=
    integral_const_mul _ _
  have hf_eq : ∫ s, feasTerm k s ∂P =
      (γ k / αseq k) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
    integral_const_mul _ _
  rw [hd_eq, hf_eq]
  linarith [show ζ * ((γ k / αseq k) * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P) =
    (γ k / αseq k) * (ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P) by ring,
    show (β * (2 - β) / M_g ^ 2) * ((γ k / αseq k) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k),
      (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0)
        ^ 2 ∂P) =
    (γ k / αseq k) * ((β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k),
      (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0)
        ^ 2 ∂P) by ring]

private lemma kor_err_moments_mv {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β D : ℝ)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {sel : H → H} {Fhat : H → Ξ → H} {σ : ℝ} (hsel_F_meas : Measurable sel)
    (hFhat_meas : Measurable (Function.uncurry Fhat))
    {h₀ : H} (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ}
    (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = sel x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - sel x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - sel x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
    (C₀ : ℝ) :
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let uIt : ℕ → Ω → H := fun k s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let b₁ : ℕ → Ω → H := fun j s ↦ sel (xIt (j - 1) s) - Fhat (xIt (j - 1) s) (ξ₁ j s)
    let b₂ : ℕ → Ω → H := fun j s ↦ sel (uIt j s) - Fhat (uIt j s) (ξ₂ j s)
    let hIt : ℕ → Ω → H := fun k s ↦ projErrSeq (feasibleSet Y g) (fun j ↦ b₂ j s) αseq h₀ k
    let innTerm : ℕ → Ω → ℝ := fun k s ↦ γ k * ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ
    let errTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k * αseq k) *
      (C₀ + 7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2)
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, innTerm k s) P) ∧
    (∫ s, 2 * ∑ k ∈ Finset.Icc 1 T, innTerm k s ∂P = 0) ∧
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, errTerm k s) P) ∧
    (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P ≤
      (C₀ + 13 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) := by
  intro xIt uIt b₁ b₂ hIt innTerm errTerm
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hξ₁_T := measurable_restrict_Icc_T hξ₁_meas
  have hξ₂_T := measurable_restrict_Icc_T hξ₂_meas
  have hb₂_V : ∀ m : ℕ, Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (b₂ (m + 1)) := fun m ↦ by
    have hu_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (uIt (m + 1)) :=
      (measurable_korpelevichU_succ_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω
        hx₀_meas m).mono (korFiltMid_le_korFiltV m₀ ξ₁ ξ₂ ω Nseq m) le_rfl
    have hξ₂_V : Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq m] (ξ₂ (m + 1)) := by
      rw [korFiltV_def]
      exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    exact (hsel_F_meas.comp hu_V).sub (hFhat_meas.comp (hu_V.prodMk hξ₂_V))
  have hinner_zero : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ) P ∧
        ∫ s, ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0 := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have hu_mid := measurable_korpelevichU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
      αseq Nseq ξ₁ ξ₂ ω hx₀_meas k
    have hh_mid : Measurable[korFiltMid m₀ ξ₁ ξ₂ ω Nseq k] (hIt k) :=
      (measurable_projErrSeq_kor (feasibleSet Y g) ξ₁ ξ₂ ω Nseq hb₂_V αseq h₀ k).mono
        (korFiltU_le_korFiltMid m₀ ξ₁ ξ₂ ω Nseq k) le_rfl
    have hu_mem : ∀ s, uIt (k + 1) s ∈ Y := fun s ↦
      korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) (k + 1)
    have hW_bd : ∀ s, ‖uIt (k + 1) s - hIt k s‖ ≤ Real.sqrt D := fun s ↦
      norm_sub_le_sqrt_diam hdiam (hu_mem s)
        (feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv _ αseq hh₀ k))
    have hind := hξ₂_indep (k + 1) hk1_mem; simp only [Nat.add_sub_cancel] at hind
    exact stochError_inner_integrable_and_integral_eq_zero
      (korFiltMid_le hm₀ hξ₁_meas hξ₂_T hω_meas hk_le) hYcl.measurableSet hsel_F_meas hFhat_meas
      hu_mid (hu_mid.sub hh_mid) hu_mem hW_bd (hξ₂_meas (k + 1) hk1_mem) hind
      (hFhat_int₂ (k + 1) hk1_mem) (hunbiased₂ (k + 1) hk1_mem)
      (hvarInt₂ (k + 1) hk1_mem) (hvar₂ (k + 1) hk1_mem)
  have hb₁_sq : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ‖b₁ (k + 1) s‖ ^ 2) P ∧ ∫ s, ‖b₁ (k + 1) s‖ ^ 2 ∂P ≤ σ ^ 2 :=
    fun k hk ↦ by
      have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
      have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
      have hind := hξ₁_indep (k + 1) hk1_mem; simp only [Nat.add_sub_cancel] at hind
      have hres := stochError_sq_integrable_and_integral_le
        (korFiltU_le hm₀ hξ₁_T hξ₂_T hω_meas hk_le) hYcl.measurableSet hsel_F_meas hFhat_meas
        (measurable_korpelevichX_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq
          ξ₁ ξ₂ ω hx₀_meas k)
        (fun s ↦ korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _
          (hx₀_mem s) k)
        (hξ₁_meas (k + 1) hk1_mem) hind (hvarInt₁ (k + 1) hk1_mem) (hvar₁ (k + 1) hk1_mem)
      simpa [b₁, Nat.add_sub_cancel] using hres
  have hb₂_sq : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ‖b₂ (k + 1) s‖ ^ 2) P ∧ ∫ s, ‖b₂ (k + 1) s‖ ^ 2 ∂P ≤ σ ^ 2 :=
    fun k hk ↦ by
      have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
      have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
      have hind := hξ₂_indep (k + 1) hk1_mem; simp only [Nat.add_sub_cancel] at hind
      have hres := stochError_sq_integrable_and_integral_le
        (korFiltMid_le hm₀ hξ₁_meas hξ₂_T hω_meas hk_le) hYcl.measurableSet hsel_F_meas hFhat_meas
        (measurable_korpelevichU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq
          ξ₁ ξ₂ ω hx₀_meas k)
        (fun s ↦ korpelevichU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _
          (hx₀_mem s) (k + 1))
        (hξ₂_meas (k + 1) hk1_mem) hind (hvarInt₂ (k + 1) hk1_mem) (hvar₂ (k + 1) hk1_mem)
      simpa only [b₂] using hres
  have h_inn_int : ∀ k ∈ Finset.Icc 1 T, Integrable (innTerm k) P := fun k hk ↦
    (hinner_zero k hk).1.const_mul _
  have h_err_int : ∀ k ∈ Finset.Icc 1 T, Integrable (errTerm k) P := fun k hk ↦
    (((integrable_const C₀).add ((hb₂_sq k hk).1.const_mul 7)).add
      ((hb₁_sq k hk).1.const_mul 6)).const_mul (γ k * αseq k)
  refine ⟨by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_inn_int, ?_,
    by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_err_int, ?_⟩
  · rw [integral_const_mul, MeasureTheory.integral_finsetSum _ h_inn_int]
    have h0 : ∀ k ∈ Finset.Icc 1 T, ∫ s, innTerm k s ∂P = 0 := fun k hk ↦ by
      change ∫ s, γ k * ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0
      rw [integral_const_mul, (hinner_zero k hk).2, mul_zero]
    rw [Finset.sum_eq_zero h0, mul_zero]
  · rw [MeasureTheory.integral_finsetSum _ h_err_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 : Integrable (fun _ : Ω ↦ C₀) P := integrable_const _
    have h2 : Integrable (fun s ↦ 7 * ‖b₂ (k + 1) s‖ ^ 2) P := (hb₂_sq k hk).1.const_mul 7
    have h12 : Integrable (fun s ↦ C₀ + 7 * ‖b₂ (k + 1) s‖ ^ 2) P := h1.add h2
    have h3 : Integrable (fun s ↦ 6 * ‖b₁ (k + 1) s‖ ^ 2) P := (hb₁_sq k hk).1.const_mul 6
    have heq : ∫ s, errTerm k s ∂P = (γ k * αseq k) *
        (C₀ + 7 * ∫ s, ‖b₂ (k + 1) s‖ ^ 2 ∂P + 6 * ∫ s, ‖b₁ (k + 1) s‖ ^ 2 ∂P) := by
      change ∫ s, (γ k * αseq k) * (C₀ + 7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2) ∂P = _
      rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2, integral_const,
        integral_const_mul, integral_const_mul]
      simp
    rw [heq]
    have hle : C₀ + 7 * ∫ s, ‖b₂ (k + 1) s‖ ^ 2 ∂P + 6 * ∫ s, ‖b₁ (k + 1) s‖ ^ 2 ∂P ≤
        C₀ + 13 * σ ^ 2 := by linarith [(hb₂_sq k hk).2, (hb₁_sq k hk).2]
    exact (mul_le_mul_of_nonneg_left hle
      (mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le)).trans_eq (by ring)

/-- General weighted expected modified dual-gap bound for Algorithm 1 (`korpelevichX`) in the
set-valued setting (`modDualGapMV`, Section 7, lines 1454–1473), given a measurable selection
`sel` of `F` on `Y` and a pathwise weighted summed inequality `hpath_sum` for all `x ∈ S` and
`fx ∈ F x`. -/
theorem kor_expectation_weighted_mv {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → Set H} {sel : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ}
    (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hsel_F_meas : Measurable sel)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L)
    (hgrowth : IsSetValuedGrowthOn Y L M F)
    {xref fref h₀ : H} (hxRef : xref ∈ Y) (hfRef : fref ∈ F xref) (hh₀ : h₀ ∈ feasibleSet Y g)
    {T : ℕ} (hT : 1 ≤ T) (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = sel x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - sel x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - sel x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
    {initBound C_B C_extra : ℝ} (hCB : 0 ≤ C_B)
    (hpath_sum : ∀ s : Ω, ∀ x ∈ feasibleSet Y g, ∀ fx ∈ F x,
      let u := fun k ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let v := fun k ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let xIt := fun k ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let b₁ : ℕ → H := fun j ↦ sel (xIt (j - 1)) - Fhat (xIt (j - 1)) (ξ₁ j s)
      let b₂ : ℕ → H := fun j ↦ sel (u j) - Fhat (u j) (ξ₂ j s)
      let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
          ⟪fx, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
        initBound - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (β * (2 - β) / (c * M_g ^ 2) / (1 - β * (2 - β) / (c * M_g ^ 2))) *
            ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
            (C_B * ‖fx‖ ^ 2 + 6 * M ^ 2 + C_extra +
              7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2)) :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B_mv ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2) *
            ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        B_mv * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro B_mv xIt
  obtain ⟨xStar, hxStar⟩ := hSne
  have hYne : Y.Nonempty := ⟨xStar, feasibleSet_subset_base Y g hxStar⟩
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hGne : ∃ x ∈ feasibleSet Y g, (F x).Nonempty :=
    ⟨xStar, hxStar, sel xStar, hsel_mem xStar (feasibleSet_subset_base Y g hxStar)⟩
  have hF_bd_S : ∀ x ∈ feasibleSet Y g, ∀ fx ∈ F x, ‖fx‖ ≤ B_mv := fun x hx fx hfx ↦
    norm_le_boundedSetValuedOpConst hL hxRef hfRef hdiam hgrowth
      (feasibleSet_subset_base Y g hx) hfx
  have hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k := fun k hk ↦ (hγ_pos k hk).le
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let uIt : ℕ → Ω → H := fun k s ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let vIt : ℕ → Ω → H := fun k s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let b₁ : ℕ → Ω → H := fun j s ↦ sel (xIt (j - 1) s) - Fhat (xIt (j - 1) s) (ξ₁ j s)
  let b₂ : ℕ → Ω → H := fun j s ↦ sel (uIt j s) - Fhat (uIt j s) (ξ₂ j s)
  let hIt : ℕ → Ω → H := fun k s ↦ projErrSeq (feasibleSet Y g) (fun j ↦ b₂ j s) αseq h₀ k
  let xHat : Ω → H := fun s ↦ weightedAvg T γ (fun k ↦ xIt k s)
  let xTil : Ω → H := fun s ↦ projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)
  have hξ₁_T := measurable_restrict_Icc_T hξ₁_meas
  have hξ₂_T := measurable_restrict_Icc_T hξ₂_meas
  have hx_meas : ∀ k ∈ Finset.Icc 1 T, Measurable (xIt k) := fun k hk ↦
    (measurable_korpelevichX_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω
      hx₀_meas k).mono
      (korFiltU_le hm₀ hξ₁_T hξ₂_T hω_meas (Finset.mem_Icc.mp hk).2) le_rfl
  have hx_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, xIt k s ∈ Y := fun k _ s ↦
    korpelevichX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) k
  have hxHat_meas : Measurable xHat := measurable_weightedAvg T γ hx_meas
  have hxTil_meas : Measurable xTil := measurable_projectedWeightedAvg (feasibleSet Y g) T γ hx_meas
  have hxHat_mem : ∀ s, xHat s ∈ Y := fun s ↦
    weightedAvg_mem_of_convex hYconv hγ_nonneg hγ_sum_pos fun k hk ↦ hx_mem k hk s
  have hxTil_mem : ∀ s, xTil s ∈ feasibleSet Y g := fun s ↦
    projectedWeightedAvg_mem ⟨xStar, hxStar⟩ hScl hSconv (fun k ↦ xIt k s) hγ_nonneg hγ_sum_pos
  have hint_dg := integrable_dualGapMV (P := P) hGne (feasibleSet_subset_base Y g) hdiam
    hF_bd_S hxTil_meas (ae_of_all P fun s ↦ feasibleSet_subset_base Y g (hxTil_mem s))
  let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
  let ζ : ℝ := q / (1 - q)
  let feasTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k / αseq k) *
    ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
      (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2
  let distTerm : ℕ → Ω → ℝ := fun k s ↦
    (γ k / αseq k) * Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2
  let innTerm : ℕ → Ω → ℝ := fun k s ↦ γ k * ⟪b₂ (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ
  let errTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k * αseq k) *
    (C_B * B_mv ^ 2 + 6 * M ^ 2 + C_extra + 7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2)
  obtain ⟨h_sum_feas_int, h_sum_dist_int, h_feas_cancel⟩ :=
    kor_feas_cancel_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
      hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hFhat_meas αseq γ Nseq hN_pos hα_pos hγ_pos hm₀ hx₀_meas
      hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt hc_reg
  obtain ⟨h_sum_inn_int, h_inn_eval, h_sum_err_int, h_err_eval⟩ :=
    kor_err_moments_mv (P := P) hYcl hYconv d₀ β D hg_meas hsel_meas hgcont hgconv ⟨xStar, hxStar⟩
      hdiam hsel_F_meas hFhat_meas hh₀ αseq γ Nseq hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω
      hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁ hvarInt₂
      hvar₂ (C_B * B_mv ^ 2 + 6 * M ^ 2 + C_extra)
  have hpath_dg : ∀ s : Ω,
      (2 * ∑ k ∈ Finset.Icc 1 T, γ k) * dualGapMV (feasibleSet Y g) F (xTil s) ≤
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) := fun s ↦ by
    have hle_all : ∀ x ∈ feasibleSet Y g, ∀ fx ∈ F x,
        ⟪fx, xTil s - x⟫_ℝ ≤
          (initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
            2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
            (∑ k ∈ Finset.Icc 1 T, errTerm k s)) / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) :=
      fun x hx fx hfx ↦ by
        rw [le_div_iff₀ (by positivity)]
        have hp := hpath_sum s x hx fx hfx
        have hfx_sq : ‖fx‖ ^ 2 ≤ B_mv ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hF_bd_S x hx fx hfx) 2
        have hsum_le :
            ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
                (C_B * ‖fx‖ ^ 2 + 6 * M ^ 2 + C_extra +
                  7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2) ≤
              ∑ k ∈ Finset.Icc 1 T, errTerm k s := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le)
          linarith [mul_le_mul_of_nonneg_left hfx_sq hCB]
        have hp' : 2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, xTil s - x⟫_ℝ ≤
            initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
              ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
              2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
              ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
                (C_B * ‖fx‖ ^ 2 + 6 * M ^ 2 + C_extra +
                  7 * ‖b₂ (k + 1) s‖ ^ 2 + 6 * ‖b₁ (k + 1) s‖ ^ 2) := by
          simpa [feasTerm, distTerm, innTerm, b₁, b₂, uIt, xIt, hIt, vIt, xTil, q, ζ] using hp
        linarith [show ⟪fx, xTil s - x⟫_ℝ * (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
          2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, xTil s - x⟫_ℝ by ring]
    exact (mul_le_mul_of_nonneg_left (dualGapMV_le_of_forall hGne hle_all)
      (by positivity : 0 ≤ 2 * ∑ k ∈ Finset.Icc 1 T, γ k)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have h0 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s)) P :=
    (integrable_const initBound).sub (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2))
  have h1 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s)) P := h0.add (h_sum_dist_int.const_mul ζ)
  have h2 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
        2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s)) P := h1.add (h_sum_inn_int.const_mul 2)
  have h3 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
        2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
        (∑ k ∈ Finset.Icc 1 T, errTerm k s)) P := h2.add h_sum_err_int
  have hint_main := integral_mono (hint_dg.const_mul (2 * ∑ k ∈ Finset.Icc 1 T, γ k)) h3 hpath_dg
  have hrhs_split :
      ∫ s, initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P =
        initBound - (β * (2 - β) / M_g ^ 2) * (∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P) +
          ζ * (∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P) +
          (∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
          (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P) := by
    rw [integral_add h2 h_sum_err_int, integral_add h1 (h_sum_inn_int.const_mul 2),
      integral_add h0 (h_sum_dist_int.const_mul ζ),
      integral_sub (integrable_const initBound)
        (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2)),
      integral_const, integral_const_mul, integral_const_mul]
    simp only [probReal_univ, one_smul]
    rfl
  rw [integral_const_mul, hrhs_split, h_inn_eval] at hint_main
  have hdg_div : ∫ s, dualGapMV (feasibleSet Y g) F (xTil s) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B_mv ^ 2 + 6 * M ^ 2 + C_extra + 13 * σ ^ 2) *
            ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    linarith [hint_main, h_feas_cancel, h_err_eval]
  have hsplit := integral_modDualGapMV_le_add_mul_norm (P := P) (feasibleSet_subset_base Y g)
    hdiam hF_bd_S hxHat_meas hxTil_meas (ae_of_all P hxHat_mem) (ae_of_all P hxTil_mem)
    (ae_of_all P fun s ↦ ⟨sel (xTil s), hsel_mem _ (feasibleSet_subset_base Y g (hxTil_mem s))⟩)
  linarith

end SetValuedKorpelevichExpectation

private lemma diam_nonneg_mv {H α : Type*} [NormedAddCommGroup H] {Y : Set H} {g : α → H → ℝ}
    {D : ℝ} (hSne : (feasibleSet Y g).Nonempty)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) : 0 ≤ D := by
  obtain ⟨xStar, hxStar⟩ := hSne
  simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
    xStar (feasibleSet_subset_base Y g hxStar)

section SetValuedKorpelevichRates

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
  {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ : ℝ}
  (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1)
  (hg_meas : Measurable (Function.uncurry g))
  (hsel_meas : Measurable (Function.uncurry subgradSel))
  (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
  (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
    subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
  (hMg_pos : 0 < M_g)
  (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
  (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
  {F : H → Set H} {sel : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ}
  (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hsel_F_meas : Measurable sel)
  (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 < L)
  (hmono : IsSetValuedMonotoneOn Y F) (hgrowth : IsSetValuedGrowthOn Y L M F)
  {xref fref h₀ : H} (hxRef : xref ∈ Y) (hfRef : fref ∈ F xref) (hh₀ : h₀ ∈ feasibleSet Y g)
  {T : ℕ} (Nseq : ℕ → ℕ) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
  (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
  (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
  (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
  (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
  (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
  (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
    Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
  (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
    Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
  (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
    Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
  (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
  (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
  (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
  (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = sel x)
  (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
    Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - sel x‖ ^ 2) P)
  (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
  (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
    Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - sel x‖ ^ 2) P)
  (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)

include hYcl hYconv hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam
  hsel_mem hsel_F_meas hFhat_meas hL hmono hgrowth hxRef hfRef hh₀ hN_pos hm₀ hx₀_meas hx₀_mem
  hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂
  hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂

private lemma lem_Kor_normal_avg_mv (hT : 1 ≤ T) (αseq : ℕ → ℝ)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hα_ub : ∀ k ∈ Finset.Icc 1 T, αseq k ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / (∑ k ∈ Finset.Icc 1 T, αseq k) +
        ((((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) *
            ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) +
        B_mv * ∫ s, ‖weightedAvg T αseq (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)‖ ∂P := by
  intro B_mv q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let ζ : ℝ := q / (1 - q)
  have hζ_pos : 0 < ζ := div_pos hq_pos h1q_pos
  have hCB : 0 ≤ (1 - q) / q + 1 / w₄ := by positivity
  have hζ_inv : 1 / ζ + 1 / w₄ = (1 - q) / q + 1 / w₄ := by dsimp [ζ]; rw [one_div_div]
  have hexp := kor_expectation_weighted_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL.le hgrowth
    hxRef hfRef hh₀ hT αseq αseq Nseq hN_pos hα_pos hα_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas
    hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂
    hvarInt₁ hvar₁ hvarInt₂ hvar₂ (initBound := 2 * D) (C_B := (1 - q) / q + 1 / w₄)
    (C_extra := 0) hCB fun s x hx fx hfx ↦ by
      intro u v xIt' b₁ b₂ h
      exact kor_path_sum_normal_mv (S := feasibleSet Y g) (D := D)
        (c₁ := β * (2 - β) / M_g ^ 2) (c₂ := q / (1 - q)) (αseq := αseq)
        (a := fun k ↦ ‖v k - x‖ ^ 2) (b := fun k ↦ ‖h k - x‖ ^ 2)
        (F_t := fun k ↦ ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2)
        (D_t := fun k ↦ Metric.infDist (xIt' k) (feasibleSet Y g) ^ 2)
        (I_t := fun k ↦ ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ)
        (E_t := fun k ↦ ((1 - q) / q + 1 / w₄) * ‖fx‖ ^ 2 + 6 * M ^ 2 + 0 +
          7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2)
        (xIt := xIt') (x := x) (fx := fx) hT hα_pos
        (hdiam _ (korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _
          (hx₀_mem s) 1) _ (feasibleSet_subset_base Y g hx))
        (hdiam _ (feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv _ αseq hh₀ 1)) _
          (feasibleSet_subset_base Y g hx))
        (sq_nonneg _) (sq_nonneg _) fun k hk ↦ by
          have hlem := lem_Kor2_mv hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne Fhat hL
            hw₄₀ hw₄₁ hζ_pos hsel_mem hmono hgrowth αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
            (fun t i ↦ ω t i s) (h₀ := h₀) (hx₀_mem s) hx hfx (Finset.mem_Icc.mp hk).1
            (hα_pos k hk) (hα_ub k hk)
          rw [hζ_inv, korErr₁_def, korErr₂_def] at hlem
          dsimp only at hlem ⊢
          simpa only [add_zero] using hlem
  have hS_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 :=
    (Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hinit : 2 * D / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) =
      D / (∑ k ∈ Finset.Icc 1 T, αseq k) := by field_simp [hS_ne]
  have hsq : ∑ k ∈ Finset.Icc 1 T, αseq k * αseq k = ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ (sq (αseq k)).symm
  simpa only [add_zero, hinit, hsq] using hexp

private lemma kor_inv_avg_expectation_mv (hT : 1 ≤ T) (αseq : ℕ → ℝ) (hant : Antitone αseq)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hα_ub : ∀ k ∈ Finset.Icc 1 T, αseq k ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) :
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      D * (αseq T)⁻¹ ^ 2 / (∑ k ∈ Finset.Icc 1 T, γ k) +
        ((((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) * T) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        B_mv * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro γ B_mv q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let ζ : ℝ := q / (1 - q)
  have hζ_pos : 0 < ζ := div_pos hq_pos h1q_pos
  have hCB : 0 ≤ (1 - q) / q + 1 / w₄ := by positivity
  have hζ_inv : 1 / ζ + 1 / w₄ = (1 - q) / q + 1 / w₄ := by dsimp [ζ]; rw [one_div_div]
  have hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k := fun k hk ↦ inv_pos.mpr (hα_pos k hk)
  have hexp := kor_expectation_weighted_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL.le hgrowth
    hxRef hfRef hh₀ hT αseq γ Nseq hN_pos hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas
    hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂
    hvarInt₁ hvar₁ hvarInt₂ hvar₂ (initBound := 2 * D * (αseq T)⁻¹ ^ 2)
    (C_B := (1 - q) / q + 1 / w₄) (C_extra := 0) hCB fun s x hx fx hfx ↦ by
      intro u v xIt' b₁ b₂ h
      exact kor_path_sum_inv_mv (S := feasibleSet Y g) (D := D)
        (c₁ := β * (2 - β) / M_g ^ 2) (c₂ := q / (1 - q)) (αseq := αseq)
        (a := fun k ↦ ‖v k - x‖ ^ 2) (b := fun k ↦ ‖h k - x‖ ^ 2)
        (F_t := fun k ↦ ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2)
        (D_t := fun k ↦ Metric.infDist (xIt' k) (feasibleSet Y g) ^ 2)
        (I_t := fun k ↦ ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ)
        (E_t := fun k ↦ ((1 - q) / q + 1 / w₄) * ‖fx‖ ^ 2 + 6 * M ^ 2 + 0 +
          7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2)
        (xIt := xIt') (x := x) (fx := fx) hT hant hα_pos
        (fun k _ ↦ hdiam _ (korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq
          _ _ _ (hx₀_mem s) k) _ (feasibleSet_subset_base Y g hx))
        (fun k _ ↦ hdiam _ (feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv _ αseq hh₀ k))
          _ (feasibleSet_subset_base Y g hx))
        (sq_nonneg _) (sq_nonneg _) fun k hk ↦ by
          have hlem := lem_Kor2_mv hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne Fhat hL
            hw₄₀ hw₄₁ hζ_pos hsel_mem hmono hgrowth αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
            (fun t i ↦ ω t i s) (h₀ := h₀) (hx₀_mem s) hx hfx (Finset.mem_Icc.mp hk).1
            (hα_pos k hk) (hα_ub k hk)
          rw [hζ_inv, korErr₁_def, korErr₂_def] at hlem
          dsimp only at hlem ⊢
          simpa only [add_zero] using hlem
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 :=
    (Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hinit : 2 * D * (αseq T)⁻¹ ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
      D * (αseq T)⁻¹ ^ 2 / (∑ k ∈ Finset.Icc 1 T, γ k) := by field_simp [hγ_sum_ne]
  have hprod : ∑ k ∈ Finset.Icc 1 T, γ k * αseq k = (T : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, γ k * αseq k = 1 := fun k hk ↦ inv_mul_cancel₀ (hα_pos k hk).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega,
      nsmul_eq_mul, mul_one]
  simpa only [add_zero, hinit, hprod] using hexp

/-- Set-valued diminishing-step **Theorem** (capped form valid for all
`αbar > 0`, Section 7): expected `modDualGapMV` rate for Algorithm 1 with
`α_k = min (αbar / √(k + 1)) (√(1 - w₄) / (√2 L))`. -/
theorem thm_Kor1_mv_capped {αbar : ℝ} (hαbar : 0 < αbar) (hT : 1 ≤ T) :
    let c_step : ℝ := Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)
    let αseq : ℕ → ℝ := cappedStep αbar c_step
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step) +
        ((((1 - q) / q + 1 / w₄) * (boundedSetValuedOpConst L M D fref) ^ 2 +
            6 * M ^ 2 + 13 * σ ^ 2) *
            (αbar ^ 2 * Real.log ((T : ℝ) + 1))) /
          (2 * min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step)) +
        boundedSetValuedOpConst L M D fref * ∫ s, ‖weightedAvg T αseq (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)‖ ∂P := by
  intro c_step αseq q xIt
  let B_mv : ℝ := boundedSetValuedOpConst L M D fref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hD : 0 ≤ D := diam_nonneg_mv hSne hdiam
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hbase := lem_Kor_normal_avg_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL hmono hgrowth
    hxRef hfRef hh₀ Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂ hT αseq (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k)
    (fun k _ ↦ cappedStep_le_cap αbar c_step k)
  have hsum_ge := sum_cappedStep_ge hαbar c_step hT
  have hsum_sq := sum_cappedStep_sq_le hαbar.le hc_step_pos.le T
  have hmin_pos : 0 < min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step) :=
    lt_min (by have : (0 : ℝ) < T := Nat.cast_pos.mpr hT; positivity)
      (mul_pos (Nat.cast_pos.mpr hT) hc_step_pos)
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have h1 := div_le_div_of_nonneg_left hD hmin_pos hsum_ge
  have h2 : (K * ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) ≤
      (K * (αbar ^ 2 * Real.log ((T : ℝ) + 1))) /
        (2 * min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum_sq hK_nn)
      (by positivity) (by linarith)
  dsimp only [B_mv, q, K] at hbase h1 h2 ⊢
  linarith

/-- Set-valued diminishing-step **Theorem** (literal regime
`αbar ≤ √(1 - w₄) / L`, Section 7): `O(log T / √T)` expected `modDualGapMV` rate. -/
theorem thm_Kor1_mv_decay_of_le {αbar : ℝ} (hαbar : 0 < αbar) (hT : 1 ≤ T)
    (hα_le : αbar ≤ Real.sqrt (1 - w₄) / L) :
    let αseq : ℕ → ℝ := cappedStep αbar (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      Real.sqrt 2 * D / (αbar * Real.sqrt T) +
        ((αbar / Real.sqrt 2) *
            (((1 - q) / q + 1 / w₄) * (boundedSetValuedOpConst L M D fref) ^ 2 +
              6 * M ^ 2 + 13 * σ ^ 2) *
          Real.log ((T : ℝ) + 1)) / Real.sqrt T +
        boundedSetValuedOpConst L M D fref * ∫ s, ‖weightedAvg T αseq (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)‖ ∂P := by
  intro αseq q xIt
  let B_mv : ℝ := boundedSetValuedOpConst L M D fref
  have hcap := thm_Kor1_mv_capped (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL hmono hgrowth
    hxRef hfRef hh₀ Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂ hαbar hT
  have hsqrtT_ge1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by exact_mod_cast hT)
  have hsqrtT_pos : 0 < Real.sqrt T := lt_of_lt_of_le zero_lt_one hsqrtT_ge1
  have hT_sqrt : Real.sqrt T ≤ (T : ℝ) := by
    calc Real.sqrt T = 1 * Real.sqrt T := (one_mul _).symm
      _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_right hsqrtT_ge1 hsqrtT_pos.le
      _ = T := Real.mul_self_sqrt (by positivity)
  have hbranch : αbar * Real.sqrt T / Real.sqrt 2 ≤
      (T : ℝ) * (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) := by
    have hdiv := div_le_div_of_nonneg_right hα_le (Real.sqrt_nonneg 2)
    rw [div_div, mul_comm L] at hdiv
    have hmul := mul_le_mul hdiv hT_sqrt hsqrtT_pos.le (by positivity)
    linarith [show αbar / Real.sqrt 2 * Real.sqrt T = αbar * Real.sqrt T / Real.sqrt 2 by ring,
      show Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) * T =
        T * (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) by ring]
  dsimp only at hcap
  rw [min_eq_left hbranch] at hcap
  have hα_ne : αbar ≠ 0 := hαbar.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := hsqrtT_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq1 : D / (αbar * Real.sqrt T / Real.sqrt 2) = Real.sqrt 2 * D / (αbar * Real.sqrt T) := by
    field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
  have heq2 : (((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) *
        (αbar ^ 2 * Real.log ((T : ℝ) + 1)) / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) =
      (αbar / Real.sqrt 2) * (((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) *
        Real.log ((T : ℝ) + 1) / Real.sqrt T := by
    field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]; rw [Real.sq_sqrt (by norm_num)]
  dsimp only [B_mv, q] at hcap heq2 ⊢
  rw [heq1, heq2] at hcap
  exact hcap

/-- Set-valued constant-step **Theorem** (capped form valid for all
`αbar > 0`, Section 7): expected `modDualGapMV` rate for Algorithm 1 with
`α_k = min (αbar / √T) (√(1 - w₄) / (√2 L))`. -/
theorem thm_Kor1_mv_const_capped {αbar : ℝ} (hαbar : 0 < αbar) (hT : 1 ≤ T) :
    let αval : ℝ := min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let αseq : ℕ → ℝ := fun _ ↦ αval
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / (T * αval) +
        αval * (((1 - q) / q + 1 / w₄) * (boundedSetValuedOpConst L M D fref) ^ 2 +
          6 * M ^ 2 + 13 * σ ^ 2) / 2 +
        boundedSetValuedOpConst L M D fref * ∫ s, ‖weightedAvg T αseq (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)‖ ∂P := by
  intro αval αseq q xIt
  let B_mv : ℝ := boundedSetValuedOpConst L M D fref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hc_step_pos : 0 < Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) :=
    div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hαval_pos : 0 < αval := lt_min (div_pos hαbar (Real.sqrt_pos.mpr hT_pos)) hc_step_pos
  have hbase := lem_Kor_normal_avg_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL hmono hgrowth
    hxRef hfRef hh₀ Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂ hT αseq (fun _ _ ↦ hαval_pos) (fun _ _ ↦ min_le_right _ _)
  have hsum_eq : ∑ _k ∈ Finset.Icc 1 T, αseq _k = (T : ℝ) * αval := by
    dsimp only [αseq]
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
  have hsum_sq : ∑ _k ∈ Finset.Icc 1 T, (αseq _k) ^ 2 = (T : ℝ) * αval ^ 2 := by
    dsimp only [αseq]
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
  have heq2 : (K * ((T : ℝ) * αval ^ 2)) / (2 * ((T : ℝ) * αval)) = αval * K / 2 := by
    field_simp [hT_pos.ne', hαval_pos.ne']
  dsimp only [B_mv, q, K] at hbase heq2 ⊢
  rw [hsum_eq, hsum_sq, heq2] at hbase
  exact hbase

/-- Set-valued constant-step **Theorem** (literal regime
`αbar / √T ≤ √(1 - w₄) / (√2 L)`, Section 7): `O(1 / √T)` expected `modDualGapMV` rate. -/
theorem thm_Kor1_mv_const_of_le {αbar : ℝ} (hαbar : 0 < αbar) (hT : 1 ≤ T)
    (hα_le : αbar / Real.sqrt T ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) :
    let αseq : ℕ → ℝ :=
      fun _ ↦ min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / (αbar * Real.sqrt T) +
        αbar * (((1 - q) / q + 1 / w₄) * (boundedSetValuedOpConst L M D fref) ^ 2 +
          6 * M ^ 2 + 13 * σ ^ 2) / Real.sqrt T +
        boundedSetValuedOpConst L M D fref * ∫ s, ‖weightedAvg T αseq (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)‖ ∂P := by
  intro αseq q xIt
  let B_mv : ℝ := boundedSetValuedOpConst L M D fref
  let αval : ℝ := min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hcap := thm_Kor1_mv_const_capped (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL hmono
    hgrowth hxRef hfRef hh₀ Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂ hαbar hT
  have hαval_eq : αval = αbar / Real.sqrt T := min_eq_left hα_le
  have heq1 : D / ((T : ℝ) * (αbar / Real.sqrt T)) = D / (αbar * Real.sqrt T) := by
    field_simp [hαbar.ne', hT_pos.ne', hsqrtT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]
  have heq2 : (αbar / Real.sqrt T) * K / 2 = αbar * K / (2 * Real.sqrt T) := by ring
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hle2 : αbar * K / (2 * Real.sqrt T) ≤ αbar * K / Real.sqrt T :=
    div_le_div_of_nonneg_left (mul_nonneg hαbar.le hK_nn) hsqrtT_pos (by linarith)
  dsimp only [αval] at hαval_eq
  dsimp only [xIt, αseq, αval] at hcap ⊢
  rw [hαval_eq] at hcap ⊢
  rw [heq1, heq2] at hcap
  dsimp only [B_mv, q, K] at hcap hle2 ⊢
  linarith

/-- Set-valued inverse-weighted **Theorem** (capped form valid for all
`αbar > 0`, `2 ≤ T`, Section 7): expected `modDualGapMV` bound with inverse step-size weights
`γ_k = (cappedStep αbar c_step k)⁻¹`. -/
theorem thm_Kor2_mv_capped {αbar : ℝ} (hαbar : 0 < αbar) (hT : 2 ≤ T) :
    let c_step : ℝ := Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)
    let αseq : ℕ → ℝ := cappedStep αbar c_step
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      D * (max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹) ^ 2 /
          max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
            (c_step⁻¹ * T) +
        ((((1 - q) / q + 1 / w₄) * (boundedSetValuedOpConst L M D fref) ^ 2 +
            6 * M ^ 2 + 13 * σ ^ 2) * T) /
          (2 * max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
            (c_step⁻¹ * T)) +
        boundedSetValuedOpConst L M D fref * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro c_step αseq γ q xIt
  let B_mv : ℝ := boundedSetValuedOpConst L M D fref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hD : 0 ≤ D := diam_nonneg_mv hSne hdiam
  have hT1 : 1 ≤ T := by omega
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hbase := kor_inv_avg_expectation_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL hmono
    hgrowth hxRef hfRef hh₀ Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂ hT1 αseq (cappedStep_antitone hαbar.le c_step)
    (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k) (fun k _ ↦ cappedStep_le_cap αbar c_step k)
  have hmax_inv : (αseq T)⁻¹ = max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹ := by
    rw [← inv_cappedStep_max_eq hαbar hc_step_pos hT1]
    refine le_antisymm (Finset.le_sup' (fun k ↦ (cappedStep αbar c_step k)⁻¹)
      (Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩)) ?_
    exact Finset.sup'_le _ _ fun k hk ↦
      inv_anti₀ (cappedStep_pos hαbar hc_step_pos T)
        (cappedStep_antitone hαbar.le c_step (Finset.mem_Icc.mp hk).2)
  have hsum_ge := inv_cappedStep_sum_ge hαbar hc_step_pos hT
  have hden_pos : 0 < max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) *
      (T : ℝ) ^ ((3 : ℝ) / 2)) (c_step⁻¹ * T) :=
    lt_max_of_lt_right (mul_pos (inv_pos.mpr hc_step_pos) (Nat.cast_pos.mpr hT1))
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have h1 : D * (αseq T)⁻¹ ^ 2 / (∑ k ∈ Finset.Icc 1 T, γ k) ≤
      D * (max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹) ^ 2 /
        max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
          (c_step⁻¹ * T) := by
    rw [hmax_inv]
    exact div_le_div_of_nonneg_left (mul_nonneg hD (sq_nonneg _)) hden_pos hsum_ge
  have h2 : (K * T) / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) ≤
      (K * T) / (2 * max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) *
        (T : ℝ) ^ ((3 : ℝ) / 2)) (c_step⁻¹ * T)) :=
    div_le_div_of_nonneg_left (mul_nonneg hK_nn (Nat.cast_nonneg T)) (by positivity) (by linarith)
  dsimp only [B_mv, q, K] at hbase h1 h2 ⊢
  linarith

/-- Set-valued inverse-weighted **Theorem** (literal regime
`αbar ≤ √(1 - w₄) / L`, `2 ≤ T`, Section 7): `O(1 / √T)` expected `modDualGapMV` rate under
inverse step-size weights `γ_k = α_k⁻¹`. -/
theorem thm_Kor2_mv_of_le {αbar : ℝ} (hαbar : 0 < αbar) (hT : 2 ≤ T)
    (hα_le : αbar ≤ Real.sqrt (1 - w₄) / L) :
    let αseq : ℕ → ℝ := cappedStep αbar (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      (3 * D / αbar + αbar * (((1 - q) / q + 1 / w₄) * (boundedSetValuedOpConst L M D fref) ^ 2 +
          6 * M ^ 2 + 13 * σ ^ 2)) /
          (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
        boundedSetValuedOpConst L M D fref * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro αseq γ q xIt
  let B_mv : ℝ := boundedSetValuedOpConst L M D fref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B_mv ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hD : 0 ≤ D := diam_nonneg_mv hSne hdiam
  have hT1 : 1 ≤ T := by omega
  have hc_step_pos : 0 < Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) :=
    div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hbase := kor_inv_avg_expectation_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem hsel_F_meas hFhat_meas hL hmono
    hgrowth hxRef hfRef hh₀ Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂ hT1 αseq (cappedStep_antitone hαbar.le _)
    (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k) (fun k _ ↦ cappedStep_le_cap _ _ k)
  have hdiv2 : αbar / Real.sqrt 2 ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) := by
    have h := div_le_div_of_nonneg_right hα_le (Real.sqrt_nonneg 2)
    rwa [div_div, mul_comm L (Real.sqrt 2)] at h
  have hαT : αseq T = αbar / Real.sqrt ((T : ℝ) + 1) :=
    cappedStep_eq_uncapped hαbar.le hT1 hdiv2
  have hsum_eq : ∑ k ∈ Finset.Icc 1 T, (αseq k)⁻¹ =
      ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp [αseq]; rw [cappedStep_eq_uncapped hαbar.le (Finset.mem_Icc.mp hk).1 hdiv2]
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  dsimp only [γ] at hbase ⊢
  rw [hαT, inv_div, hsum_eq] at hbase
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1_le : (T : ℝ) + 1 ≤ (3 / 2 : ℝ) * T := by
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hcoeff_pos : 0 < Real.sqrt (3 / 2) - 2 / 3 := by
    have hlt : (2 / 3 : ℝ) < Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let S_lb : ℝ := (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)
  have hS_lb_pos : 0 < S_lb :=
    mul_pos (mul_pos (one_div_pos.mpr hαbar) hcoeff_pos) (Real.rpow_pos_of_pos hT_pos _)
  have hS_ge := sum_sqrt_ge hαbar hT
  have hnum1 : D * (Real.sqrt ((T : ℝ) + 1) / αbar) ^ 2 ≤ D * ((3 / 2 : ℝ) * T / αbar ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hD
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right hT1_le (sq_nonneg αbar)
  have hterm1 := div_le_div₀ (by positivity) hnum1 hS_lb_pos hS_ge
  have hterm2 : (K * T) / (2 * ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      (K * T) / (2 * S_lb) :=
    div_le_div_of_nonneg_left (mul_nonneg hK_nn hT_pos.le) (by positivity)
      (mul_le_mul_of_nonneg_left hS_ge (by norm_num))
  have hpow := rpow_three_halves_eq_mul_sqrt hT_pos.le
  have hid : D * ((3 / 2 : ℝ) * T / αbar ^ 2) / S_lb + (K * T) / (2 * S_lb) =
      (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) := by
    dsimp [S_lb]; rw [hpow]
    field_simp [hαbar.ne', hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hcoeff_pos.ne']
  dsimp only [K, B_mv, q] at hbase hterm2 hid ⊢
  linarith

end SetValuedKorpelevichRates

end

end Papers.arxiv_2509_12613
