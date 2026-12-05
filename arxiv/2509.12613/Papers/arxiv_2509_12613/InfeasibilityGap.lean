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

public import Papers.arxiv_2509_12613.MeasurabilityBounds
public import Papers.arxiv_2509_12613.Sequences

import Papers.arxiv_2509_12613.FeasibilityUpdates
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected Infeasibility Gap Bounds and Sample-Size Schedules

Expected modified dual-gap decomposition `\eqref{inf_rel}` and expected infeasibility violation
bounds for weighted averages of `feasIter` iterates (`Algorithm 2`), covering arbitrary schedules,
polynomial growth `N_t = ⌈t ^ (1 / r)⌉`, max-capped schedules `N_t = max N ⌈t ^ (1 / r)⌉`, and
logarithmic growth `N_t = ⌈log_m(t + 1)⌉`.

## Main declarations

- `integral_modDualGap_le_add_infeasTerm`: expected relation `\eqref{inf_rel}` splitting
  `𝔼[Ĝ(xHat)]` into `𝔼[G(xTil)] + 𝔼[V(xHat, xTil)]`.
- `integral_infeasTerm_weightedAvg_le`: general weighted-average infeasibility bound in terms of
  per-iterate expected distances to `S`.
- `integral_infeasTerm_feasIter_le`: bound `\eqref{inf_up_bd1}` for `feasIter` under any sample
  schedule `Nseq`.
- `lem_inf_gap_bd_part1`, `lem_inf_gap_bd_of_sum_le`, `lem_inf_gap_bd_part2`: Lemma
  `\label{lem_inf_gap_bd}` parts (i) and (ii), plus the weight-ratio sum bound.
- `infeasTerm_max_schedule_le`: max-capped schedule `min` bound (Section 5, lines 972–975).
- `infeasTerm_log_schedule_le`: piecewise logarithmic-schedule bounds (Section 6 remark,
  lines 1381–1393).

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 5: `\eqref{inf_rel}` (lines 920–924, using `infeasTerm`
  with the absolute value inside the supremum over `S`),
  `\eqref{inf_up_bd1}`, `\eqref{inf_up_bd2}`, and lines 972–975.
- Section 6: logarithmic sample-size schedule remark at lines
  1381–1393.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section InfeasibilityGapBounds

variable {H α Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expected version of repaired relation `\eqref{inf_rel}`:
`𝔼[Ĝ(xHat)] ≤ 𝔼[G(xTil)] + 𝔼[V(xHat, xTil)]` whenever `xHat ∈ Y` and `xTil ∈ S` a.e. -/
theorem integral_modDualGap_le_add_infeasTerm {S Y : Set H} {F : H → H} {B D : ℝ}
    (hSne : S.Nonempty) (hSY : S ⊆ Y) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ S, ‖F x‖ ≤ B) {xHat xTil : Ω → H}
    (hxHat_meas : Measurable xHat) (hxTil_meas : Measurable xTil)
    (hxHat_mem : ∀ᵐ s ∂P, xHat s ∈ Y) (hxTil_mem : ∀ᵐ s ∂P, xTil s ∈ S) :
    ∫ s, modDualGap S F (xHat s) ∂P ≤
      ∫ s, dualGap S F (xTil s) ∂P + ∫ s, infeasTerm S F (xHat s) (xTil s) ∂P := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_diam hdiam
  have hS_bd : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx ↦ hR x (hSY hx)
  have hxTil_Y : ∀ᵐ s ∂P, xTil s ∈ Y := hxTil_mem.mono fun s hs ↦ hSY hs
  have hint_mod := integrable_modDualGap hSne hSY hdiam hF hxHat_meas hxHat_mem
  have hint_dg := integrable_dualGap hSne hSY hdiam hF hxTil_meas hxTil_Y
  have hint_inf := integrable_infeasTerm hSne hdiam hF hxHat_meas hxTil_meas hxHat_mem hxTil_Y
  have hae : (fun s ↦ modDualGap S F (xHat s)) ≤ᵐ[P]
      fun s ↦ dualGap S F (xTil s) + infeasTerm S F (xHat s) (xTil s) := by
    filter_upwards [hxTil_mem] with s hs
    have hbdd_hat : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat s - xTil s⟫_ℝ} := by
      refine ⟨max B 0 * ‖xHat s - xTil s‖, fun r ⟨x, hx, hr⟩ ↦ ?_⟩
      rw [hr]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hF x hx).trans (le_max_left _ _)) (norm_nonneg _))
    exact modDualGap_le_dualGap_add_infeasTerm hSne hs hbdd_hat
      (dualGap_bddAbove_of_bounded hF hS_bd (xTil s))
      (infeasTerm_bddAbove_of_bounded hF (xHat s) (xTil s))
  calc ∫ s, modDualGap S F (xHat s) ∂P
      ≤ ∫ s, (dualGap S F (xTil s) + infeasTerm S F (xHat s) (xTil s)) ∂P :=
        integral_mono_ae hint_mod (hint_dg.add hint_inf) hae
    _ = ∫ s, dualGap S F (xTil s) ∂P + ∫ s, infeasTerm S F (xHat s) (xTil s) ∂P :=
        integral_add hint_dg hint_inf

section CompleteGapBounds

variable [CompleteSpace H]

/-- Weighted-average infeasibility bound in terms of expected per-iterate distances to `S`:
`𝔼[infeasTerm S F xHat xTil] ≤ B * (∑_{t=1}^T γ_t * 𝔼[dist(x_t, S)]) / ∑_{t=1}^T γ_t`. -/
theorem integral_infeasTerm_weightedAvg_le {S Y : Set H} {F : H → H} {B D : ℝ}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S) (hSY : S ⊆ Y)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) (hF : ∀ x ∈ S, ‖F x‖ ≤ B)
    {T : ℕ} {γ : ℕ → ℝ} (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t)
    (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t) {x : ℕ → Ω → H}
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, Measurable (x t))
    (hx_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, x t s ∈ Y) :
    ∫ s, infeasTerm S F (weightedAvg T γ (fun t ↦ x t s))
        (projectedWeightedAvg S T γ (fun t ↦ x t s)) ∂P ≤
      B * (∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) S ∂P) /
        ∑ t ∈ Finset.Icc 1 T, γ t := by
  obtain ⟨x₀, hx₀⟩ := hSne
  have hB : 0 ≤ B := (norm_nonneg (F x₀)).trans (hF x₀ hx₀)
  let xHat : Ω → H := fun s ↦ weightedAvg T γ (fun t ↦ x t s)
  let xTil : Ω → H := fun s ↦ projectedWeightedAvg S T γ (fun t ↦ x t s)
  have hpath : ∀ s : Ω,
      infeasTerm S F (xHat s) (xTil s) ≤
        (B / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) S := fun s ↦ by
    have h1 := infeasTerm_le_mul_norm ⟨x₀, hx₀⟩ hF (xHat s) (xTil s)
    have h2 := norm_weightedAvg_sub_projected_le ⟨x₀, hx₀⟩ hScl hSconv (fun t ↦ x t s)
      hγ_nonneg hγ_sum
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hB)).trans_eq (by ring)
  have h_inf_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun s ↦ Metric.infDist (x t s) S) P :=
    fun t ht ↦ integrable_infDist_of_mem ⟨x₀, hx₀⟩ hSY hdiam (hx_meas t ht)
      (ae_of_all P (hx_mem t ht))
  have h_term_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ γ t * Metric.infDist (x t s) S) P :=
    fun t ht ↦ (h_inf_int t ht).const_mul (γ t)
  have h_rhs_int :
      Integrable (fun s ↦ (B / ∑ t ∈ Finset.Icc 1 T, γ t) *
        ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) S) P :=
    (MeasureTheory.integrable_finsetSum (Finset.Icc 1 T) h_term_int).const_mul _
  have h_lhs_int : Integrable (fun s ↦ infeasTerm S F (xHat s) (xTil s)) P := by
    have hmeas : Measurable (fun s ↦ infeasTerm S F (xHat s) (xTil s)) :=
      (measurable_infeasTerm hF).comp ((measurable_weightedAvg T γ hx_meas).prodMk
        (measurable_projectedWeightedAvg S T γ hx_meas))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (B * Real.sqrt D) (ae_of_all P fun s ↦ ?_)
    have hnn := infeasTerm_nonneg ⟨x₀, hx₀⟩ F (xHat s) (xTil s)
      (infeasTerm_bddAbove_of_bounded hF _ _)
    have hnorm_bd : ‖xHat s - xTil s‖ ≤ Real.sqrt D := by
      have h2 := norm_weightedAvg_sub_projected_le ⟨x₀, hx₀⟩ hScl hSconv (fun t ↦ x t s)
        hγ_nonneg hγ_sum
      have hsum_le : ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) S ≤
          (∑ t ∈ Finset.Icc 1 T, γ t) * Real.sqrt D := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
          (infDist_le_sqrt_diam ⟨x₀, hx₀⟩ hSY hdiam (hx_mem t ht s)) (hγ_nonneg t ht)
      exact h2.trans ((div_le_iff₀ hγ_sum).mpr (hsum_le.trans_eq (mul_comm _ _)))
    have hbd := (infeasTerm_le_mul_norm ⟨x₀, hx₀⟩ hF (xHat s) (xTil s)).trans
      (mul_le_mul_of_nonneg_left hnorm_bd hB)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hbd
  calc ∫ s, infeasTerm S F (xHat s) (xTil s) ∂P
      ≤ ∫ s, (B / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) S ∂P :=
        integral_mono_ae h_lhs_int h_rhs_int (ae_of_all P hpath)
    _ = (B / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∫ s, ∑ t ∈ Finset.Icc 1 T, γ t * Metric.infDist (x t s) S ∂P :=
        integral_const_mul _ _
    _ = (B / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, ∫ s, γ t * Metric.infDist (x t s) S ∂P := by
        rw [MeasureTheory.integral_finsetSum _ h_term_int]
    _ = (B / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) S ∂P := by
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
    _ = B * (∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) S ∂P) /
          ∑ t ∈ Finset.Icc 1 T, γ t := by ring

/-- Expected infeasibility bound `\eqref{inf_up_bd1}` for `feasIter` iterates under arbitrary
sample-size schedule `Nseq`. -/
theorem integral_infeasTerm_feasIter_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ} {F : H → H} {B : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B) {T : ℕ} {γ : ℕ → ℝ}
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
    {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
    (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let x : ℕ → Ω → H := fun t s ↦
      feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P ≤
      B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
        ∑ t ∈ Finset.Icc 1 T, γ t := by
  intro x q
  obtain ⟨x₀, hx₀⟩ := hSne
  have hYne : Y.Nonempty := ⟨x₀, feasibleSet_subset_base Y g hx₀⟩
  have hB : 0 ≤ B := (norm_nonneg (F x₀)).trans (hF x₀ hx₀)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hx_meas : ∀ t ∈ Finset.Icc 1 T, Measurable (x t) := fun t ht ↦
    measurable_feasIter (hmFilt t ht) d₀ β hg_meas hsel_meas (hv_meas t ht)
      fun j hj1 hjN ↦ hω_meas t ht j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  have hx_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, x t s ∈ Y := fun t ht s ↦
    feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem t ht s) (fun i ↦ ω t i s) (Nseq t)
  have hbase := integral_infeasTerm_weightedAvg_le (P := P) ⟨x₀, hx₀⟩ hScl hSconv
    (feasibleSet_subset_base Y g) hdiam hF hγ_nonneg hγ_sum hx_meas hx_mem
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
  calc ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P
      ≤ B * (∑ t ∈ Finset.Icc 1 T, γ t * ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ∂P) /
          ∑ t ∈ Finset.Icc 1 T, γ t := hbase
    _ ≤ B * (Real.sqrt D * ∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hB) hγ_sum.le
    _ = B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
          ∑ t ∈ Finset.Icc 1 T, γ t := by ring

private lemma weighted_sum_ratio_le_sup {B D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    {γ a : ℕ → ℝ} (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t)
    (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t) {lhs : ℝ}
    (hbase : lhs ≤ B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * a t) /
      ∑ t ∈ Finset.Icc 1 T, γ t) :
    lhs ≤ B * Real.sqrt D * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a := by
  let mSup := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, γ t * a t ≤ (∑ t ∈ Finset.Icc 1 T, γ t) * mSup := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' a ht) (hγ_nonneg t ht)
  have hdiv : (∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t ≤ mSup :=
    (div_le_iff₀ hγ_sum).mpr (hsum_le.trans_eq (mul_comm _ _))
  calc lhs ≤ B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t :=
        hbase
    _ = B * Real.sqrt D * ((∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t) := by
        ring
    _ ≤ B * Real.sqrt D * mSup :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hB (Real.sqrt_nonneg D))

private lemma weighted_sum_ratio_le_max_sum {B D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    {γ a : ℕ → ℝ} (ha_nn : ∀ t, 0 ≤ a t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t) {lhs : ℝ}
    (hbase : lhs ≤ B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * a t) /
      ∑ t ∈ Finset.Icc 1 T, γ t) :
    lhs ≤ B * Real.sqrt D *
      (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
        ∑ t ∈ Finset.Icc 1 T, a t) := by
  let γmax := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, γ t * a t ≤ γmax * ∑ t ∈ Finset.Icc 1 T, a t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' γ ht) (ha_nn t)
  have hdiv : (∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t ≤
      (γmax / ∑ t ∈ Finset.Icc 1 T, γ t) * ∑ t ∈ Finset.Icc 1 T, a t := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum_le hγ_sum.le
  calc lhs ≤ B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t :=
        hbase
    _ = B * Real.sqrt D * ((∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t) := by
        ring
    _ ≤ B * Real.sqrt D * ((γmax / ∑ t ∈ Finset.Icc 1 T, γ t) * ∑ t ∈ Finset.Icc 1 T, a t) :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hB (Real.sqrt_nonneg D))

private lemma mul_ratio_mul_le {B D : ℝ} {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ}
    (hB : 0 ≤ B) (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t)
    (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t) {lhs S M : ℝ}
    (h1 : lhs ≤ B * Real.sqrt D *
      (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) * S))
    (h2 : S ≤ M) :
    lhs ≤ B * Real.sqrt D * (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ /
      ∑ t ∈ Finset.Icc 1 T, γ t) * M) := by
  have hγmax_nn : 0 ≤ (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ :=
    (hγ_nonneg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).trans
      (Finset.le_sup' γ (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
  have hpref_nn : 0 ≤ B * Real.sqrt D *
      ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) :=
    mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg D)) (div_nonneg hγmax_nn hγ_sum.le)
  calc lhs ≤ B * Real.sqrt D *
        (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) * S) :=
      h1
    _ = B * Real.sqrt D *
        ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) * S := by
      ring
    _ ≤ B * Real.sqrt D * ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ /
          ∑ t ∈ Finset.Icc 1 T, γ t) * M :=
      mul_le_mul_of_nonneg_left h2 hpref_nn
    _ = B * Real.sqrt D * (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ /
          ∑ t ∈ Finset.Icc 1 T, γ t) * M) := by
      ring

/-- **Lemma (`\label{lem_inf_gap_bd}`, part (i)):** for any sample-size schedule `Nseq` and
`1 ≤ T`,
`𝔼[V(xHat_T)] ≤ B * √D * max_{1 ≤ t ≤ T} (√(1 - q)) ^ (N_t)`. -/
theorem lem_inf_gap_bd_part1 {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ} {F : H → H} {B : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B) {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ}
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
    {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
    (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let x := fun t s ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    let q := β * (2 - β) / (c * M_g ^ 2)
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P ≤
      B * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) (fun t ↦ (Real.sqrt (1 - q)) ^ Nseq t)
    := by
  intro x q
  obtain ⟨x₀, hx₀⟩ := hSne
  exact weighted_sum_ratio_le_sup hT ((norm_nonneg (F x₀)).trans (hF x₀ hx₀)) hγ_nonneg hγ_sum
    (integral_infeasTerm_feasIter_le hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
      hMg_pos hbd ⟨x₀, hx₀⟩ hdiam hF hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq hω_meas
      hω_indep hc_pos hq_lt hc_reg)

/-- General weight-ratio infeasibility bound:
`𝔼[V(xHat_T)] ≤ B * √D * ((max_{1 ≤ t ≤ T} γ_t / ∑_{t=1}^T γ_t) * ∑_{t=1}^T (√(1 - q)) ^ (N_t))`.
-/
theorem lem_inf_gap_bd_of_sum_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ} {F : H → H} {B : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B) {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ}
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
    {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
    (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let x := fun t s ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    let q := β * (2 - β) / (c * M_g ^ 2)
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P ≤
      B * Real.sqrt D *
        (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
          ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nseq t)) := by
  intro x q
  obtain ⟨x₀, hx₀⟩ := hSne
  exact weighted_sum_ratio_le_max_sum hT ((norm_nonneg (F x₀)).trans (hF x₀ hx₀))
    (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) hγ_sum
    (integral_infeasTerm_feasIter_le hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
      hMg_pos hbd ⟨x₀, hx₀⟩ hdiam hF hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq hω_meas
      hω_indep hc_pos hq_lt hc_reg)

/-- **Lemma (`\label{lem_inf_gap_bd}`, part (ii)):** for `N_t = ⌈t ^ (1 / r)⌉` with `1 ≤ r`,
`𝔼[V(xHat_T)] ≤ B * √D * ((max γ_t / ∑ γ_t) * (2 ^ r * Γ(r + 1) / (log (1 / (1 - q))) ^ r))`. -/
theorem lem_inf_gap_bd_part2 {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ} {F : H → H} {B r : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hr : 1 ≤ r) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B) {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ}
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
    {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
    (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))),
        Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let x := fun t s ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P ≤
      B * Real.sqrt D *
        (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
          (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r)) := by
  intro Nseq q x
  obtain ⟨x₀, hx₀⟩ := hSne
  have hB : 0 ≤ B := (norm_nonneg (F x₀)).trans (hF x₀ hx₀)
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  exact mul_ratio_mul_le hT hB hγ_nonneg hγ_sum
    (lem_inf_gap_bd_of_sum_le hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
      hMg_pos hbd ⟨x₀, hx₀⟩ hdiam hF hT hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq hω_meas
      hω_indep hc_pos hq_lt hc_reg)
    (sum_sqrt_one_sub_pow_ceil_rpow_le hq₀ hq_lt hr T)

/-- Combined min-rate infeasibility bound (Section 5, lines 972–975) for the max-capped
sample-size schedule `N_t = max N ⌈t ^ (1 / r)⌉` (`1 ≤ r`). -/
theorem infeasTerm_max_schedule_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ} {F : H → H} {B r : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hr : 1 ≤ r) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B) (N : ℕ) {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ}
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
    {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
    (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (max N (Nat.ceil ((t : ℝ) ^ (1 / r)))), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (max N (Nat.ceil ((t : ℝ) ^ (1 / r)))),
        Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (max N (Nat.ceil ((t : ℝ) ^ (1 / r)))), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ max N (Nat.ceil ((t : ℝ) ^ (1 / r)))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let x := fun t s ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P ≤
      B * Real.sqrt D * min ((Real.sqrt (1 - q)) ^ N)
        (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
          (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r)) := by
  intro Nseq q x
  obtain ⟨x₀, hx₀⟩ := hSne
  have hB : 0 ≤ B := (norm_nonneg (F x₀)).trans (hF x₀ hx₀)
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_le : Real.sqrt (1 - q) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h1q_nn : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  rw [mul_min_of_nonneg _ _ (mul_nonneg hB (Real.sqrt_nonneg D))]
  refine le_min ?_ ?_
  · have hpart1 := lem_inf_gap_bd_part1 hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv
      hsel hMg_pos hbd ⟨x₀, hx₀⟩ hdiam hF hT hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq hω_meas
      hω_indep hc_pos hq_lt hc_reg
    have hsup_le : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ (Real.sqrt (1 - q)) ^ Nseq t) ≤ (Real.sqrt (1 - q)) ^ N :=
      Finset.sup'_le _ _ fun t _ ↦ pow_le_pow_of_le_one h1q_nn h1q_le (le_max_left _ _)
    exact hpart1.trans (mul_le_mul_of_nonneg_left hsup_le (mul_nonneg hB (Real.sqrt_nonneg D)))
  · have hsum_pow : ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ Nseq t ≤
        ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ Nat.ceil ((t : ℝ) ^ (1 / r)) :=
      Finset.sum_le_sum fun t _ ↦ pow_le_pow_of_le_one h1q_nn h1q_le (le_max_right _ _)
    exact mul_ratio_mul_le hT hB hγ_nonneg hγ_sum
      (lem_inf_gap_bd_of_sum_le hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
        hMg_pos hbd ⟨x₀, hx₀⟩ hdiam hF hT hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq hω_meas
        hω_indep hc_pos hq_lt hc_reg)
      (hsum_pow.trans (sum_sqrt_one_sub_pow_ceil_rpow_le hq₀ hq_lt hr T))

/-- Piecewise infeasibility gap bounds (Section 6 remark, lines 1381–1393) for the logarithmic
sample-size schedule `N_t = ⌈log_m (t + 1)⌉` (`1 < m`), covering `a > 1`, `a < 1`, and `a = 1`
where `a = log (1 / (1 - q)) / (2 * log m)`. -/
theorem infeasTerm_log_schedule_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ} {F : H → H} {B m : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hm : 1 < m) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hF : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B) {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ}
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    {mFilt : ℕ → MeasurableSpace Ω} (hmFilt : ∀ t ∈ Finset.Icc 1 T, mFilt t ≤ mΩ)
    {v : ℕ → Ω → H} (hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[mFilt t] (v t))
    (hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y) (ω : ℕ → ℕ → Ω → α)
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)),
        Indep (mα.comap (ω t i)) (feasFilt (mFilt t) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)
    let x : ℕ → Ω → H := fun t s ↦
      feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let a : ℝ := Real.log (1 / (1 - q)) / (2 * Real.log m)
    let ratio : ℝ := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ /
      ∑ t ∈ Finset.Icc 1 T, γ t
    let lhs : ℝ := ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ x t s))
      (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ x t s)) ∂P
    (lhs ≤ B * Real.sqrt D * (ratio * ∫ t in (0 : ℝ)..(T : ℝ), (t + 1) ^ (-a))) ∧
    (1 - m ^ (-2 : ℝ) < q →
      lhs ≤ B * Real.sqrt D * (ratio * ((1 - ((T : ℝ) + 1) ^ (-(a - 1))) / (a - 1))) ∧
      lhs ≤ B * Real.sqrt D * (ratio * (1 / (a - 1)))) ∧
    (q < 1 - m ^ (-2 : ℝ) →
      lhs ≤ B * Real.sqrt D * (ratio * ((((T : ℝ) + 1) ^ (1 - a) - 1) / (1 - a))) ∧
      lhs ≤ B * Real.sqrt D * (ratio * (((T : ℝ) + 1) ^ (1 - a) / (1 - a)))) ∧
    (q = 1 - m ^ (-2 : ℝ) →
      lhs ≤ B * Real.sqrt D * (ratio * Real.log ((T : ℝ) + 1))) := by
  intro Nseq x q a ratio lhs
  obtain ⟨x₀, hx₀⟩ := hSne
  have hB : 0 ≤ B := (norm_nonneg (F x₀)).trans (hF x₀ hx₀)
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hbase := lem_inf_gap_bd_of_sum_le hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
    hMg_pos hbd ⟨x₀, hx₀⟩ hdiam hF hT hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq hω_meas
    hω_indep hc_pos hq_lt hc_reg
  have hstep : ∀ {M : ℝ}, ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ Nseq t ≤ M →
      lhs ≤ B * Real.sqrt D * (ratio * M) := fun hM ↦
    mul_ratio_mul_le hT hB hγ_nonneg hγ_sum hbase hM
  obtain ⟨hInt, hGt, hLt, hEq⟩ := sum_sqrt_one_sub_pow_ceil_log_le hq₀ hq_lt hm T
  refine ⟨hstep hInt, fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ hstep (hEq hq)⟩
  · exact ⟨hstep (hGt hq).1, hstep ((hGt hq).1.trans (hGt hq).2)⟩
  · exact ⟨hstep (hLt hq).1, hstep ((hLt hq).1.trans (hLt hq).2)⟩

end CompleteGapBounds

end InfeasibilityGapBounds

end

end Papers.arxiv_2509_12613
