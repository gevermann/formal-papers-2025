module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Forsyth, Yuying Li, "Risk Measures
   for DC Pension Plan Decumulation", arXiv:2502.16364 (v1), https://arxiv.org/abs/2502.16364.
   Original paper copyright (c) 2025 the author(s) (with CRSP data-index notice copyright (c) 2024
   Center for Research in Security), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16364.Integrability

import Mathlib.Topology.Order.Compact

/-!
# Boundedness Above and Outer Threshold Attainment for `EW-ES`

This module establishes boundedness above of the auxiliary and outer `EW-ES` objectives together
with Lipschitz continuity, coercivity at `±∞`, and global threshold attainment for the outer
Rockafellar–Uryasev optimization problem of Peter A. Forsyth and Yuying Li, *Risk Measures for DC
Pension Plan Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Boundedness above**: pointwise Rockafellar–Uryasev upper bounds yielding `BddAbove` for the
   threshold slice of `ewEsAuxObjective`, the admissible-control image of `ewEsAuxObjective`, and
   the admissible-control image of `ewEsObjective` on `esParamDomain`.
2. **Lipschitz continuity and coercivity**: uniform Lipschitz bound on `ewEsOuterObjective` in the
   threshold variable `Wprime`, piecewise-linear upper envelopes, and `Tendsto ... atBot` limits
   at both `±∞` on `esParamDomain`.
3. **Outer attainment**: existence of a global maximizer solving `SolvesOuterVar` by compactness
   on a symmetric closed interval.

## Main declarations

* `Papers.arxiv_2502_16364.TwoFundMarket.bddAbove_range_ewEsAuxObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.bddAbove_image_ewEsAuxObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.bddAbove_image_ewEsObjective`
* `Papers.arxiv_2502_16364.TwoFundMarket.continuous_ewEsOuterObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.tendsto_ewEsOuterObjective_atBot`,
  `Papers.arxiv_2502_16364.TwoFundMarket.tendsto_ewEsOuterObjective_atTop`,
  `Papers.arxiv_2502_16364.TwoFundMarket.exists_solvesOuterVar`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  outer-supremum `EW-ES` formulation, auxiliary threshold optimization, and continuity and
  attainment of the outer threshold maximizer
  `\mathbb{W}^*`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Boundedness above and outer threshold attainment -/

private theorem rockafellar_term_le_self {α : ℝ} (hα : 0 < α) (w Wprime : ℝ) :
    Wprime + α⁻¹ * min (w - Wprime) 0 ≤ Wprime := by
  have hle : α⁻¹ * min (w - Wprime) 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.le) (min_le_right (w - Wprime) 0)
  linarith

private theorem rockafellar_term_le_linear {α : ℝ} (hα : 0 < α) (w Wprime : ℝ) :
    Wprime + α⁻¹ * min (w - Wprime) 0 ≤ (1 - α⁻¹) * Wprime + α⁻¹ * w := by
  linarith [mul_le_mul_of_nonneg_left (min_le_left (w - Wprime) 0) (inv_nonneg.mpr hα.le)]

private theorem rockafellar_term_le_inv_abs {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (w Wprime : ℝ) :
    Wprime + α⁻¹ * min (w - Wprime) 0 ≤ α⁻¹ * |w| := by
  have hinv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  rcases le_total Wprime 0 with hW | hW
  · exact (rockafellar_term_le_self hα0 w Wprime).trans
      (hW.trans (mul_nonneg (inv_nonneg.mpr hα0.le) (abs_nonneg w)))
  · calc Wprime + α⁻¹ * min (w - Wprime) 0
      _ ≤ (1 - α⁻¹) * Wprime + α⁻¹ * w := rockafellar_term_le_linear hα0 w Wprime
      _ ≤ α⁻¹ * |w| := by
          linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hinv1) hW,
            mul_le_mul_of_nonneg_left (le_abs_self w) (inv_nonneg.mpr hα0.le)]

private theorem rockafellar_integral_le_inv_abs
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (Wprime : ℝ) :
    Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P ≤
      α⁻¹ * ∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure := by
  have hls :
      Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - Wprime) 0) m.trajectoryMeasure := by
    simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ Wprime
  calc Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P
    _ = ∫ ω, (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0)
          ∂m.trajectoryMeasure := by
        rw [integral_add (integrable_const Wprime) (hls.const_mul α⁻¹), integral_const,
          probReal_univ, one_smul, integral_const_mul, ← m.linearShortfall_apply]
    _ ≤ ∫ ω, α⁻¹ * |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure :=
        integral_mono ((integrable_const Wprime).add (hls.const_mul α⁻¹))
          ((m.integrable_terminalWealth hP x₀).abs.const_mul α⁻¹)
          fun ω ↦ rockafellar_term_le_inv_abs hα0 hα1 _ Wprime
    _ = α⁻¹ * ∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure := integral_const_mul _ _

private theorem abs_min_sub_zero_le (a b : ℝ) : |min (a - b) 0| ≤ |a| + |b| := by
  have hmin : |min (a - b) 0| ≤ |a - b| := by
    rcases le_total (a - b) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
  exact hmin.trans (abs_sub a b)

/-- For `0 < α ≤ 1`, `0 ≤ κ`, and `P ∈ m.admissibleControls`, the threshold map
`Wprime ↦ m.ewEsAuxObjective x₀ ε α κ Wprime P` is bounded above on `ℝ`. -/
theorem TwoFundMarket.bddAbove_range_ewEsAuxObjective
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 ≤ κ) :
    BddAbove (Set.range fun Wprime : ℝ ↦ m.ewEsAuxObjective x₀ ε α κ Wprime P) := by
  refine ⟨m.expectedWithdrawals x₀ P +
      κ * (α⁻¹ * ∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure) +
      ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure, ?_⟩
  rintro _ ⟨Wprime, rfl⟩
  dsimp only
  rw [m.ewEsAuxObjective_eq hP]
  have hbound : κ * (Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P) ≤
      κ * (α⁻¹ * ∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure) :=
    mul_le_mul_of_nonneg_left (rockafellar_integral_le_inv_abs hP x₀ hα0 hα1 Wprime) hκ
  linarith

/-- For every threshold `Wprime`, the image `m.ewEsAuxObjective x₀ ε α κ Wprime ''
m.admissibleControls` is bounded above. -/
theorem TwoFundMarket.bddAbove_image_ewEsAuxObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) :
    BddAbove (m.ewEsAuxObjective x₀ ε α κ Wprime '' m.admissibleControls) := by
  obtain ⟨C, _, hC⟩ := m.exists_uniform_bound_integral_abs_terminalWealth x₀
  refine ⟨(m.steps : ℝ) * m.qMax + |κ| * (|Wprime| + |α⁻¹| * (C + |Wprime|)) + |ε| * C, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [m.ewEsAuxObjective_eq hP]
  have hew := (m.expectedWithdrawals_mem_Icc hP x₀).2
  have hw_abs : |∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm (m.terminalWealth P x₀)).trans ?_
    simp_rw [Real.norm_eq_abs]
    exact hC P hP
  have hls_int : Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - Wprime) 0)
      m.trajectoryMeasure := by
    simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ Wprime
  have hls_abs : |m.linearShortfall x₀ Wprime P| ≤ C + |Wprime| := by
    rw [m.linearShortfall_apply]
    calc |∫ ω, min (m.terminalWealth P x₀ ω - Wprime) 0 ∂m.trajectoryMeasure|
      _ ≤ ∫ ω, |min (m.terminalWealth P x₀ ω - Wprime) 0| ∂m.trajectoryMeasure := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ min (m.terminalWealth P x₀ ω - Wprime) 0)
      _ ≤ ∫ ω, (|m.terminalWealth P x₀ ω| + |Wprime|) ∂m.trajectoryMeasure :=
          integral_mono hls_int.abs
            ((m.integrable_terminalWealth hP x₀).abs.add (integrable_const |Wprime|))
            fun ω ↦ abs_min_sub_zero_le _ _
      _ = (∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure) + |Wprime| := by
          rw [integral_add (m.integrable_terminalWealth hP x₀).abs (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ ≤ C + |Wprime| := by linarith [hC P hP]
  have hterm1 : κ * (Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P) ≤
      |κ| * (|Wprime| + |α⁻¹| * (C + |Wprime|)) := by
    calc κ * (Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P)
      _ ≤ |κ| * |Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |κ| * (|Wprime| + |α⁻¹| * |m.linearShortfall x₀ Wprime P|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |κ| * (|Wprime| + |α⁻¹| * (C + |Wprime|)) := by gcongr
  have hterm2 : ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure ≤ |ε| * C := by
    calc ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure
      _ ≤ |ε| * |∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |ε| * C := by gcongr
  linarith

/-- For `(α, κ) ∈ esParamDomain`, the image `m.ewEsObjective x₀ ε α κ '' m.admissibleControls`
is bounded above. -/
theorem TwoFundMarket.bddAbove_image_ewEsObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain) :
    BddAbove (m.ewEsObjective x₀ ε α κ '' m.admissibleControls) := by
  rw [mem_esParamDomain_iff] at hακ
  obtain ⟨hα0, hα1, hκ⟩ : 0 < α ∧ α < 1 ∧ 0 < κ := hακ
  obtain ⟨C, _, hC⟩ := m.exists_uniform_bound_integral_abs_terminalWealth x₀
  refine ⟨(m.steps : ℝ) * m.qMax + κ * (α⁻¹ * C) + |ε| * C, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [m.ewEsObjective_apply]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Wprime, rfl⟩
  dsimp only
  rw [m.ewEsAuxObjective_eq hP]
  have hew := (m.expectedWithdrawals_mem_Icc hP x₀).2
  have hrock : Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P ≤ α⁻¹ * C :=
    (rockafellar_integral_le_inv_abs hP x₀ hα0 hα1.le Wprime).trans
      (mul_le_mul_of_nonneg_left (hC P hP) (inv_nonneg.mpr hα0.le))
  have hterm2 : ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure ≤ |ε| * C := by
    calc ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure
      _ ≤ |ε| * |∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |ε| * C := by
          gcongr
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm (m.terminalWealth P x₀)).trans ?_
          simp_rw [Real.norm_eq_abs]
          exact hC P hP
  nlinarith [mul_le_mul_of_nonneg_left hrock hκ.le]

private theorem abs_min_zero_sub_le (a b : ℝ) : |min a 0 - min b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · simp only [min_eq_left ha, min_eq_right hb, sub_zero]
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]; linarith
  · simp only [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg]
    rw [abs_of_nonpos hb, abs_of_nonneg (by linarith)]; linarith
  · simp [min_eq_right ha, min_eq_right hb]

private theorem abs_ewEsOuterObjective_sub_le
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ W₁ W₂ : ℝ) :
    |m.ewEsOuterObjective x₀ ε α κ W₁ - m.ewEsOuterObjective x₀ ε α κ W₂| ≤
      |κ| * (1 + |α⁻¹|) * |W₁ - W₂| := by
  have hstep : ∀ u v : ℝ,
      m.ewEsOuterObjective x₀ ε α κ u ≤
        m.ewEsOuterObjective x₀ ε α κ v + |κ| * (1 + |α⁻¹|) * |u - v| := by
    intro u v
    rw [m.ewEsOuterObjective_apply]
    refine csSup_le (m.admissibleControls_nonempty.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hu_int :
        Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - u) 0) m.trajectoryMeasure := by
      simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ u
    have hv_int :
        Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - v) 0) m.trajectoryMeasure := by
      simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ v
    have hls_sub : |m.linearShortfall x₀ u P - m.linearShortfall x₀ v P| ≤ |u - v| := by
      rw [m.linearShortfall_apply, m.linearShortfall_apply, ← integral_sub hu_int hv_int]
      calc |∫ ω, (min (m.terminalWealth P x₀ ω - u) 0 -
              min (m.terminalWealth P x₀ ω - v) 0) ∂m.trajectoryMeasure|
        _ ≤ ∫ ω, |min (m.terminalWealth P x₀ ω - u) 0 -
              min (m.terminalWealth P x₀ ω - v) 0| ∂m.trajectoryMeasure := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun ω ↦
                min (m.terminalWealth P x₀ ω - u) 0 - min (m.terminalWealth P x₀ ω - v) 0)
        _ ≤ ∫ _ω, |u - v| ∂m.trajectoryMeasure := by
            refine integral_mono (hu_int.sub hv_int).abs (integrable_const _) fun ω ↦ ?_
            calc |min (m.terminalWealth P x₀ ω - u) 0 - min (m.terminalWealth P x₀ ω - v) 0|
              _ ≤ |(m.terminalWealth P x₀ ω - u) - (m.terminalWealth P x₀ ω - v)| :=
                  abs_min_zero_sub_le _ _
              _ = |u - v| := by rw [← abs_neg]; ring_nf
        _ = |u - v| := by simp
    have hdiff : m.ewEsAuxObjective x₀ ε α κ u P - m.ewEsAuxObjective x₀ ε α κ v P ≤
        |κ| * (1 + |α⁻¹|) * |u - v| := by
      rw [m.ewEsAuxObjective_eq hP x₀ ε α κ u, m.ewEsAuxObjective_eq hP x₀ ε α κ v]
      calc (m.expectedWithdrawals x₀ P + κ * (u + α⁻¹ * m.linearShortfall x₀ u P) +
              ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure) -
            (m.expectedWithdrawals x₀ P + κ * (v + α⁻¹ * m.linearShortfall x₀ v P) +
              ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure)
        _ = κ * ((u - v) + α⁻¹ * (m.linearShortfall x₀ u P - m.linearShortfall x₀ v P)) := by
            ring
        _ ≤ |κ| * |(u - v) + α⁻¹ * (m.linearShortfall x₀ u P - m.linearShortfall x₀ v P)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |κ| * (|u - v| + |α⁻¹| * |m.linearShortfall x₀ u P - m.linearShortfall x₀ v P|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |κ| * (|u - v| + |α⁻¹| * |u - v|) := by gcongr
        _ = |κ| * (1 + |α⁻¹|) * |u - v| := by ring
    have hv_le : m.ewEsAuxObjective x₀ ε α κ v P ≤ m.ewEsOuterObjective x₀ ε α κ v := by
      rw [m.ewEsOuterObjective_apply]
      exact le_csSup (m.bddAbove_image_ewEsAuxObjective x₀ ε α κ v) ⟨P, hP, rfl⟩
    linarith
  rw [abs_le]
  refine ⟨?_, by linarith [hstep W₁ W₂]⟩
  have h2 := hstep W₂ W₁
  rw [abs_sub_comm W₂ W₁] at h2
  linarith

/-- The outer threshold value function `Wprime ↦ m.ewEsOuterObjective x₀ ε α κ Wprime` is
continuous on `ℝ`. -/
theorem TwoFundMarket.continuous_ewEsOuterObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) :
    Continuous (m.ewEsOuterObjective x₀ ε α κ) := by
  let L := |κ| * (1 + |α⁻¹|)
  have hL : 0 ≤ L := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun W₁ W₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]
  exact abs_ewEsOuterObjective_sub_le m x₀ ε α κ W₁ W₂

private theorem ewEsOuterObjective_linear_upper_bounds
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain) :
    ∃ B₀ C : ℝ, 0 ≤ C ∧
      (∀ Wprime : ℝ, m.ewEsOuterObjective x₀ ε α κ Wprime ≤ B₀ + κ * Wprime) ∧
      (∀ Wprime : ℝ,
        m.ewEsOuterObjective x₀ ε α κ Wprime ≤
          (B₀ + κ * α⁻¹ * C) + κ * (1 - α⁻¹) * Wprime) := by
  rw [mem_esParamDomain_iff] at hακ
  obtain ⟨hα0, _, hκ⟩ : 0 < α ∧ α < 1 ∧ 0 < κ := hακ
  obtain ⟨C, hC0, hC⟩ := m.exists_uniform_bound_integral_abs_terminalWealth x₀
  have hterm2_le : ∀ P ∈ m.admissibleControls,
      ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure ≤ |ε| * C := by
    intro P hP
    calc ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure
      _ ≤ |ε| * |∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |ε| * C := by
          gcongr
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm (m.terminalWealth P x₀)).trans ?_
          simp_rw [Real.norm_eq_abs]
          exact hC P hP
  refine ⟨(m.steps : ℝ) * m.qMax + |ε| * C, C, hC0, fun Wprime ↦ ?_, fun Wprime ↦ ?_⟩
  · rw [m.ewEsOuterObjective_apply]
    refine csSup_le (m.admissibleControls_nonempty.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [m.ewEsAuxObjective_eq hP]
    have hls_nonpos : m.linearShortfall x₀ Wprime P ≤ 0 := by
      rw [m.linearShortfall_apply]; exact integral_nonpos fun ω ↦ min_le_right _ _
    have hrock : Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P ≤ Wprime := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα0.le) hls_nonpos]
    nlinarith [(m.expectedWithdrawals_mem_Icc hP x₀).2, hterm2_le P hP,
      mul_le_mul_of_nonneg_left hrock hκ.le]
  · rw [m.ewEsOuterObjective_apply]
    refine csSup_le (m.admissibleControls_nonempty.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [m.ewEsAuxObjective_eq hP]
    have hls : Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - Wprime) 0)
        m.trajectoryMeasure := by
      simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ Wprime
    have hrock : Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P ≤ (1 - α⁻¹) * Wprime + α⁻¹ * C := by
      calc Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P
        _ = ∫ ω, (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0)
              ∂m.trajectoryMeasure := by
            rw [integral_add (integrable_const Wprime) (hls.const_mul α⁻¹), integral_const,
              probReal_univ, one_smul, integral_const_mul, ← m.linearShortfall_apply]
        _ ≤ ∫ ω, ((1 - α⁻¹) * Wprime + α⁻¹ * |m.terminalWealth P x₀ ω|)
              ∂m.trajectoryMeasure := by
            have hleft := (integrable_const Wprime).add (hls.const_mul α⁻¹)
            have hright := (integrable_const ((1 - α⁻¹) * Wprime)).add
              ((m.integrable_terminalWealth hP x₀).abs.const_mul α⁻¹)
            refine integral_mono hleft hright fun ω ↦
              (rockafellar_term_le_linear hα0 _ Wprime).trans ?_
            linarith [mul_le_mul_of_nonneg_left (le_abs_self (m.terminalWealth P x₀ ω))
              (inv_nonneg.mpr hα0.le)]
        _ = (1 - α⁻¹) * Wprime + α⁻¹ * ∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure := by
            rw [integral_add (integrable_const _)
              ((m.integrable_terminalWealth hP x₀).abs.const_mul α⁻¹),
              integral_const, probReal_univ, one_smul, integral_const_mul]
        _ ≤ (1 - α⁻¹) * Wprime + α⁻¹ * C := by
            linarith [mul_le_mul_of_nonneg_left (hC P hP) (inv_nonneg.mpr hα0.le)]
    nlinarith [(m.expectedWithdrawals_mem_Icc hP x₀).2, hterm2_le P hP,
      mul_le_mul_of_nonneg_left hrock hκ.le]

/-- For `(α, κ) ∈ esParamDomain`, `m.ewEsOuterObjective x₀ ε α κ Wprime → -∞` as
`Wprime → -∞`. -/
theorem TwoFundMarket.tendsto_ewEsOuterObjective_atBot
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain) :
    Filter.Tendsto (m.ewEsOuterObjective x₀ ε α κ) Filter.atBot Filter.atBot := by
  obtain ⟨B₀, _, _, hneg, _⟩ := ewEsOuterObjective_linear_upper_bounds m x₀ ε hακ
  rw [mem_esParamDomain_iff] at hακ
  obtain ⟨_, _, hκ⟩ : 0 < α ∧ α < 1 ∧ 0 < κ := hακ
  refine Filter.tendsto_atBot.mpr fun b ↦
    Filter.eventually_atBot.mpr ⟨(b - B₀) / κ, fun W hW ↦ ?_⟩
  have h1 : κ * W ≤ b - B₀ := by
    have := (le_div_iff₀ hκ).mp hW
    linarith
  linarith [hneg W]

/-- For `(α, κ) ∈ esParamDomain`, `m.ewEsOuterObjective x₀ ε α κ Wprime → -∞` as
`Wprime → +∞`. -/
theorem TwoFundMarket.tendsto_ewEsOuterObjective_atTop
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain) :
    Filter.Tendsto (m.ewEsOuterObjective x₀ ε α κ) Filter.atTop Filter.atBot := by
  obtain ⟨B₀, C, _, _, hpos⟩ := ewEsOuterObjective_linear_upper_bounds m x₀ ε hακ
  rw [mem_esParamDomain_iff] at hακ
  obtain ⟨hα0, hα1, hκ⟩ : 0 < α ∧ α < 1 ∧ 0 < κ := hακ
  let c := κ * (α⁻¹ - 1)
  have hc : 0 < c := mul_pos hκ (sub_pos.mpr ((one_lt_inv₀ hα0).mpr hα1))
  refine Filter.tendsto_atBot.mpr fun b ↦
    Filter.eventually_atTop.mpr ⟨(B₀ + κ * α⁻¹ * C - b) / c, fun W hW ↦ ?_⟩
  have h1 : B₀ + κ * α⁻¹ * C - b ≤ W * c := (div_le_iff₀ hc).mp hW
  have heq : (B₀ + κ * α⁻¹ * C) + κ * (1 - α⁻¹) * W = (B₀ + κ * α⁻¹ * C) - W * c := by
    dsimp [c]; ring
  linarith [hpos W, heq]

/-- For `(α, κ) ∈ esParamDomain`, the outer threshold value function `ewEsOuterObjective` attains
its global maximum on `ℝ`. -/
theorem TwoFundMarket.exists_solvesOuterVar
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain) :
    ∃ Wstar : ℝ, m.SolvesOuterVar x₀ ε α κ Wstar := by
  obtain ⟨B₀, C, _, hneg, hpos⟩ := ewEsOuterObjective_linear_upper_bounds m x₀ ε hακ
  rw [mem_esParamDomain_iff] at hακ
  obtain ⟨hα0, hα1, hκ⟩ : 0 < α ∧ α < 1 ∧ 0 < κ := hακ
  let f := m.ewEsOuterObjective x₀ ε α κ
  let c := κ * (α⁻¹ - 1)
  have hc : 0 < c := mul_pos hκ (sub_pos.mpr ((one_lt_inv₀ hα0).mpr hα1))
  let R := max 0 (max ((B₀ - f 0) / κ) ((B₀ + κ * α⁻¹ * C - f 0) / c))
  have hR0 : 0 ≤ R := le_max_left _ _
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR0⟩
  obtain ⟨Wstar, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩
    (m.continuous_ewEsOuterObjective x₀ ε α κ).continuousOn
  have hf0 : f 0 ≤ f Wstar := hmax h0_mem
  refine ⟨Wstar, ?_⟩
  rw [m.solvesOuterVar_iff, isMaxOn_iff]
  intro Wprime _
  by_cases hmem : Wprime ∈ Set.Icc (-R) R
  · exact hmax hmem
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · have hκR : B₀ - f 0 ≤ R * κ :=
        (div_le_iff₀ hκ).mp ((le_max_left _ _).trans (le_max_right _ _))
      have hκW : κ * Wprime < -(R * κ) := by nlinarith
      dsimp only [f] at hf0 hκR
      linarith [hneg Wprime]
    · have hcR : B₀ + κ * α⁻¹ * C - f 0 ≤ R * c :=
        (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_max_right _ _))
      have hcW : R * c < Wprime * c := mul_lt_mul_of_pos_right hgt hc
      have heq : (B₀ + κ * α⁻¹ * C) + κ * (1 - α⁻¹) * Wprime =
          (B₀ + κ * α⁻¹ * C) - Wprime * c := by dsimp [c]; ring
      dsimp only [f] at hf0 hcR
      linarith [hpos Wprime, heq]

end Papers.arxiv_2502_16364
