module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangular Demand Queuing Geometry and Integrated Delay Identities

Formalization of the Section 3.5 triangular demand queuing geometry on $[0, 2] \cup [2, 5]$,
virtual-queue trajectory, peak queue location, dissipation slack, integrated queuing delay, and
cumulative arrival normalizations (Hammerl, Seshadri, Rasmussen, and Nielsen, `arXiv:2505.08059`),
proved under standard Lean axioms.

## Main declarations

- Queuing geometry definitions and I-880N benchmark parameters:
  `Papers.arxiv_2505_08059.triQueueAlpha`, `Papers.arxiv_2505_08059.triQueueBeta`,
  `Papers.arxiv_2505_08059.triQueuePeakExcess`, `Papers.arxiv_2505_08059.triQueueOnset`,
  `Papers.arxiv_2505_08059.triArrivalRate`, `Papers.arxiv_2505_08059.triCumArrivals`,
  `Papers.arxiv_2505_08059.triMaxQueueLen`, `Papers.arxiv_2505_08059.triQueueAtTwo`,
  `Papers.arxiv_2505_08059.triVirtualQueue`,
  `Papers.arxiv_2505_08059.triDissipationSlackTrue`,
  `Papers.arxiv_2505_08059.triDissipationSlackPrinted`,
  `Papers.arxiv_2505_08059.triQueueDelayTrue`,
  `Papers.arxiv_2505_08059.triQueueDelayPrinted`,
  `Papers.arxiv_2505_08059.triAvgTravelTime`,
  `Papers.arxiv_2505_08059.triAvgTravelTimeFour`,
  `Papers.arxiv_2505_08059.triAvgTravelTimePrintedDenom`.
- Arrivals, virtual queue, dissipation, and delay identities:
  `Papers.arxiv_2505_08059.continuous_triArrivalRate`,
  `Papers.arxiv_2505_08059.integral_triArrivalRate_eq_triCumArrivals`,
  `Papers.arxiv_2505_08059.triCumArrivals_four_eq`,
  `Papers.arxiv_2505_08059.triCumArrivals_five_eq`,
  `Papers.arxiv_2505_08059.integral_triArrivalRateFourHour_four_eq`,
  `Papers.arxiv_2505_08059.not_triCumArrivals_four_eq_printed`,
  `Papers.arxiv_2505_08059.triVirtualQueue_onset_to_two`,
  `Papers.arxiv_2505_08059.triVirtualQueue_two_add_eq_complete_square`,
  `Papers.arxiv_2505_08059.triVirtualQueue_peak_eq_triMaxQueueLen`,
  `Papers.arxiv_2505_08059.triVirtualQueue_dissipationTrue_eq_zero`,
  `Papers.arxiv_2505_08059.triDissipationSlackPrinted_lt_true`,
  `Papers.arxiv_2505_08059.triVirtualQueue_dissipationPrinted_pos`,
  `Papers.arxiv_2505_08059.integral_triVirtualQueue_eq_triQueueDelayTrue`,
  `Papers.arxiv_2505_08059.triQueueDelayTrue_lt_triQueueDelayPrinted`,
  `Papers.arxiv_2505_08059.triDissipationSlackTrue_le_three_iff`,
  `Papers.arxiv_2505_08059.not_triQueue_dissipated_by_five_of_le_10152`,
  `Papers.arxiv_2505_08059.triAvgTravelTime_lt_four_lt_printedDenom`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2505_08059

section TriangularQueueDefinitions

/-- Upstream rising slope $\alpha(q_p) = (q_p - a) / 2$ on $[0, 2]$. -/
def triQueueAlpha (a qp : ℝ) : ℝ := (qp - a) / 2
lemma triQueueAlpha_def (a qp : ℝ) : triQueueAlpha a qp = (qp - a) / 2 := rfl
@[simp, grind =] lemma triQueueAlpha_apply (a qp : ℝ) : triQueueAlpha a qp = (qp - a) / 2 := rfl

/-- Upstream falling slope $\beta(q_p) = (q_p - b) / 3$ on $[2, 5]$. -/
def triQueueBeta (b qp : ℝ) : ℝ := (qp - b) / 3
lemma triQueueBeta_def (b qp : ℝ) : triQueueBeta b qp = (qp - b) / 3 := rfl
@[simp, grind =] lemma triQueueBeta_apply (b qp : ℝ) : triQueueBeta b qp = (qp - b) / 3 := rfl

/-- Peak excess inflow $H(q_p) = q_p - C$ above bottleneck capacity $C$. -/
def triQueuePeakExcess (C qp : ℝ) : ℝ := qp - C
lemma triQueuePeakExcess_def (C qp : ℝ) : triQueuePeakExcess C qp = qp - C := rfl
@[simp, grind =] lemma triQueuePeakExcess_apply (C qp : ℝ) :
    triQueuePeakExcess C qp = qp - C := rfl

/-- Queue onset time $t_0 = (C - a) / \alpha(q_p)$. -/
def triQueueOnset (a C qp : ℝ) : ℝ := (C - a) / triQueueAlpha a qp
lemma triQueueOnset_def (a C qp : ℝ) : triQueueOnset a C qp = (C - a) / triQueueAlpha a qp := rfl
@[simp, grind =] lemma triQueueOnset_apply (a C qp : ℝ) :
    triQueueOnset a C qp = (C - a) / triQueueAlpha a qp := rfl

/-- Piecewise-linear triangular arrival flow profile $q(0, t)$ on $[0, 2] \cup [2, 5]$. -/
def triArrivalRate (a b qp t : ℝ) : ℝ :=
  if t ≤ 2 then a + triQueueAlpha a qp * t else qp - triQueueBeta b qp * (t - 2)
lemma triArrivalRate_def (a b qp t : ℝ) : triArrivalRate a b qp t =
    if t ≤ 2 then a + triQueueAlpha a qp * t else qp - triQueueBeta b qp * (t - 2) := rfl
@[simp, grind =] lemma triArrivalRate_apply (a b qp t : ℝ) : triArrivalRate a b qp t =
    if t ≤ 2 then a + triQueueAlpha a qp * t else qp - triQueueBeta b qp * (t - 2) := rfl

/-- Cumulative arrivals $A(t) = \int_0^t q(0, \tau)\,d\tau$ for the $[0, 2] \cup [2, 5]$ profile. -/
def triCumArrivals (a b qp t : ℝ) : ℝ :=
  if t ≤ 2 then a * t + (triQueueAlpha a qp / 2) * t ^ 2
  else a * 2 + (triQueueAlpha a qp / 2) * 2 ^ 2 + qp * (t - 2) -
    (triQueueBeta b qp / 2) * (t - 2) ^ 2
lemma triCumArrivals_def (a b qp t : ℝ) : triCumArrivals a b qp t =
    if t ≤ 2 then a * t + (triQueueAlpha a qp / 2) * t ^ 2
    else a * 2 + (triQueueAlpha a qp / 2) * 2 ^ 2 + qp * (t - 2) -
      (triQueueBeta b qp / 2) * (t - 2) ^ 2 := rfl
@[simp, grind =] lemma triCumArrivals_apply (a b qp t : ℝ) : triCumArrivals a b qp t =
    if t ≤ 2 then a * t + (triQueueAlpha a qp / 2) * t ^ 2
    else a * 2 + (triQueueAlpha a qp / 2) * 2 ^ 2 + qp * (t - 2) -
      (triQueueBeta b qp / 2) * (t - 2) ^ 2 := rfl

/-- Maximum virtual queue length $L_2 = \frac{H^2}{2}\left(\frac{1}{\alpha} +
\frac{1}{\beta}\right)$. -/
def triMaxQueueLen (a b C qp : ℝ) : ℝ :=
  (triQueuePeakExcess C qp ^ 2 / 2) * (1 / triQueueAlpha a qp + 1 / triQueueBeta b qp)
lemma triMaxQueueLen_def (a b C qp : ℝ) : triMaxQueueLen a b C qp =
    (triQueuePeakExcess C qp ^ 2 / 2) * (1 / triQueueAlpha a qp + 1 / triQueueBeta b qp) := rfl
@[simp, grind =] lemma triMaxQueueLen_apply (a b C qp : ℝ) : triMaxQueueLen a b C qp =
    (triQueuePeakExcess C qp ^ 2 / 2) * (1 / triQueueAlpha a qp + 1 / triQueueBeta b qp) := rfl

/-- Virtual queue length at peak demand $t = 2$, $Q(2) = H^2 / (2\alpha)$. -/
def triQueueAtTwo (a C qp : ℝ) : ℝ := triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp)
lemma triQueueAtTwo_def (a C qp : ℝ) :
    triQueueAtTwo a C qp = triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp) := rfl
@[simp, grind =] lemma triQueueAtTwo_apply (a C qp : ℝ) :
    triQueueAtTwo a C qp = triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp) := rfl

/-- Virtual point-queue length $Q(t) = A(t) - (C (t - t_0) + A(t_0))$. -/
def triVirtualQueue (a b C qp t : ℝ) : ℝ :=
  triCumArrivals a b qp t -
    (C * (t - triQueueOnset a C qp) + triCumArrivals a b qp (triQueueOnset a C qp))
lemma triVirtualQueue_def (a b C qp t : ℝ) : triVirtualQueue a b C qp t =
    triCumArrivals a b qp t -
      (C * (t - triQueueOnset a C qp) + triCumArrivals a b qp (triQueueOnset a C qp)) := rfl
@[simp, grind =] lemma triVirtualQueue_apply (a b C qp t : ℝ) : triVirtualQueue a b C qp t =
    triCumArrivals a b qp t -
      (C * (t - triQueueOnset a C qp) + triCumArrivals a b qp (triQueueOnset a C qp)) := rfl

/-- Exact post-peak dissipation slack $s_1 = t_1 - 2 = H/\beta + \sqrt{2 L_2 / \beta}$. -/
def triDissipationSlackTrue (a b C qp : ℝ) : ℝ :=
  triQueuePeakExcess C qp / triQueueBeta b qp +
    Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp)
lemma triDissipationSlackTrue_def (a b C qp : ℝ) : triDissipationSlackTrue a b C qp =
    triQueuePeakExcess C qp / triQueueBeta b qp +
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) := rfl
@[simp, grind =] lemma triDissipationSlackTrue_apply (a b C qp : ℝ) :
    triDissipationSlackTrue a b C qp = triQueuePeakExcess C qp / triQueueBeta b qp +
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) := rfl

/-- Printed post-peak dissipation slack $2\sqrt{L_2 / (q_p - b)}$ from the source text. -/
def triDissipationSlackPrinted (a b C qp : ℝ) : ℝ :=
  2 * Real.sqrt (triMaxQueueLen a b C qp / (qp - b))
lemma triDissipationSlackPrinted_def (a b C qp : ℝ) :
    triDissipationSlackPrinted a b C qp = 2 * Real.sqrt (triMaxQueueLen a b C qp / (qp - b)) := rfl
@[simp, grind =] lemma triDissipationSlackPrinted_apply (a b C qp : ℝ) :
    triDissipationSlackPrinted a b C qp = 2 * Real.sqrt (triMaxQueueLen a b C qp / (qp - b)) := rfl

/-- Exact integrated queuing delay polynomial in $s = t_1 - 2$. -/
def triQueueDelayTrue (a b C qp s : ℝ) : ℝ :=
  (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 + triQueueAtTwo a C qp * s +
    (triQueuePeakExcess C qp / 2) * s ^ 2 - (triQueueBeta b qp / 6) * s ^ 3
lemma triQueueDelayTrue_def (a b C qp s : ℝ) : triQueueDelayTrue a b C qp s =
    (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 + triQueueAtTwo a C qp * s +
      (triQueuePeakExcess C qp / 2) * s ^ 2 - (triQueueBeta b qp / 6) * s ^ 3 := rfl
@[simp, grind =] lemma triQueueDelayTrue_apply (a b C qp s : ℝ) : triQueueDelayTrue a b C qp s =
    (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 + triQueueAtTwo a C qp * s +
      (triQueuePeakExcess C qp / 2) * s ^ 2 - (triQueueBeta b qp / 6) * s ^ 3 := rfl

/-- Printed delay polynomial replacing $Q(2)$ by $L_2$ in the linear term in $s$. -/
def triQueueDelayPrinted (a b C qp s : ℝ) : ℝ :=
  (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 + triMaxQueueLen a b C qp * s +
    (triQueuePeakExcess C qp / 2) * s ^ 2 - (triQueueBeta b qp / 6) * s ^ 3
lemma triQueueDelayPrinted_def (a b C qp s : ℝ) : triQueueDelayPrinted a b C qp s =
    (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 + triMaxQueueLen a b C qp * s +
      (triQueuePeakExcess C qp / 2) * s ^ 2 - (triQueueBeta b qp / 6) * s ^ 3 := rfl
@[simp, grind =] lemma triQueueDelayPrinted_apply (a b C qp s : ℝ) :
    triQueueDelayPrinted a b C qp s = (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 +
      triMaxQueueLen a b C qp * s + (triQueuePeakExcess C qp / 2) * s ^ 2 -
      (triQueueBeta b qp / 6) * s ^ 3 := rfl

/-- Average travel time (minutes) normalized by 5-hour cumulative arrivals $A(5)$. -/
def triAvgTravelTime (a b C qp : ℝ) : ℝ :=
  if qp ≤ C then 5
  else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
    triCumArrivals a b qp 5
lemma triAvgTravelTime_def (a b C qp : ℝ) : triAvgTravelTime a b C qp =
    if qp ≤ C then 5
    else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
      triCumArrivals a b qp 5 := rfl
@[simp, grind =] lemma triAvgTravelTime_apply (a b C qp : ℝ) : triAvgTravelTime a b C qp =
    if qp ≤ C then 5
    else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
      triCumArrivals a b qp 5 := rfl

/-- Symmetric 4-hour triangular arrival profile on $[0, 2] \cup [2, 4]$ with endpoint $b$. -/
def triArrivalRateFourHour (a b qp t : ℝ) : ℝ :=
  if t ≤ 2 then a + ((qp - a) / 2) * t else qp - ((qp - b) / 2) * (t - 2)
lemma triArrivalRateFourHour_def (a b qp t : ℝ) : triArrivalRateFourHour a b qp t =
    if t ≤ 2 then a + ((qp - a) / 2) * t else qp - ((qp - b) / 2) * (t - 2) := rfl
@[simp, grind =] lemma triArrivalRateFourHour_apply (a b qp t : ℝ) :
    triArrivalRateFourHour a b qp t =
      if t ≤ 2 then a + ((qp - a) / 2) * t else qp - ((qp - b) / 2) * (t - 2) := rfl

/-- Average travel time normalized by $A(4)$ of the $[0, 2] \cup [2, 5]$ profile. -/
def triAvgTravelTimeFour (a b C qp : ℝ) : ℝ :=
  if qp ≤ C then 5
  else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
    triCumArrivals a b qp 4
lemma triAvgTravelTimeFour_def (a b C qp : ℝ) : triAvgTravelTimeFour a b C qp =
    if qp ≤ C then 5
    else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
      triCumArrivals a b qp 4 := rfl
@[simp, grind =] lemma triAvgTravelTimeFour_apply (a b C qp : ℝ) : triAvgTravelTimeFour a b C qp =
    if qp ≤ C then 5
    else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
      triCumArrivals a b qp 4 := rfl

/-- Average travel time normalized by the printed 4-hour denominator $2 q_p + a + b$. -/
def triAvgTravelTimePrintedDenom (a b C qp : ℝ) : ℝ :=
  if qp ≤ C then 5
  else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) / (2 * qp + a + b)
lemma triAvgTravelTimePrintedDenom_def (a b C qp : ℝ) : triAvgTravelTimePrintedDenom a b C qp =
    if qp ≤ C then 5
    else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
      (2 * qp + a + b) := rfl
@[simp, grind =] lemma triAvgTravelTimePrintedDenom_apply (a b C qp : ℝ) :
    triAvgTravelTimePrintedDenom a b C qp =
      if qp ≤ C then 5
      else 5 + 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) /
        (2 * qp + a + b) := rfl

/-- Calibrated initial upstream inflow $a = 5571.84$ veh/h on I-880N. -/
def i880InflowStart : ℝ := 5571.84
lemma i880InflowStart_def : i880InflowStart = 5571.84 := rfl
@[simp, grind =] lemma i880InflowStart_apply : i880InflowStart = 5571.84 := rfl

/-- Calibrated terminal upstream inflow $b = 4606.96$ veh/h on I-880N. -/
def i880InflowEnd : ℝ := 4606.96
lemma i880InflowEnd_def : i880InflowEnd = 4606.96 := rfl
@[simp, grind =] lemma i880InflowEnd_apply : i880InflowEnd = 4606.96 := rfl

/-- Calibrated bottleneck capacity $C = 6240$ veh/h on I-880N. -/
def i880BottleneckCap : ℝ := 6240
lemma i880BottleneckCap_def : i880BottleneckCap = 6240 := rfl
@[simp, grind =] lemma i880BottleneckCap_apply : i880BottleneckCap = 6240 := rfl

/-- Mean peak upstream inflow $\mu = 6620$ veh/h on I-880N. -/
def i880PeakMean : ℝ := 6620
lemma i880PeakMean_def : i880PeakMean = 6620 := rfl
@[simp, grind =] lemma i880PeakMean_apply : i880PeakMean = 6620 := rfl

end TriangularQueueDefinitions

section TriangularQueueGeometry

private lemma hasDerivAt_piecewiseQuad {a qp c₂ : ℝ} (s₁ s₂ : ℝ)
    (F : ℝ → ℝ)
    (hF1 : ∀ u, u ≤ 2 → F u = a * u + (s₁ / 2) * u ^ 2)
    (hF2 : ∀ u, 2 ≤ u → F u = c₂ + qp * (u - 2) - (s₂ / 2) * (u - 2) ^ 2)
    (hjoin : a + s₁ * 2 = qp) (t : ℝ) :
    HasDerivAt F (if t ≤ 2 then a + s₁ * t else qp - s₂ * (t - 2)) t := by
  let f₁ : ℝ → ℝ := fun u ↦ a * u + (s₁ / 2) * u ^ 2
  let f₂ : ℝ → ℝ := fun u ↦ c₂ + qp * (u - 2) - (s₂ / 2) * (u - 2) ^ 2
  have hf₁ : ∀ u, HasDerivAt f₁ (a + s₁ * u) u := fun u ↦ by
    convert (hasDerivAt_id' u |>.const_mul a).add
      ((hasDerivAt_pow 2 u).const_mul (s₁ / 2)) using 1; norm_num; ring
  have hf₂ : ∀ u, HasDerivAt f₂ (qp - s₂ * (u - 2)) u := fun u ↦ by
    have hu := (hasDerivAt_id' u).sub_const 2
    convert ((hasDerivAt_const u c₂).add (hu.const_mul qp)).sub
      ((hu.pow 2).const_mul (s₂ / 2)) using 1; norm_num; ring
  rcases lt_trichotomy t 2 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hf₁ t).congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hlt) fun u hu ↦
      hF1 u hu.le)
  · rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt F (a + s₁ * 2) (Set.Iic 2) 2 :=
      (hf₁ 2).hasDerivWithinAt.congr (fun u hu ↦ hF1 u hu) (hF1 2 le_rfl)
    have hr : HasDerivWithinAt F (a + s₁ * 2) (Set.Ici 2) 2 := by
      rw [show a + s₁ * 2 = qp - s₂ * (2 - 2) by linarith]
      exact (hf₂ 2).hasDerivWithinAt.congr (fun u hu ↦ hF2 u hu) (hF2 2 le_rfl)
    have hu := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [ite_eq_right (not_le.mpr hgt)]
    exact (hf₂ t).congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun u hu ↦
      hF2 u hu.le)

/-- Continuity of the piecewise-linear triangular arrival rate `triArrivalRate a b qp`. -/
theorem continuous_triArrivalRate (a b qp : ℝ) : Continuous (triArrivalRate a b qp) := by
  unfold triArrivalRate
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
  rw [ht, triQueueAlpha_def]; ring

private lemma hasDerivAt_triCumArrivals (a b qp t : ℝ) :
    HasDerivAt (triCumArrivals a b qp) (triArrivalRate a b qp t) t := by
  rw [triArrivalRate_def]
  refine hasDerivAt_piecewiseQuad (c₂ := a * 2 + (triQueueAlpha a qp / 2) * 2 ^ 2) _ _ _
    (fun u hu ↦ by rw [triCumArrivals_def, ite_eq_left hu])
    (fun u hu ↦ ?_) (by rw [triQueueAlpha_def]; ring) t
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [triCumArrivals_def, ite_eq_left le_rfl]; ring
  · rw [triCumArrivals_def, ite_eq_right (not_le.mpr hlt)]

/-- Exact integral identity $\int_0^t q(0, \tau)\,d\tau = A(t)$ for `triArrivalRate`. -/
theorem integral_triArrivalRate_eq_triCumArrivals (a b qp t : ℝ) :
    ∫ τ in (0 : ℝ)..t, triArrivalRate a b qp τ = triCumArrivals a b qp t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_triCumArrivals a b qp u)
    ((continuous_triArrivalRate a b qp).intervalIntegrable 0 t)
  have h0 : triCumArrivals a b qp 0 = 0 := by
    rw [triCumArrivals_def, ite_eq_left (by norm_num)]; ring
  rw [hftc, h0, sub_zero]

/-- Exact 4-hour cumulative arrivals $A(4) = \frac{7}{3} q_p + a + \frac{2}{3} b$. -/
theorem triCumArrivals_four_eq (a b qp : ℝ) :
    triCumArrivals a b qp 4 = (7 / 3 : ℝ) * qp + a + (2 / 3 : ℝ) * b := by
  rw [triCumArrivals_def, ite_eq_right (by norm_num), triQueueAlpha_def, triQueueBeta_def]; ring

/-- Exact 5-hour cumulative arrivals $A(5) = a + \frac{5}{2} q_p + \frac{3}{2} b$. -/
theorem triCumArrivals_five_eq (a b qp : ℝ) :
    triCumArrivals a b qp 5 = a + (5 / 2 : ℝ) * qp + (3 / 2 : ℝ) * b := by
  rw [triCumArrivals_def, ite_eq_right (by norm_num), triQueueAlpha_def, triQueueBeta_def]; ring

/-- The printed denominator $2 q_p + a + b$ equals the 4-hour integral of the symmetric
$[0, 2] \cup [2, 4]$ triangular arrival profile `triArrivalRateFourHour`. -/
theorem integral_triArrivalRateFourHour_four_eq (a b qp : ℝ) :
    ∫ τ in (0 : ℝ)..4, triArrivalRateFourHour a b qp τ = 2 * qp + a + b := by
  have hcont : Continuous (triArrivalRateFourHour a b qp) := by
    unfold triArrivalRateFourHour
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
      rw [ht]; ring
  let F : ℝ → ℝ := fun t ↦
    if t ≤ 2 then a * t + ((qp - a) / 2 / 2) * t ^ 2
    else a * 2 + ((qp - a) / 2 / 2) * 2 ^ 2 + qp * (t - 2) - ((qp - b) / 2 / 2) * (t - 2) ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt F (triArrivalRateFourHour a b qp t) t := fun t ↦ by
    rw [triArrivalRateFourHour_def]
    refine hasDerivAt_piecewiseQuad (c₂ := a * 2 + ((qp - a) / 2 / 2) * 2 ^ 2)
      ((qp - a) / 2) ((qp - b) / 2) _
      (fun u hu ↦ ite_eq_left hu) (fun u hu ↦ ?_) (by ring) t
    rcases eq_or_lt_of_le hu with rfl | hlt
    · simp only [ite_eq_left le_rfl, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, sub_zero]
    · simp only [ite_eq_right (not_le.mpr hlt)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont.intervalIntegrable 0 4)
  have h0 : F 0 = 0 := by simp only [F, ite_eq_left (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have h4 : F 4 = 2 * qp + a + b := by
    simp only [F, ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 2)]; ring
  rw [hftc, h0, h4, sub_zero]

/-- On the I-880N benchmark parameters (`a = 5571.84`, `b = 4606.96`, `qp = 6620`), the 4-hour
and 5-hour cumulative arrivals of `triArrivalRate` differ from `2 * qp + a + b`. -/
theorem not_triCumArrivals_four_eq_printed :
    triCumArrivals 5571.84 4606.96 6620 4 ≠ 2 * 6620 + 5571.84 + 4606.96 ∧
      triCumArrivals 5571.84 4606.96 6620 5 ≠ 2 * 6620 + 5571.84 + 4606.96 := by
  rw [triCumArrivals_four_eq, triCumArrivals_five_eq]; constructor <;> norm_num

/-- Positivity of the rising arrival slope `triQueueAlpha a qp` when `a < qp`. -/
lemma triQueueAlpha_pos {a qp : ℝ} (ha : a < qp) : 0 < triQueueAlpha a qp := by
  rw [triQueueAlpha_def]; linarith

/-- Positivity of the falling arrival slope `triQueueBeta b qp` when `b < qp`. -/
lemma triQueueBeta_pos {b qp : ℝ} (hb : b < qp) : 0 < triQueueBeta b qp := by
  rw [triQueueBeta_def]; linarith

/-- Queue onset time `t₀ = (C - a) / α(q_p)` lies in `(0, 2)` whenever `a < C < q_p`. -/
lemma triQueueOnset_mem_Ioo {a C qp : ℝ} (haC : a < C) (hCqp : C < qp) :
    triQueueOnset a C qp ∈ Set.Ioo 0 2 := by
  have hα : 0 < triQueueAlpha a qp := triQueueAlpha_pos (haC.trans hCqp)
  refine ⟨div_pos (sub_pos.mpr haC) hα, ?_⟩
  rw [triQueueOnset_def, div_lt_iff₀ hα, triQueueAlpha_def]; linarith

/-- Continuity of the virtual point-queue length `triVirtualQueue a b C qp`. -/
lemma continuous_triVirtualQueue (a b C qp : ℝ) : Continuous (triVirtualQueue a b C qp) := by
  unfold triVirtualQueue triCumArrivals
  refine Continuous.sub (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun t ht ↦ by rw [ht]; ring) (by fun_prop)

private lemma triCumArrivals_onset_eq {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp) :
    triCumArrivals a b qp (triQueueOnset a C qp) =
      a * triQueueOnset a C qp + (triQueueAlpha a qp / 2) * triQueueOnset a C qp ^ 2 := by
  rw [triCumArrivals_def, ite_eq_left (triQueueOnset_mem_Ioo haC hCqp).2.le]

/-- On $[t_0, 2]$ for $a < C < q_p$, the virtual queue is quadratic:
$Q(t) = \frac{\alpha}{2}(t - t_0)^2$. -/
theorem triVirtualQueue_onset_to_two {a b C qp t : ℝ} (haC : a < C) (hCqp : C < qp)
    (ht : t ∈ Set.Icc (triQueueOnset a C qp) 2) :
    triVirtualQueue a b C qp t = (triQueueAlpha a qp / 2) * (t - triQueueOnset a C qp) ^ 2 := by
  have hα : triQueueAlpha a qp ≠ 0 := (triQueueAlpha_pos (haC.trans hCqp)).ne'
  have hCeq : C = a + triQueueAlpha a qp * triQueueOnset a C qp := by
    rw [triQueueOnset_def, mul_div_cancel₀ _ hα]; ring
  rw [triVirtualQueue_def, triCumArrivals_def, ite_eq_left ht.2,
    triCumArrivals_onset_eq haC hCqp]
  nth_rw 1 [hCeq]
  ring

/-- At $t = 2$, $Q(2) = H^2 / (2\alpha) = \text{triQueueAtTwo } a\, C\, q_p$. -/
theorem triVirtualQueue_two_eq {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp) :
    triVirtualQueue a b C qp 2 = triQueueAtTwo a C qp := by
  have ht0 := triQueueOnset_mem_Ioo haC hCqp
  have hqpa : qp - a ≠ 0 := by linarith
  rw [triVirtualQueue_onset_to_two haC hCqp ⟨ht0.2.le, le_rfl⟩, triQueueAtTwo_def,
    triQueuePeakExcess_def, triQueueOnset_def, triQueueAlpha_def]
  field_simp [hqpa]; ring

/-- Whenever $a < C < q_p$ and $b < q_p$, $Q(2) < L_2$ strictly. -/
theorem triQueueAtTwo_lt_triMaxQueueLen {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) : triQueueAtTwo a C qp < triMaxQueueLen a b C qp := by
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hβ := triQueueBeta_pos hbqp
  have hH : 0 < triQueuePeakExcess C qp := sub_pos.mpr hCqp
  rw [triQueueAtTwo_def, triMaxQueueLen_def]
  have hdiff : (triQueuePeakExcess C qp ^ 2 / 2) *
      (1 / triQueueAlpha a qp + 1 / triQueueBeta b qp) -
      triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp) =
      triQueuePeakExcess C qp ^ 2 / (2 * triQueueBeta b qp) := by
    field_simp [hα.ne', hβ.ne']; ring
  linarith [show 0 < triQueuePeakExcess C qp ^ 2 / (2 * triQueueBeta b qp) by positivity]

/-- Completed-square representation for $t = 2 + s$ ($s \ge 0$):
$Q(2 + s) = L_2 - \frac{\beta}{2}(s - H/\beta)^2$. -/
theorem triVirtualQueue_two_add_eq_complete_square {a b C qp s : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) (hs : 0 ≤ s) :
    triVirtualQueue a b C qp (2 + s) =
      triMaxQueueLen a b C qp -
        (triQueueBeta b qp / 2) * (s - triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 := by
  have hα := (triQueueAlpha_pos (haC.trans hCqp)).ne'
  have hβ := (triQueueBeta_pos hbqp).ne'
  have h2 := triVirtualQueue_two_eq (b := b) haC hCqp
  have h2_exp : triVirtualQueue a b C qp 2 =
      a * 2 + (triQueueAlpha a qp / 2) * 2 ^ 2 -
        (C * (2 - triQueueOnset a C qp) + triCumArrivals a b qp (triQueueOnset a C qp)) := by
    rw [triVirtualQueue_def, triCumArrivals_def, ite_eq_left le_rfl]
  have h2s : triVirtualQueue a b C qp (2 + s) =
      triVirtualQueue a b C qp 2 + triQueuePeakExcess C qp * s -
        (triQueueBeta b qp / 2) * s ^ 2 := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
    · rw [triVirtualQueue_def, triCumArrivals_def, ite_eq_right (by linarith),
        h2_exp, triQueuePeakExcess_def]
      ring
  rw [h2s, h2, triQueueAtTwo_def, triMaxQueueLen_def]
  field_simp [hα, hβ]; ring

/-- Global upper bound $Q(t) \le L_2$ for all $t \ge t_0$. -/
theorem triVirtualQueue_le_triMaxQueueLen {a b C qp t : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) (ht : triQueueOnset a C qp ≤ t) :
    triVirtualQueue a b C qp t ≤ triMaxQueueLen a b C qp := by
  rcases le_or_gt t 2 with ht2 | h2t
  · calc triVirtualQueue a b C qp t
        ≤ triQueueAtTwo a C qp := by
          rw [triVirtualQueue_onset_to_two haC hCqp ⟨ht, ht2⟩, triQueueAtTwo_def]
          have hα := triQueueAlpha_pos (haC.trans hCqp)
          have h2t0 : 2 - triQueueOnset a C qp = triQueuePeakExcess C qp / triQueueAlpha a qp := by
            rw [triQueuePeakExcess_def, triQueueOnset_def, triQueueAlpha_def]
            field_simp [show qp - a ≠ 0 by linarith]; ring
          have hsq : (t - triQueueOnset a C qp) ^ 2 ≤ (2 - triQueueOnset a C qp) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          calc (triQueueAlpha a qp / 2) * (t - triQueueOnset a C qp) ^ 2
              ≤ (triQueueAlpha a qp / 2) * (2 - triQueueOnset a C qp) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp) := by
                rw [h2t0]; field_simp [hα.ne']
      _ ≤ triMaxQueueLen a b C qp := (triQueueAtTwo_lt_triMaxQueueLen haC hCqp hbqp).le
  · have hsq := triVirtualQueue_two_add_eq_complete_square (a := a) (b := b) (C := C) (qp := qp)
      haC hCqp hbqp (by linarith : 0 ≤ t - 2)
    rw [show 2 + (t - 2) = t by ring] at hsq
    have hβ := triQueueBeta_pos hbqp
    have hnn : 0 ≤ (triQueueBeta b qp / 2) *
        (t - 2 - triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 := by positivity
    linarith

/-- The maximum queue length $L_2$ is attained strictly after $t = 2$, at
$t_{\mathrm{peak}} = 2 + H/\beta$. -/
theorem triVirtualQueue_peak_eq_triMaxQueueLen {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) :
    triVirtualQueue a b C qp (2 + triQueuePeakExcess C qp / triQueueBeta b qp) =
      triMaxQueueLen a b C qp ∧
      triVirtualQueue a b C qp 2 < triMaxQueueLen a b C qp := by
  have hs : 0 ≤ triQueuePeakExcess C qp / triQueueBeta b qp :=
    div_nonneg (sub_nonneg.mpr hCqp.le) (triQueueBeta_pos hbqp).le
  exact ⟨by rw [triVirtualQueue_two_add_eq_complete_square haC hCqp hbqp hs, sub_self,
      zero_pow two_ne_zero, mul_zero, sub_zero],
    by rw [triVirtualQueue_two_eq haC hCqp]; exact triQueueAtTwo_lt_triMaxQueueLen haC hCqp hbqp⟩

/-- Positivity of the true post-peak dissipation slack $s_1^{\mathrm{true}} > 0$. -/
theorem triDissipationSlackTrue_pos {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) : 0 < triDissipationSlackTrue a b C qp := by
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hβ := triQueueBeta_pos hbqp
  have hH : 0 < triQueuePeakExcess C qp := sub_pos.mpr hCqp
  have hL2 : 0 < triMaxQueueLen a b C qp := by rw [triMaxQueueLen_def]; positivity
  rw [triDissipationSlackTrue_def]; positivity

/-- Exact queue dissipation at $t_1 = 2 + s_1^{\mathrm{true}}$: $Q(t_1) = 0$. -/
theorem triVirtualQueue_dissipationTrue_eq_zero {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) :
    triVirtualQueue a b C qp (2 + triDissipationSlackTrue a b C qp) = 0 := by
  have hβ := triQueueBeta_pos hbqp
  have hs := (triDissipationSlackTrue_pos haC hCqp hbqp).le
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hL2 : 0 ≤ 2 * triMaxQueueLen a b C qp / triQueueBeta b qp := by
    rw [triMaxQueueLen_def]; positivity
  rw [triVirtualQueue_two_add_eq_complete_square haC hCqp hbqp hs, triDissipationSlackTrue_def]
  have hsub : triQueuePeakExcess C qp / triQueueBeta b qp +
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) -
      triQueuePeakExcess C qp / triQueueBeta b qp =
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) := by ring
  rw [hsub, Real.sq_sqrt hL2]; field_simp [hβ.ne']; ring

/-- Equivalent cumulative-arrival dissipation equation $A(t_1) - A(t_0) = C (t_1 - t_0)$ at
$t_1 = 2 + s_1^{\mathrm{true}}$. -/
theorem triCumArrivals_dissipationTrue_eq {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) :
    triCumArrivals a b qp (2 + triDissipationSlackTrue a b C qp) -
        triCumArrivals a b qp (triQueueOnset a C qp) =
      C * ((2 + triDissipationSlackTrue a b C qp) - triQueueOnset a C qp) := by
  have h0 := triVirtualQueue_dissipationTrue_eq_zero (a := a) (b := b) (C := C) (qp := qp)
    haC hCqp hbqp
  rw [triVirtualQueue_def] at h0; linarith

/-- Strictly positive virtual queue before the dissipation slack `s < s₁^true`. -/
lemma triVirtualQueue_two_add_pos_of_lt_slack {a b C qp s : ℝ} (haC : a < C)
    (hCqp : C < qp) (hbqp : b < qp) (hs_nn : 0 ≤ s)
    (hs_lt : s < triDissipationSlackTrue a b C qp) :
    0 < triVirtualQueue a b C qp (2 + s) := by
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hβ := triQueueBeta_pos hbqp
  have hH : 0 < triQueuePeakExcess C qp := sub_pos.mpr hCqp
  have hL2 : 0 < triMaxQueueLen a b C qp := by rw [triMaxQueueLen_def]; positivity
  rw [triVirtualQueue_two_add_eq_complete_square haC hCqp hbqp hs_nn]
  have hrad_eq : 2 * triMaxQueueLen a b C qp / triQueueBeta b qp =
      (triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 +
        triQueuePeakExcess C qp ^ 2 / (triQueueAlpha a qp * triQueueBeta b qp) := by
    rw [triMaxQueueLen_def]; field_simp [hα.ne', hβ.ne']; ring
  have hHb_lt : triQueuePeakExcess C qp / triQueueBeta b qp <
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) := by
    rw [← Real.sqrt_sq (div_pos hH hβ).le, hrad_eq]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  have habs : |s - triQueuePeakExcess C qp / triQueueBeta b qp| <
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) := by
    rw [triDissipationSlackTrue_def] at hs_lt
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq : (s - triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 <
      2 * triMaxQueueLen a b C qp / triQueueBeta b qp := by
    have h := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hmul := mul_lt_mul_of_pos_left hsq (div_pos hβ two_pos)
  have hrhs : (triQueueBeta b qp / 2) * (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) =
      triMaxQueueLen a b C qp := by field_simp [hβ.ne']
  linarith

/-- Universal error in the printed dissipation slack: for every $a < C < q_p$ and $b < q_p$
(in particular all $b \le a < C < q_p$), `triDissipationSlackPrinted < triDissipationSlackTrue`. -/
theorem triDissipationSlackPrinted_lt_true {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) :
    triDissipationSlackPrinted a b C qp < triDissipationSlackTrue a b C qp := by
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hβ := triQueueBeta_pos hbqp
  have hH : 0 < triQueuePeakExcess C qp := sub_pos.mpr hCqp
  have hL2 : 0 < triMaxQueueLen a b C qp := by rw [triMaxQueueLen_def]; positivity
  have hqp_b : 0 < qp - b := sub_pos.mpr hbqp
  have hprinted_sq : triDissipationSlackPrinted a b C qp =
      Real.sqrt (4 * triMaxQueueLen a b C qp / (qp - b)) := by
    rw [triDissipationSlackPrinted_def]
    calc (2 : ℝ) * Real.sqrt (triMaxQueueLen a b C qp / (qp - b))
        = Real.sqrt (2 ^ 2) * Real.sqrt (triMaxQueueLen a b C qp / (qp - b)) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * triMaxQueueLen a b C qp / (qp - b)) := by
          rw [← Real.sqrt_mul (by norm_num)]; ring_nf
  have hrad_lt : 4 * triMaxQueueLen a b C qp / (qp - b) <
      2 * triMaxQueueLen a b C qp / triQueueBeta b qp := by
    rw [triQueueBeta_def, show 2 * triMaxQueueLen a b C qp / ((qp - b) / 3) =
        6 * triMaxQueueLen a b C qp / (qp - b) by field_simp [hqp_b.ne']; ring]
    exact div_lt_div_of_pos_right (by linarith) hqp_b
  have hsqrt_lt : triDissipationSlackPrinted a b C qp <
      Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) := by
    rw [hprinted_sq]; exact Real.sqrt_lt_sqrt (by positivity) hrad_lt
  rw [triDissipationSlackTrue_def]; linarith [div_pos hH hβ]

/-- At $t = 2 + s_1^{\mathrm{printed}}$, the virtual queue remains strictly positive for every
$a < C < q_p$ and $b < q_p$
(so $A(t_1^{\mathrm{printed}}) - A(t_0) \neq C(t_1^{\mathrm{printed}} - t_0)$). -/
theorem triVirtualQueue_dissipationPrinted_pos {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) :
    0 < triVirtualQueue a b C qp (2 + triDissipationSlackPrinted a b C qp) :=
  triVirtualQueue_two_add_pos_of_lt_slack haC hCqp hbqp
    (by rw [triDissipationSlackPrinted_def]; positivity)
    (triDissipationSlackPrinted_lt_true haC hCqp hbqp)

/-- Exact integrated queuing delay: for $a < C < q_p$ and $0 \le s$,
$\int_{t_0}^{2+s} Q(t)\,dt = \text{triQueueDelayTrue } a\, b\, C\, q_p\, s$. -/
theorem integral_triVirtualQueue_eq_triQueueDelayTrue {a b C qp s : ℝ} (haC : a < C)
    (hCqp : C < qp) (hs : 0 ≤ s) :
    ∫ t in (triQueueOnset a C qp)..(2 + s), triVirtualQueue a b C qp t =
      triQueueDelayTrue a b C qp s := by
  have ht0 := triQueueOnset_mem_Ioo haC hCqp
  have hint_total : IntervalIntegrable (triVirtualQueue a b C qp) volume
      (triQueueOnset a C qp) (2 + s) :=
    (continuous_triVirtualQueue a b C qp).intervalIntegrable (triQueueOnset a C qp) (2 + s)
  have hmem : (2 : ℝ) ∈ Set.uIcc (triQueueOnset a C qp) (2 + s) := by
    rw [Set.uIcc_of_le (by linarith [ht0.2])]; exact ⟨ht0.2.le, by linarith⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_total.mono_set (Set.uIcc_subset_uIcc_left hmem))
    (hint_total.mono_set (Set.uIcc_subset_uIcc_right hmem))
  have hint1 : ∫ t in (triQueueOnset a C qp)..2, triVirtualQueue a b C qp t =
      (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 := by
    have hcongr : ∫ t in (triQueueOnset a C qp)..2, triVirtualQueue a b C qp t =
        ∫ t in (triQueueOnset a C qp)..2,
          (triQueueAlpha a qp / 2) * (t - triQueueOnset a C qp) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le ht0.2.le] at ht; exact triVirtualQueue_onset_to_two haC hCqp ht
    let F₁ : ℝ → ℝ := fun t ↦ (triQueueAlpha a qp / 6) * (t - triQueueOnset a C qp) ^ 3
    have hF₁ : ∀ t ∈ Set.uIcc (triQueueOnset a C qp) 2,
        HasDerivAt F₁ ((triQueueAlpha a qp / 2) * (t - triQueueOnset a C qp) ^ 2) t := fun t _ ↦ by
      convert ((hasDerivAt_id' t).sub_const (triQueueOnset a C qp) |>.pow 3).const_mul
        (triQueueAlpha a qp / 6) using 1; norm_num; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have h0 : F₁ (triQueueOnset a C qp) = 0 := by
      simp only [F₁, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hcongr, hftc, h0, sub_zero]
  have hint2 : ∫ t in (2 : ℝ)..(2 + s), triVirtualQueue a b C qp t =
      triQueueAtTwo a C qp * s + (triQueuePeakExcess C qp / 2) * s ^ 2 -
        (triQueueBeta b qp / 6) * s ^ 3 := by
    have h2eq := triVirtualQueue_two_eq (b := b) haC hCqp
    have h2_exp : triQueueAtTwo a C qp =
        a * 2 + (triQueueAlpha a qp / 2) * 2 ^ 2 -
          (C * (2 - triQueueOnset a C qp) + triCumArrivals a b qp (triQueueOnset a C qp)) := by
      rw [← h2eq, triVirtualQueue_def, triCumArrivals_def, ite_eq_left le_rfl]
    have hcongr : ∫ t in (2 : ℝ)..(2 + s), triVirtualQueue a b C qp t =
        ∫ t in (2 : ℝ)..(2 + s),
          triQueueAtTwo a C qp + triQueuePeakExcess C qp * (t - 2) -
            (triQueueBeta b qp / 2) * (t - 2) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | h2t
      · rw [h2eq]; ring
      · rw [triVirtualQueue_def, triCumArrivals_def, ite_eq_right (not_le.mpr h2t),
          h2_exp, triQueuePeakExcess_def]
        ring
    let F₂ : ℝ → ℝ := fun t ↦
      triQueueAtTwo a C qp * (t - 2) + (triQueuePeakExcess C qp / 2) * (t - 2) ^ 2 -
        (triQueueBeta b qp / 6) * (t - 2) ^ 3
    have hF₂ : ∀ t ∈ Set.uIcc (2 : ℝ) (2 + s),
        HasDerivAt F₂ (triQueueAtTwo a C qp + triQueuePeakExcess C qp * (t - 2) -
          (triQueueBeta b qp / 2) * (t - 2) ^ 2) t := fun t _ ↦ by
      have ht := (hasDerivAt_id' t).sub_const 2
      convert ((ht.const_mul (triQueueAtTwo a C qp)).add
        ((ht.pow 2).const_mul (triQueuePeakExcess C qp / 2))).sub
        ((ht.pow 3).const_mul (triQueueBeta b qp / 6)) using 1; norm_num; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hF2 : F₂ 2 = 0 := by
      simp only [F₂, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
    rw [hcongr, hftc, hF2, sub_zero]; simp only [F₂, add_sub_cancel_left]
  rw [← hsplit, hint1, hint2, triQueueDelayTrue_def]; ring

/-- For every $s > 0$ (with $a < C < q_p$ and $b < q_p$), the true delay polynomial is strictly
smaller than the printed delay polynomial replacing $Q(2)$ by $L_2$. -/
theorem triQueueDelayTrue_lt_triQueueDelayPrinted {a b C qp s : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) (hs : 0 < s) :
    triQueueDelayTrue a b C qp s < triQueueDelayPrinted a b C qp s := by
  have hQ2 := triQueueAtTwo_lt_triMaxQueueLen haC hCqp hbqp
  rw [triQueueDelayTrue_def, triQueueDelayPrinted_def]
  linarith [mul_lt_mul_of_pos_right hQ2 hs]

/-- Necessary and sufficient quadratic criterion for queue dissipation by $t = 5$
($s_1^{\mathrm{true}} \le 3$): for $a < C < q_p$ and $b < q_p$,
`triDissipationSlackTrue a b C qp ≤ 3` iff
$\frac{5}{2} q_p^2 + (-5 C + \frac{3}{2} b - \frac{3}{2} a) q_p +
(C^2 + 3 a C - \frac{3}{2} a b) \le 0$. -/
theorem triDissipationSlackTrue_le_three_iff {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) :
    triDissipationSlackTrue a b C qp ≤ 3 ↔
      (5 / 2 : ℝ) * qp ^ 2 + (-5 * C + (3 / 2) * b - (3 / 2) * a) * qp +
        (C ^ 2 + 3 * a * C - (3 / 2) * a * b) ≤ 0 := by
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hβ := triQueueBeta_pos hbqp
  have hH : 0 < triQueuePeakExcess C qp := sub_pos.mpr hCqp
  have hL2 : 0 ≤ 2 * triMaxQueueLen a b C qp / triQueueBeta b qp := by
    rw [triMaxQueueLen_def]; positivity
  have hsq5 := triVirtualQueue_two_add_eq_complete_square (a := a) (b := b) (C := C) (qp := qp)
    haC hCqp hbqp (by norm_num : (0 : ℝ) ≤ 3)
  rw [show (2 + 3 : ℝ) = 5 by norm_num] at hsq5
  have hQ5 : triVirtualQueue a b C qp 5 ≤ 0 ↔
      (5 / 2 : ℝ) * qp ^ 2 + (-5 * C + (3 / 2) * b - (3 / 2) * a) * qp +
        (C ^ 2 + 3 * a * C - (3 / 2) * a * b) ≤ 0 := by
    have hid : (qp - a) * triVirtualQueue a b C qp 5 =
        (5 / 2 : ℝ) * qp ^ 2 + (-5 * C + (3 / 2) * b - (3 / 2) * a) * qp +
          (C ^ 2 + 3 * a * C - (3 / 2) * a * b) := by
      rw [hsq5, triMaxQueueLen_def, triQueuePeakExcess_def, triQueueAlpha_def, triQueueBeta_def]
      field_simp [show qp - a ≠ 0 by linarith, show qp - b ≠ 0 by linarith]; ring
    rw [← hid]
    have hqpa : 0 < qp - a := by linarith
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hqpa.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hqpa⟩
  rw [← hQ5, hsq5, triDissipationSlackTrue_def]
  constructor
  · intro hs3
    have hr : Real.sqrt (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) ≤
        3 - triQueuePeakExcess C qp / triQueueBeta b qp := by linarith
    have hsq : 2 * triMaxQueueLen a b C qp / triQueueBeta b qp ≤
        (3 - triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 := by
      have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2; rwa [Real.sq_sqrt hL2] at h'
    have hmul := mul_le_mul_of_nonneg_left hsq (div_pos hβ two_pos).le
    have hlhs : (triQueueBeta b qp / 2) * (2 * triMaxQueueLen a b C qp / triQueueBeta b qp) =
        triMaxQueueLen a b C qp := by field_simp [hβ.ne']
    linarith
  · intro hle0
    rcases lt_or_ge 0 (3 - triQueuePeakExcess C qp / triQueueBeta b qp) with h3pos | h3neg
    · have hdiv : 2 * triMaxQueueLen a b C qp / triQueueBeta b qp ≤
          (3 - triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 := by rw [div_le_iff₀ hβ]; linarith
      have hr := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_sq h3pos.le] at hr; linarith
    · exfalso
      have hH3 : 3 * triQueueBeta b qp ≤ triQueuePeakExcess C qp :=
        (le_div_iff₀ hβ).mp (by linarith)
      have hid : triMaxQueueLen a b C qp -
          (triQueueBeta b qp / 2) * (3 - triQueuePeakExcess C qp / triQueueBeta b qp) ^ 2 =
          triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp) +
            3 * (triQueuePeakExcess C qp - (3 / 2 : ℝ) * triQueueBeta b qp) := by
        rw [triMaxQueueLen_def]; field_simp [hα.ne', hβ.ne']; ring
      have h1 : 0 < triQueuePeakExcess C qp ^ 2 / (2 * triQueueAlpha a qp) := by positivity
      linarith

/-- On the I-880N parameters (`a = 5571.84`, `b = 4606.96`, `C = 6240`), `8000 ≤ 10152`, yet
the queue has not dissipated by `t = 5`: `0 < triVirtualQueue ... 8000 5` and
`3 < triDissipationSlackTrue ... 8000`. -/
theorem not_triQueue_dissipated_by_five_of_le_10152 :
    (8000 : ℝ) ≤ 10152 ∧
      0 < triVirtualQueue 5571.84 4606.96 6240 8000 5 ∧
      3 < triDissipationSlackTrue 5571.84 4606.96 6240 8000 := by
  have haC : (5571.84 : ℝ) < 6240 := by norm_num
  have hCqp : (6240 : ℝ) < 8000 := by norm_num
  have hbqp : (4606.96 : ℝ) < 8000 := by norm_num
  have hP : 0 < (5 / 2 : ℝ) * (8000 : ℝ) ^ 2 +
      (-5 * 6240 + (3 / 2) * 4606.96 - (3 / 2) * 5571.84) * 8000 +
      (6240 ^ 2 + 3 * 5571.84 * 6240 - (3 / 2) * 5571.84 * 4606.96) := by norm_num
  have hs3 : 3 < triDissipationSlackTrue 5571.84 4606.96 6240 8000 := by
    by_contra hle; push Not at hle
    exact absurd ((triDissipationSlackTrue_le_three_iff haC hCqp hbqp).mp hle) (by linarith)
  have hQ5_pos : 0 < triVirtualQueue 5571.84 4606.96 6240 8000 5 := by
    have hsq5 :=
      triVirtualQueue_two_add_eq_complete_square haC hCqp hbqp (by norm_num : (0 : ℝ) ≤ 3)
    rw [show (2 + 3 : ℝ) = 5 by norm_num] at hsq5
    have hid : ((8000 : ℝ) - 5571.84) * triVirtualQueue 5571.84 4606.96 6240 8000 5 =
        (5 / 2 : ℝ) * (8000 : ℝ) ^ 2 +
          (-5 * 6240 + (3 / 2) * 4606.96 - (3 / 2) * 5571.84) * 8000 +
          (6240 ^ 2 + 3 * 5571.84 * 6240 - (3 / 2) * 5571.84 * 4606.96) := by
      rw [hsq5, triMaxQueueLen_def, triQueuePeakExcess_def, triQueueAlpha_def, triQueueBeta_def]
      norm_num
    nlinarith only [hid, hP, show (0 : ℝ) < 8000 - 5571.84 by norm_num]
  exact ⟨by norm_num, hQ5_pos, hs3⟩

/-- Positivity of the total integrated queuing delay at dissipation `s₁^true`. -/
lemma triQueueDelayTrue_dissipation_pos {a b C qp : ℝ} (haC : a < C) (hCqp : C < qp)
    (hbqp : b < qp) : 0 < triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) := by
  have hα := triQueueAlpha_pos (haC.trans hCqp)
  have hβ := triQueueBeta_pos hbqp
  have hH : 0 < triQueuePeakExcess C qp := sub_pos.mpr hCqp
  have ht0 := triQueueOnset_mem_Ioo haC hCqp
  have hs := triDissipationSlackTrue_pos haC hCqp hbqp
  have h0 := triVirtualQueue_dissipationTrue_eq_zero (a := a) (b := b) (C := C) (qp := qp)
    haC hCqp hbqp
  rw [triVirtualQueue_two_add_eq_complete_square haC hCqp hbqp hs.le] at h0
  have h0' : triQueueBeta b qp * (triQueueAtTwo a C qp +
      triQueuePeakExcess C qp * triDissipationSlackTrue a b C qp -
      (triQueueBeta b qp / 2) * triDissipationSlackTrue a b C qp ^ 2) = 0 := by
    rw [triMaxQueueLen_def] at h0
    rw [triQueueAtTwo_def]
    field_simp [hα.ne', hβ.ne'] at h0 ⊢; linarith
  have hquad : triQueueAtTwo a C qp + triQueuePeakExcess C qp * triDissipationSlackTrue a b C qp -
      (triQueueBeta b qp / 2) * triDissipationSlackTrue a b C qp ^ 2 = 0 :=
    mul_left_cancel₀ hβ.ne' (by simpa [mul_zero] using h0')
  have hid : triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) =
      (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 +
        (2 / 3 : ℝ) * triQueueAtTwo a C qp * triDissipationSlackTrue a b C qp +
        (1 / 6 : ℝ) * triQueuePeakExcess C qp * triDissipationSlackTrue a b C qp ^ 2 +
        (triDissipationSlackTrue a b C qp / 3) *
          (triQueueAtTwo a C qp + triQueuePeakExcess C qp * triDissipationSlackTrue a b C qp -
            (triQueueBeta b qp / 2) * triDissipationSlackTrue a b C qp ^ 2) := by
    rw [triQueueDelayTrue_def]; ring
  rw [hid, hquad, mul_zero, add_zero]
  have h1 : 0 < (triQueueAlpha a qp / 6) * (2 - triQueueOnset a C qp) ^ 3 :=
    mul_pos (by positivity) (pow_pos (sub_pos.mpr ht0.2) 3)
  have h2 : 0 ≤ (2 / 3 : ℝ) * triQueueAtTwo a C qp * triDissipationSlackTrue a b C qp := by
    rw [triQueueAtTwo_def]; positivity
  have h3 : 0 ≤ (1 / 6 : ℝ) * triQueuePeakExcess C qp * triDissipationSlackTrue a b C qp ^ 2 := by
    positivity
  linarith

/-- Comparison between exact 5-hour average travel time, 4-hour $[0, 2] \cup [2, 5]$ normalization,
and printed $2 q_p + a + b$ normalization for $0 \le a$, $0 \le b < q_p$, and $C < q_p$. -/
theorem triAvgTravelTime_lt_four_lt_printedDenom {a b C qp : ℝ} (ha0 : 0 ≤ a) (haC : a < C)
    (hb0 : 0 ≤ b) (hbqp : b < qp) (hCqp : C < qp) :
    triAvgTravelTime a b C qp < triAvgTravelTimeFour a b C qp ∧
      triAvgTravelTimeFour a b C qp < triAvgTravelTimePrintedDenom a b C qp := by
  have hqp : 0 < qp := by linarith
  have hdelay := triQueueDelayTrue_dissipation_pos haC hCqp hbqp
  have hnot : ¬ qp ≤ C := not_le.mpr hCqp
  rw [triAvgTravelTime_def, triAvgTravelTimeFour_def, triAvgTravelTimePrintedDenom_def,
    ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot,
    triCumArrivals_four_eq, triCumArrivals_five_eq]
  have hd1 : 0 < 2 * qp + a + b := by linarith
  have hd2 : 2 * qp + a + b < (7 / 3 : ℝ) * qp + a + (2 / 3 : ℝ) * b := by linarith
  have hd3 : (7 / 3 : ℝ) * qp + a + (2 / 3 : ℝ) * b < a + (5 / 2 : ℝ) * qp + (3 / 2 : ℝ) * b := by
    linarith
  have hnum : 0 < 60 * triQueueDelayTrue a b C qp (triDissipationSlackTrue a b C qp) := by
    positivity
  exact ⟨by linarith [div_lt_div_of_pos_left hnum (by linarith) hd3],
    by linarith [div_lt_div_of_pos_left hnum hd1 hd2]⟩

end TriangularQueueGeometry

end Papers.arxiv_2505_08059

end
