module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeenat Hameed and Chresten Træholt, "BESS Participation Planning for Provision of Grid Services in
Energy and Regulation Markets", arXiv:2506.08472 (v1), https://arxiv.org/abs/2506.08472v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2506_08472/README.md. -/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2506_08472.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Droop Control Curves and Nordic Frequency Market Requirements (`arXiv:2506.08472`)

Analytical properties of piecewise-linear frequency-droop energy curves, hourly spot and saturation
aggregations, comparative activation regimes of Nordic FCR-N and FCR-D markets, and market-level
energy requirement bounds for battery energy storage system (BESS) participation planning.

## Main declarations

- **Endpoint evaluations, strict positivity, and vanishing loci**:
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_p1`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_p2`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy_p3`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy_p4`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_midpoint`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy_midpoint`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_pos_iff`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy_pos_iff`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_eq_zero_iff`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy_eq_zero_iff`.
- **Monotonicity, continuity, and endpoint jump discontinuities**:
  `Papers.arxiv_2506_08472.DroopCurve.antitoneOn_dchEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.antitoneOn_dchEnergy_Ici`,
  `Papers.arxiv_2506_08472.DroopCurve.strictAntiOn_dchEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.monotoneOn_chEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.monotoneOn_chEnergy_Iic`,
  `Papers.arxiv_2506_08472.DroopCurve.strictMonoOn_chEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.continuousOn_dchEnergy_Ici`,
  `Papers.arxiv_2506_08472.DroopCurve.continuousOn_chEnergy_Iic`,
  `Papers.arxiv_2506_08472.DroopCurve.not_continuousAt_dchEnergy_p1`,
  `Papers.arxiv_2506_08472.DroopCurve.not_continuousAt_chEnergy_p4`.
- **Deadband vanishing, mutual exclusivity, and hourly aggregation**:
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_mul_chEnergy_eq_zero`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy_and_chEnergy_eq_zero_of_deadband`,
  `Papers.arxiv_2506_08472.DroopCurve.netEnergy_mem_Icc`,
  `Papers.arxiv_2506_08472.sum_fin60_spotEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.sum_fin60_dchEnergy_p1`,
  `Papers.arxiv_2506_08472.DroopCurve.sum_fin60_chEnergy_p4`.
- **Nordic FCR-N vs. FCR-D comparative analysis and market requirement bounds**:
  `Papers.arxiv_2506_08472.fcrNDroop_symm`,
  `Papers.arxiv_2506_08472.fcrNDroop_dchEnergy_fifty`,
  `Papers.arxiv_2506_08472.fcrNDroop_chEnergy_fifty`,
  `Papers.arxiv_2506_08472.fcrDDroop_dchEnergy_eq_zero_of_gt_normal`,
  `Papers.arxiv_2506_08472.fcrNDroop_total_pos_of_mem_normal`,
  `Papers.arxiv_2506_08472.fcrDDroop_dchEnergy_le_fcrNDroop_of_ge_normal`,
  `Papers.arxiv_2506_08472.fcrDDroop_dchEnergy_pos_of_mem_disturbance`,
  `Papers.arxiv_2506_08472.BessParams.reqDch_mul_reqCh_eq_zero`,
  `Papers.arxiv_2506_08472.BessParams.reqDch_le_pMax_div_sixty_of_mem_freqMarkets`,
  `Papers.arxiv_2506_08472.BessParams.reqDch_le_bound`,
  `Papers.arxiv_2506_08472.BessParams.reqCh_le_bound`,
  `Papers.arxiv_2506_08472.BessParams.reqDch_add_reqCh_le_bound`,
  `Papers.arxiv_2506_08472.paper_droop_benchmark_values`.

## Source correspondence

Corresponds to `IEEE-conference-template-062824.tex`
(`arXiv:2506.08472v1`):

- Section II (`\label{fig:markets_2}`, lines 49–71): symmetric FCR-N activation around `50.0` Hz
  and upward FCR-D activation below `49.9` Hz down to `49.5` Hz.
- Section III.A (`Droop Control`, Eqs. (1)–(4), lines 77–107): piecewise-linear per-minute
  discharge and charge energy formulas, deadband and saturation cutoffs, and constant per-minute
  spot market energy division over `60` minutes.
- Section III.C–III.D (lines 128, 143), Section IV.A (`\label{sec:results}`, line 385), and
  Section V (line 437): benchmark bid capacities `P_max = 0.9` MW and `E_spot = 0.4` MWh, and the
  contrast between higher energy demand in FCR-N (`49.9`–`50.1` Hz) and zero normal-band energy
  demand in FCR-D above `49.9` Hz.

## Formalization Notes

None in the droop-curve formulas of Section III.A (Eqs. (1)–(4)); note that Eq. (1) models a hard
under-frequency cutoff (`0` below `p1`) rather than constant saturation below `p1`, producing the
left-endpoint jump discontinuity in
`Papers.arxiv_2506_08472.DroopCurve.not_continuousAt_dchEnergy_p1` (and analogously above `p4` in
`Papers.arxiv_2506_08472.DroopCurve.not_continuousAt_chEnergy_p4`).
-/

@[expose] public section

namespace Papers.arxiv_2506_08472

open Optimization

/-! ### Endpoint evaluations, strict positivity, and vanishing loci -/

namespace DroopCurve

private lemma dchEnergy_eq_slope_mul {d : DroopCurve} (hd : d.p1 < d.p2) {f : ℝ}
    (hf : f ∈ Set.Icc d.p1 d.p2) :
    d.dchEnergy f = (d.pMax / (60 * (d.p2 - d.p1))) * (d.p2 - f) := by
  have hne : d.p2 - d.p1 ≠ 0 := sub_ne_zero.mpr hd.ne'
  rw [d.dchEnergy_of_mem_Icc hf]
  field_simp
  ring

private lemma chEnergy_eq_slope_mul {d : DroopCurve} {f : ℝ} (hf : f ∈ Set.Icc d.p3 d.p4) :
    d.chEnergy f = (d.pMax / (60 * (d.p4 - d.p3))) * (f - d.p3) := by
  rw [d.chEnergy_of_mem_Icc hf, div_mul_eq_div_div]
  ring

/-- At the lower discharge breakpoint `p1` (when `p1 < p2`), `dchEnergy` attains its maximum
per-minute energy `pMax / 60`. -/
theorem dchEnergy_p1 {d : DroopCurve} (h : d.p1 < d.p2) :
    d.dchEnergy d.p1 = d.pMax / 60 := by
  rw [d.dchEnergy_of_mem_Icc ⟨le_rfl, h.le⟩]
  ring

/-- At the upper discharge breakpoint `p2` (when `p1 < p2`), `dchEnergy` vanishes. -/
theorem dchEnergy_p2 {d : DroopCurve} (h : d.p1 < d.p2) :
    d.dchEnergy d.p2 = 0 := by
  rw [dchEnergy_eq_slope_mul h ⟨h.le, le_rfl⟩, sub_self, mul_zero]

/-- At the lower charge breakpoint `p3`, `chEnergy` vanishes. -/
@[simp, grind =]
theorem chEnergy_p3 (d : DroopCurve) : d.chEnergy d.p3 = 0 := by
  rw [d.chEnergy_def]
  split_ifs
  · ring
  · ring

/-- At the upper charge breakpoint `p4` (when `p3 < p4`), `chEnergy` attains its maximum
per-minute energy `pMax / 60`. -/
theorem chEnergy_p4 {d : DroopCurve} (h : d.p3 < d.p4) :
    d.chEnergy d.p4 = d.pMax / 60 := by
  have hne : d.p4 - d.p3 ≠ 0 := sub_ne_zero.mpr h.ne'
  rw [d.chEnergy_of_mem_Icc ⟨h.le, le_rfl⟩, div_mul_cancel₀ _ hne]
  ring

/-- At the midpoint `(p1 + p2) / 2` of a nondegenerate discharge droop segment (`p1 < p2`),
`dchEnergy` equals half the maximum per-minute capacity `pMax / 120`. -/
theorem dchEnergy_midpoint {d : DroopCurve} (h : d.p1 < d.p2) :
    d.dchEnergy ((d.p1 + d.p2) / 2) = d.pMax / 120 := by
  have hne : d.p2 - d.p1 ≠ 0 := sub_ne_zero.mpr h.ne'
  rw [dchEnergy_eq_slope_mul h ⟨by linarith, by linarith⟩]
  field_simp
  ring

/-- At the midpoint `(p3 + p4) / 2` of a nondegenerate charge droop segment (`p3 < p4`),
`chEnergy` equals half the maximum per-minute capacity `pMax / 120`. -/
theorem chEnergy_midpoint {d : DroopCurve} (h : d.p3 < d.p4) :
    d.chEnergy ((d.p3 + d.p4) / 2) = d.pMax / 120 := by
  have hne : d.p4 - d.p3 ≠ 0 := sub_ne_zero.mpr h.ne'
  rw [chEnergy_eq_slope_mul ⟨by linarith, by linarith⟩]
  field_simp
  ring

/-- On a nondegenerate droop curve, `dchEnergy f` is strictly positive if and only if `f` lies in
the half-open upward-regulation interval `[p1, p2)`. -/
theorem dchEnergy_pos_iff {d : DroopCurve} (hd : d.IsNondegenerate) (f : ℝ) :
    0 < d.dchEnergy f ↔ f ∈ Set.Ico d.p1 d.p2 := by
  rw [isNondegenerate_iff] at hd
  rcases hd with ⟨hp12, _, _, hpMax⟩
  constructor
  · intro hpos
    by_contra hmem
    rw [Set.mem_Ico, not_and_or, not_lt] at hmem
    rcases hmem with hlt | hge
    · rw [d.dchEnergy_of_lt_p1 (lt_of_not_ge hlt)] at hpos
      exact lt_irrefl 0 hpos
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [d.dchEnergy_p2 hp12] at hpos
        exact lt_irrefl 0 hpos
      · rw [d.dchEnergy_of_p2_lt hgt] at hpos
        exact lt_irrefl 0 hpos
  · rintro ⟨hf1, hf2⟩
    rw [dchEnergy_eq_slope_mul hp12 ⟨hf1, hf2.le⟩]
    have hden : 0 < 60 * (d.p2 - d.p1) := mul_pos (by norm_num) (sub_pos.mpr hp12)
    exact mul_pos (div_pos hpMax hden) (sub_pos.mpr hf2)

/-- On a nondegenerate droop curve, `chEnergy f` is strictly positive if and only if `f` lies in
the half-open downward-regulation interval `(p3, p4]`. -/
theorem chEnergy_pos_iff {d : DroopCurve} (hd : d.IsNondegenerate) (f : ℝ) :
    0 < d.chEnergy f ↔ f ∈ Set.Ioc d.p3 d.p4 := by
  rw [isNondegenerate_iff] at hd
  rcases hd with ⟨_, _, hp34, hpMax⟩
  constructor
  · intro hpos
    by_contra hmem
    rw [Set.mem_Ioc, not_and_or, not_lt] at hmem
    rcases hmem with hle | hgt
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · rw [d.chEnergy_of_lt_p3 hlt] at hpos
        exact lt_irrefl 0 hpos
      · rw [d.chEnergy_p3] at hpos
        exact lt_irrefl 0 hpos
    · rw [d.chEnergy_of_p4_lt (lt_of_not_ge hgt)] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨hf3, hf4⟩
    rw [chEnergy_eq_slope_mul ⟨hf3.le, hf4⟩]
    have hden : 0 < 60 * (d.p4 - d.p3) := mul_pos (by norm_num) (sub_pos.mpr hp34)
    exact mul_pos (div_pos hpMax hden) (sub_pos.mpr hf3)

/-- On a nondegenerate droop curve, `dchEnergy f` vanishes if and only if `f < p1` or `p2 ≤ f`. -/
theorem dchEnergy_eq_zero_iff {d : DroopCurve} (hd : d.IsNondegenerate) (f : ℝ) :
    d.dchEnergy f = 0 ↔ f < d.p1 ∨ d.p2 ≤ f := by
  have hnn : 0 ≤ d.dchEnergy f := d.dchEnergy_nonneg hd.isOrdered f
  have hiff : d.dchEnergy f = 0 ↔ ¬ 0 < d.dchEnergy f :=
    ⟨fun h hpos ↦ hpos.ne' h, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩
  rw [hiff, d.dchEnergy_pos_iff hd f, Set.mem_Ico, not_and_or, not_le, not_lt]

/-- On a nondegenerate droop curve, `chEnergy f` vanishes if and only if `f ≤ p3` or `p4 < f`. -/
theorem chEnergy_eq_zero_iff {d : DroopCurve} (hd : d.IsNondegenerate) (f : ℝ) :
    d.chEnergy f = 0 ↔ f ≤ d.p3 ∨ d.p4 < f := by
  have hnn : 0 ≤ d.chEnergy f := d.chEnergy_nonneg hd.isOrdered f
  have hiff : d.chEnergy f = 0 ↔ ¬ 0 < d.chEnergy f :=
    ⟨fun h hpos ↦ hpos.ne' h, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩
  rw [hiff, d.chEnergy_pos_iff hd f, Set.mem_Ioc, not_and_or, not_lt, not_le]

/-! ### Monotonicity, continuity, and endpoint jump discontinuities -/

/-- On any ordered droop curve, `dchEnergy` is antitone on the active discharge interval
`[p1, p2]`. -/
theorem antitoneOn_dchEnergy {d : DroopCurve} (hd : d.IsOrdered) :
    AntitoneOn d.dchEnergy (Set.Icc d.p1 d.p2) := by
  intro x hx y hy hxy
  rw [dchEnergy_eq_slope_mul hd.p1_lt_p2 hx, dchEnergy_eq_slope_mul hd.p1_lt_p2 hy]
  have hslope : 0 ≤ d.pMax / (60 * (d.p2 - d.p1)) :=
    div_nonneg hd.pMax_nonneg (mul_pos (by norm_num) (sub_pos.mpr hd.p1_lt_p2)).le
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy d.p2) hslope

/-- On any ordered droop curve, `dchEnergy` is antitone on the entire ray `[p1, ∞)`. -/
theorem antitoneOn_dchEnergy_Ici {d : DroopCurve} (hd : d.IsOrdered) :
    AntitoneOn d.dchEnergy (Set.Ici d.p1) := by
  intro x hx y hy hxy
  rcases le_or_gt y d.p2 with hy2 | hy2
  · exact d.antitoneOn_dchEnergy hd ⟨hx, hxy.trans hy2⟩ ⟨hy, hy2⟩ hxy
  · rw [d.dchEnergy_of_p2_lt hy2]
    exact d.dchEnergy_nonneg hd x

/-- On a nondegenerate droop curve, `dchEnergy` is strictly antitone on `[p1, p2]`. -/
theorem strictAntiOn_dchEnergy {d : DroopCurve} (hd : d.IsNondegenerate) :
    StrictAntiOn d.dchEnergy (Set.Icc d.p1 d.p2) := by
  rw [isNondegenerate_iff] at hd
  rcases hd with ⟨hp12, _, _, hpMax⟩
  intro x hx y hy hxy
  rw [dchEnergy_eq_slope_mul hp12 hx, dchEnergy_eq_slope_mul hp12 hy]
  have hslope : 0 < d.pMax / (60 * (d.p2 - d.p1)) :=
    div_pos hpMax (mul_pos (by norm_num) (sub_pos.mpr hp12))
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hxy d.p2) hslope

/-- On any ordered droop curve, `chEnergy` is monotone on the active charge interval `[p3, p4]`. -/
theorem monotoneOn_chEnergy {d : DroopCurve} (hd : d.IsOrdered) :
    MonotoneOn d.chEnergy (Set.Icc d.p3 d.p4) := by
  intro x hx y hy hxy
  rw [chEnergy_eq_slope_mul hx, chEnergy_eq_slope_mul hy]
  have hslope : 0 ≤ d.pMax / (60 * (d.p4 - d.p3)) :=
    div_nonneg hd.pMax_nonneg (mul_pos (by norm_num) (sub_pos.mpr hd.p3_lt_p4)).le
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxy d.p3) hslope

/-- On any ordered droop curve, `chEnergy` is monotone on the entire ray `(-∞, p4]`. -/
theorem monotoneOn_chEnergy_Iic {d : DroopCurve} (hd : d.IsOrdered) :
    MonotoneOn d.chEnergy (Set.Iic d.p4) := by
  intro x hx y hy hxy
  rcases lt_or_ge x d.p3 with hx3 | hx3
  · rw [d.chEnergy_of_lt_p3 hx3]
    exact d.chEnergy_nonneg hd y
  · exact d.monotoneOn_chEnergy hd ⟨hx3, hx⟩ ⟨hx3.trans hxy, hy⟩ hxy

/-- On a nondegenerate droop curve, `chEnergy` is strictly monotone on `[p3, p4]`. -/
theorem strictMonoOn_chEnergy {d : DroopCurve} (hd : d.IsNondegenerate) :
    StrictMonoOn d.chEnergy (Set.Icc d.p3 d.p4) := by
  rw [isNondegenerate_iff] at hd
  rcases hd with ⟨_, _, hp34, hpMax⟩
  intro x hx y hy hxy
  rw [chEnergy_eq_slope_mul hx, chEnergy_eq_slope_mul hy]
  have hslope : 0 < d.pMax / (60 * (d.p4 - d.p3)) :=
    div_pos hpMax (mul_pos (by norm_num) (sub_pos.mpr hp34))
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy d.p3) hslope

/-- Whenever `p1 < p2`, `dchEnergy` is continuous on `[p1, ∞)`, pasting continuously at `p2` where
both the linear segment and the upper zero branch vanish. -/
theorem continuousOn_dchEnergy_Ici {d : DroopCurve} (hd : d.p1 < d.p2) :
    ContinuousOn d.dchEnergy (Set.Ici d.p1) := by
  have hunion : Set.Icc d.p1 d.p2 ∪ Set.Ici d.p2 = Set.Ici d.p1 := by
    ext f
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h ↦ h.elim And.left hd.le.trans,
      fun h ↦ (le_total f d.p2).imp (fun hf ↦ ⟨h, hf⟩) id⟩
  rw [← hunion, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici]
  refine ⟨?_, ?_⟩
  · have hlin : Continuous (fun f : ℝ ↦ (d.pMax / (60 * (d.p2 - d.p1))) * (d.p2 - f)) := by
      fun_prop
    exact hlin.continuousOn.congr fun f hf ↦ dchEnergy_eq_slope_mul hd hf
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun f hf ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hf) with rfl | hgt
    · exact d.dchEnergy_p2 hd
    · exact d.dchEnergy_of_p2_lt hgt

/-- Whenever `p3 < p4`, `chEnergy` is continuous on `(-∞, p4]`, pasting continuously at `p3` where
both the lower zero branch and the linear segment vanish. -/
theorem continuousOn_chEnergy_Iic {d : DroopCurve} (hd : d.p3 < d.p4) :
    ContinuousOn d.chEnergy (Set.Iic d.p4) := by
  have hunion : Set.Iic d.p3 ∪ Set.Icc d.p3 d.p4 = Set.Iic d.p4 := by
    ext f
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ h.elim (fun hf ↦ hf.trans hd.le) And.right,
      fun h ↦ (le_total f d.p3).imp id fun hf ↦ ⟨hf, h⟩⟩
  rw [← hunion, continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Icc]
  refine ⟨?_, ?_⟩
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun f hf ↦ ?_
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hf) with hlt | rfl
    · exact d.chEnergy_of_lt_p3 hlt
    · exact d.chEnergy_p3
  · have hlin : Continuous (fun f : ℝ ↦ (d.pMax / (60 * (d.p4 - d.p3))) * (f - d.p3)) := by
      fun_prop
    exact hlin.continuousOn.congr fun f hf ↦ chEnergy_eq_slope_mul hf

/-- On a nondegenerate droop curve, `dchEnergy` has a jump discontinuity at `p1`, jumping from `0`
on `(-∞, p1)` to `pMax / 60 > 0` at `p1`. -/
theorem not_continuousAt_dchEnergy_p1 {d : DroopCurve} (hd : d.IsNondegenerate) :
    ¬ ContinuousAt d.dchEnergy d.p1 := by
  rw [isNondegenerate_iff] at hd
  rcases hd with ⟨hp12, _, _, hpMax⟩
  intro hcont
  have hpos : 0 < d.dchEnergy d.p1 := by
    rw [d.dchEnergy_p1 hp12]
    exact div_pos hpMax (by norm_num)
  have hnhds : d.dchEnergy ⁻¹' Set.Ioi 0 ∈ nhds d.p1 :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
  rcases mem_nhds_iff_exists_Ioo_subset.mp hnhds with ⟨l, u, ⟨hl, hu⟩, hsub⟩
  have hf_pos : 0 < d.dchEnergy ((l + d.p1) / 2) :=
    hsub ⟨by linarith, by linarith⟩
  rw [d.dchEnergy_of_lt_p1 (by linarith)] at hf_pos
  exact lt_irrefl 0 hf_pos

/-- On a nondegenerate droop curve, `chEnergy` has a jump discontinuity at `p4`, jumping from
`pMax / 60 > 0` at `p4` to `0` on `(p4, ∞)`. -/
theorem not_continuousAt_chEnergy_p4 {d : DroopCurve} (hd : d.IsNondegenerate) :
    ¬ ContinuousAt d.chEnergy d.p4 := by
  rw [isNondegenerate_iff] at hd
  rcases hd with ⟨_, _, hp34, hpMax⟩
  intro hcont
  have hpos : 0 < d.chEnergy d.p4 := by
    rw [d.chEnergy_p4 hp34]
    exact div_pos hpMax (by norm_num)
  have hnhds : d.chEnergy ⁻¹' Set.Ioi 0 ∈ nhds d.p4 :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
  rcases mem_nhds_iff_exists_Ioo_subset.mp hnhds with ⟨l, u, ⟨hl, hu⟩, hsub⟩
  have hf_pos : 0 < d.chEnergy ((d.p4 + u) / 2) :=
    hsub ⟨by linarith, by linarith⟩
  rw [d.chEnergy_of_p4_lt (by linarith)] at hf_pos
  exact lt_irrefl 0 hf_pos

/-! ### Deadband vanishing, mutual exclusivity, and hourly aggregation -/

/-- On any ordered droop curve, upward discharge energy and downward charge energy cannot be
simultaneously nonzero at any grid frequency `f`. -/
theorem dchEnergy_mul_chEnergy_eq_zero {d : DroopCurve} (hd : d.IsOrdered) (f : ℝ) :
    d.dchEnergy f * d.chEnergy f = 0 := by
  rcases lt_or_ge f d.p3 with hf3 | hf3
  · rw [d.chEnergy_of_lt_p3 hf3, mul_zero]
  · rcases eq_or_lt_of_le (hd.p2_le_p3.trans hf3) with hfp2 | hp2f
    · rw [← hfp2, d.dchEnergy_p2 hd.p1_lt_p2, zero_mul]
    · rw [d.dchEnergy_of_p2_lt hp2f, zero_mul]

/-- Across the deadband `[p2, p3]` (when `p1 < p2`), both `dchEnergy` and `chEnergy` vanish. -/
theorem dchEnergy_and_chEnergy_eq_zero_of_deadband {d : DroopCurve} (hd : d.p1 < d.p2) {f : ℝ}
    (h1 : d.p2 ≤ f) (h2 : f ≤ d.p3) :
    d.dchEnergy f = 0 ∧ d.chEnergy f = 0 := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact d.dchEnergy_p2 hd
    · exact d.dchEnergy_of_p2_lt hgt
  · rcases lt_or_eq_of_le h2 with hlt | rfl
    · exact d.chEnergy_of_lt_p3 hlt
    · exact d.chEnergy_p3

/-- On any ordered droop curve, the per-minute net energy `dchEnergy f - chEnergy f` lies in the
symmetric interval `[-pMax / 60, pMax / 60]`. -/
theorem netEnergy_mem_Icc {d : DroopCurve} (hd : d.IsOrdered) (f : ℝ) :
    d.dchEnergy f - d.chEnergy f ∈ Set.Icc (-d.pMax / 60) (d.pMax / 60) := by
  have hdch0 : 0 ≤ d.dchEnergy f := d.dchEnergy_nonneg hd f
  have hdch1 : d.dchEnergy f ≤ d.pMax / 60 := d.dchEnergy_le hd f
  have hch0 : 0 ≤ d.chEnergy f := d.chEnergy_nonneg hd f
  have hch1 : d.chEnergy f ≤ d.pMax / 60 := d.chEnergy_le hd f
  exact ⟨by linarith, by linarith⟩

/-- Summing the maximum per-minute discharge energy `d.dchEnergy d.p1` (with `p1 < p2`) over the
`60` minutes of an hour recovers the full bid power capacity `d.pMax` (in MWh). -/
theorem sum_fin60_dchEnergy_p1 {d : DroopCurve} (h : d.p1 < d.p2) :
    (∑ _ : Fin 60, d.dchEnergy d.p1) = d.pMax := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d.dchEnergy_p1 h]
  ring

/-- Summing the maximum per-minute charge energy `d.chEnergy d.p4` (with `p3 < p4`) over the `60`
minutes of an hour recovers the full bid power capacity `d.pMax` (in MWh). -/
theorem sum_fin60_chEnergy_p4 {d : DroopCurve} (h : d.p3 < d.p4) :
    (∑ _ : Fin 60, d.chEnergy d.p4) = d.pMax := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d.chEnergy_p4 h]
  ring

end DroopCurve

/-- Summing the per-minute spot energy `spotEnergy eSpot` over the `60` minutes of an hour recovers
the hourly spot bid energy `eSpot`. -/
theorem sum_fin60_spotEnergy (eSpot : ℝ) :
    (∑ _ : Fin 60, spotEnergy eSpot) = eSpot := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, spotEnergy_def]
  ring

/-! ### Nordic FCR-N vs. FCR-D comparative analysis -/

/-- Symmetry of the Nordic FCR-N droop curve around the nominal `50` Hz grid frequency: an
under-frequency deviation `50 - δ` induces the exact same discharge energy as the symmetric
over-frequency deviation `50 + δ` induces in charge energy. -/
theorem fcrNDroop_symm (pMax δ : ℝ) :
    (fcrNDroop pMax).dchEnergy (50 - δ) = (fcrNDroop pMax).chEnergy (50 + δ) := by
  rcases lt_or_ge δ 0 with hlt | h0
  · have hp2 : (fcrNDroop pMax).p2 < 50 - δ := by linarith [fcrNDroop_p2 pMax]
    have hp3 : 50 + δ < (fcrNDroop pMax).p3 := by linarith [fcrNDroop_p3 pMax]
    rw [(fcrNDroop pMax).dchEnergy_of_p2_lt hp2, (fcrNDroop pMax).chEnergy_of_lt_p3 hp3]
  · rcases le_or_gt δ (1 / 10) with h1 | hgt
    · have hd1 : (fcrNDroop pMax).p1 ≤ 50 - δ := by linarith [fcrNDroop_p1 pMax]
      have hd2 : 50 - δ ≤ (fcrNDroop pMax).p2 := by linarith [fcrNDroop_p2 pMax]
      have hc3 : (fcrNDroop pMax).p3 ≤ 50 + δ := by linarith [fcrNDroop_p3 pMax]
      have hc4 : 50 + δ ≤ (fcrNDroop pMax).p4 := by linarith [fcrNDroop_p4 pMax]
      rw [(fcrNDroop pMax).dchEnergy_of_mem_Icc ⟨hd1, hd2⟩,
        (fcrNDroop pMax).chEnergy_of_mem_Icc ⟨hc3, hc4⟩]
      simp only [fcrNDroop_p1, fcrNDroop_p2, fcrNDroop_p3, fcrNDroop_p4, fcrNDroop_pMax]
      ring
    · have hp1 : 50 - δ < (fcrNDroop pMax).p1 := by linarith [fcrNDroop_p1 pMax]
      have hp4 : (fcrNDroop pMax).p4 < 50 + δ := by linarith [fcrNDroop_p4 pMax]
      rw [(fcrNDroop pMax).dchEnergy_of_lt_p1 hp1, (fcrNDroop pMax).chEnergy_of_p4_lt hp4]

/-- At the nominal `50` Hz frequency, the FCR-N discharge requirement vanishes. -/
@[simp, grind =]
theorem fcrNDroop_dchEnergy_fifty (pMax : ℝ) :
    (fcrNDroop pMax).dchEnergy 50 = 0 := by
  have hp12 : (fcrNDroop pMax).p1 < (fcrNDroop pMax).p2 := by
    simp only [fcrNDroop_p1, fcrNDroop_p2]
    norm_num
  simpa using (fcrNDroop pMax).dchEnergy_p2 hp12

/-- At the nominal `50` Hz frequency, the FCR-N charge requirement vanishes. -/
@[simp, grind =]
theorem fcrNDroop_chEnergy_fifty (pMax : ℝ) :
    (fcrNDroop pMax).chEnergy 50 = 0 := by
  simpa using (fcrNDroop pMax).chEnergy_p3

/-- Throughout the normal-operation band and above (`f ≥ 49.9` Hz), the upward FCR-D droop curve
requires zero discharge energy. -/
theorem fcrDDroop_dchEnergy_eq_zero_of_gt_normal {pMax f : ℝ} (hf : 499 / 10 ≤ f) :
    (fcrDDroop pMax).dchEnergy f = 0 := by
  have hp12 : (fcrDDroop pMax).p1 < (fcrDDroop pMax).p2 := by
    simp only [fcrDDroop_p1, fcrDDroop_p2]
    norm_num
  rcases eq_or_lt_of_le hf with rfl | hgt
  · simpa using (fcrDDroop pMax).dchEnergy_p2 hp12
  · exact (fcrDDroop pMax).dchEnergy_of_p2_lt (by simpa using hgt)

/-- Whenever `0 < pMax`, any non-nominal frequency `f ≠ 50` inside the open normal-operation band
`(49.9, 50.1)` activates strictly positive total FCR-N energy response. -/
theorem fcrNDroop_total_pos_of_mem_normal {pMax f : ℝ} (hp : 0 < pMax)
    (hf : f ∈ Set.Ioo (499 / 10) (501 / 10)) (hne : f ≠ 50) :
    0 < (fcrNDroop pMax).dchEnergy f + (fcrNDroop pMax).chEnergy f := by
  have hnd : (fcrNDroop pMax).IsNondegenerate := isNondegenerate_fcrNDroop hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdch : 0 < (fcrNDroop pMax).dchEnergy f := by
      rw [(fcrNDroop pMax).dchEnergy_pos_iff hnd]
      simp only [fcrNDroop_p1, fcrNDroop_p2, Set.mem_Ico]
      exact ⟨hf.1.le, hlt⟩
    have hch : 0 ≤ (fcrNDroop pMax).chEnergy f :=
      (fcrNDroop pMax).chEnergy_nonneg hnd.isOrdered f
    linarith
  · have hch : 0 < (fcrNDroop pMax).chEnergy f := by
      rw [(fcrNDroop pMax).chEnergy_pos_iff hnd]
      simp only [fcrNDroop_p3, fcrNDroop_p4, Set.mem_Ioc]
      exact ⟨hgt, hf.2.le⟩
    have hdch : 0 ≤ (fcrNDroop pMax).dchEnergy f :=
      (fcrNDroop pMax).dchEnergy_nonneg hnd.isOrdered f
    linarith

/-- For `0 ≤ pMax` and `f ≥ 49.9` Hz, the upward FCR-D discharge energy requirement never exceeds
the FCR-N discharge energy requirement. -/
theorem fcrDDroop_dchEnergy_le_fcrNDroop_of_ge_normal {pMax f : ℝ} (hp : 0 ≤ pMax)
    (hf : 499 / 10 ≤ f) :
    (fcrDDroop pMax).dchEnergy f ≤ (fcrNDroop pMax).dchEnergy f := by
  rw [fcrDDroop_dchEnergy_eq_zero_of_gt_normal hf]
  exact (fcrNDroop pMax).dchEnergy_nonneg (isOrdered_fcrNDroop hp) f

/-- In the under-frequency disturbance band `[49.5, 49.9)` (for `0 < pMax`), upward FCR-D activates
strictly positive discharge energy while the modeled FCR-N curve cuts off to zero. -/
theorem fcrDDroop_dchEnergy_pos_of_mem_disturbance {pMax f : ℝ} (hp : 0 < pMax)
    (hf : f ∈ Set.Ico (495 / 10) (499 / 10)) :
    0 < (fcrDDroop pMax).dchEnergy f ∧ (fcrNDroop pMax).dchEnergy f = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(fcrDDroop pMax).dchEnergy_pos_iff (isNondegenerate_fcrDDroop hp)]
    simpa using hf
  · exact (fcrNDroop pMax).dchEnergy_of_lt_p1 (by simpa using hf.2)

/-! ### Market requirement corollaries and benchmark evaluations -/

namespace BessParams

section MarketReqBounds

variable {S H : Type*} {nT : ℕ} {P : BessParams S H nT}

/-- Under `IsWellPosed`, upward discharge and downward charge energy requirements cannot be
simultaneously nonzero for any scenario `s`, minute `t`, and market `m`. -/
theorem reqDch_mul_reqCh_eq_zero (hP : P.IsWellPosed) (s : S) (t : Fin nT) (m : BessMarket) :
    P.reqDch s t m * P.reqCh s t m = 0 := by
  cases m
  · simp only [reqDch_fcrN, reqCh_fcrN]
    exact DroopCurve.dchEnergy_mul_chEnergy_eq_zero hP.droop_fcrN_isOrdered _
  · simp
  · simp
  · simp

/-- Under `IsWellPosed`, every regulation-market discharge requirement (`m ∈ freqMarkets`) is at
most `P.pMax / 60`. -/
theorem reqDch_le_pMax_div_sixty_of_mem_freqMarkets (hP : P.IsWellPosed) (s : S) (t : Fin nT)
    {m : BessMarket} (hm : m ∈ freqMarkets) :
    P.reqDch s t m ≤ P.pMax / 60 := by
  rw [mem_freqMarkets] at hm
  rcases hm with rfl | rfl
  · simp only [reqDch_fcrN, ← hP.droop_fcrN_pMax]
    exact DroopCurve.dchEnergy_le hP.droop_fcrN_isOrdered _
  · simp only [reqDch_fcrD, ← hP.droop_fcrD_pMax]
    exact DroopCurve.dchEnergy_le hP.droop_fcrD_isOrdered _

/-- Under `IsWellPosed`, every per-minute discharge requirement `P.reqDch s t m` is bounded above
by `max P.pMax P.eSpot / 60`. -/
theorem reqDch_le_bound (hP : P.IsWellPosed) (s : S) (t : Fin nT) (m : BessMarket) :
    P.reqDch s t m ≤ max P.pMax P.eSpot / 60 := by
  cases m
  · have hle : P.reqDch s t .fcrN ≤ P.pMax / 60 :=
      P.reqDch_le_pMax_div_sixty_of_mem_freqMarkets hP s t (by simp)
    exact hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
  · have hle : P.reqDch s t .fcrD ≤ P.pMax / 60 :=
      P.reqDch_le_pMax_div_sixty_of_mem_freqMarkets hP s t (by simp)
    exact hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
  · simp only [reqDch_spotDch, spotEnergy_def]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  · simp only [reqDch_spotCh]
    exact div_nonneg (hP.pMax_nonneg.trans (le_max_left _ _)) (by norm_num)

/-- Under `IsWellPosed`, every per-minute charge requirement `P.reqCh s t m` is bounded above by
`max P.pMax P.eSpot / 60`. -/
theorem reqCh_le_bound (hP : P.IsWellPosed) (s : S) (t : Fin nT) (m : BessMarket) :
    P.reqCh s t m ≤ max P.pMax P.eSpot / 60 := by
  cases m
  · simp only [reqCh_fcrN]
    have hle : (P.droop .fcrN).chEnergy (P.freq s t .fcrN) ≤ P.pMax / 60 := by
      rw [← hP.droop_fcrN_pMax]
      exact DroopCurve.chEnergy_le hP.droop_fcrN_isOrdered _
    exact hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
  · simp only [reqCh_fcrD]
    exact div_nonneg (hP.pMax_nonneg.trans (le_max_left _ _)) (by norm_num)
  · simp only [reqCh_spotDch]
    exact div_nonneg (hP.pMax_nonneg.trans (le_max_left _ _)) (by norm_num)
  · simp only [reqCh_spotCh, spotEnergy_def]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)

/-- Under `IsWellPosed`, mutual exclusivity implies that the combined per-minute requirement
`P.reqDch s t m + P.reqCh s t m` is also bounded above by `max P.pMax P.eSpot / 60`. -/
theorem reqDch_add_reqCh_le_bound (hP : P.IsWellPosed) (s : S) (t : Fin nT) (m : BessMarket) :
    P.reqDch s t m + P.reqCh s t m ≤ max P.pMax P.eSpot / 60 := by
  rcases mul_eq_zero.mp (P.reqDch_mul_reqCh_eq_zero hP s t m) with hdch | hch
  · rw [hdch, zero_add]
    exact P.reqCh_le_bound hP s t m
  · rw [hch, add_zero]
    exact P.reqDch_le_bound hP s t m

end MarketReqBounds

end BessParams

/-- Concrete benchmark per-minute energy evaluations (in MWh) for `paperPMax = 9 / 10` MW and
`paperESpot = 2 / 5` MWh at `49.7`, `49.95`, `50.0`, and `50.05` Hz. -/
theorem paper_droop_benchmark_values :
    (fcrDDroop paperPMax).dchEnergy (497 / 10) = 3 / 400 ∧
    (fcrNDroop paperPMax).dchEnergy (497 / 10) = 0 ∧
    (fcrNDroop paperPMax).dchEnergy (4995 / 100) = 3 / 400 ∧
    (fcrDDroop paperPMax).dchEnergy (4995 / 100) = 0 ∧
    (fcrNDroop paperPMax).dchEnergy 50 = 0 ∧
    (fcrNDroop paperPMax).chEnergy 50 = 0 ∧
    (fcrDDroop paperPMax).dchEnergy 50 = 0 ∧
    (fcrNDroop paperPMax).dchEnergy (5005 / 100) = 0 ∧
    (fcrNDroop paperPMax).chEnergy (5005 / 100) = 3 / 400 ∧
    (fcrDDroop paperPMax).dchEnergy (5005 / 100) = 0 ∧
    spotEnergy paperESpot = 1 / 150 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmid : (497 / 10 : ℝ) = ((fcrDDroop paperPMax).p1 + (fcrDDroop paperPMax).p2) / 2 := by
      norm_num [fcrDDroop_p1, fcrDDroop_p2]
    have hp : (fcrDDroop paperPMax).p1 < (fcrDDroop paperPMax).p2 := by
      norm_num [fcrDDroop_p1, fcrDDroop_p2]
    rw [hmid, (fcrDDroop paperPMax).dchEnergy_midpoint hp, fcrDDroop_pMax, paperPMax_def]
    norm_num
  · exact (fcrNDroop paperPMax).dchEnergy_of_lt_p1 (by norm_num [fcrNDroop_p1])
  · have hmid : (4995 / 100 : ℝ) = ((fcrNDroop paperPMax).p1 + (fcrNDroop paperPMax).p2) / 2 := by
      norm_num [fcrNDroop_p1, fcrNDroop_p2]
    have hp : (fcrNDroop paperPMax).p1 < (fcrNDroop paperPMax).p2 := by
      norm_num [fcrNDroop_p1, fcrNDroop_p2]
    rw [hmid, (fcrNDroop paperPMax).dchEnergy_midpoint hp, fcrNDroop_pMax, paperPMax_def]
    norm_num
  · exact fcrDDroop_dchEnergy_eq_zero_of_gt_normal (by norm_num)
  · exact fcrNDroop_dchEnergy_fifty paperPMax
  · exact fcrNDroop_chEnergy_fifty paperPMax
  · exact fcrDDroop_dchEnergy_eq_zero_of_gt_normal (by norm_num)
  · exact (fcrNDroop paperPMax).dchEnergy_of_p2_lt (by norm_num [fcrNDroop_p2])
  · have hmid : (5005 / 100 : ℝ) = ((fcrNDroop paperPMax).p3 + (fcrNDroop paperPMax).p4) / 2 := by
      norm_num [fcrNDroop_p3, fcrNDroop_p4]
    have hp : (fcrNDroop paperPMax).p3 < (fcrNDroop paperPMax).p4 := by
      norm_num [fcrNDroop_p3, fcrNDroop_p4]
    rw [hmid, (fcrNDroop paperPMax).chEnergy_midpoint hp, fcrNDroop_pMax, paperPMax_def]
    norm_num
  · exact fcrDDroop_dchEnergy_eq_zero_of_gt_normal (by norm_num)
  · rw [spotEnergy_def, paperESpot_def]
    norm_num

end Papers.arxiv_2506_08472
