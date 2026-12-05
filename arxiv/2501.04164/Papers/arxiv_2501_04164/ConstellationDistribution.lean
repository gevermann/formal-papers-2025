module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Kaijun
   Cao, Chao Xu, Harald Haas, Lajos Hanzo, "Holographic Metasurface-Based Beamforming for
   Multi-Altitude LEO Satellite Networks", arXiv:2501.04164 (v1),
   https://arxiv.org/abs/2501.04164v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04164.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Distance Distribution of Multi-Altitude LEO Satellites

This module formalizes the ball-shell intersection volume derivation, satellite distance CDF and
PDF, visibility probabilities for single, serving, and interfering satellites, and conditional
interfering-satellite distance PDF of Sections II-A and III-B (`Theorem_1`, `Corollary_1`–`3`,
`Theorem_2`, `Appendix_A`, and `Appendix_B`) of `arXiv:2501.04164v1`.

## Main declarations
- `Papers.arxiv_2501_04164.NetworkGeometry.ballCapArea`,
  `Papers.arxiv_2501_04164.NetworkGeometry.ballShellIntersectionVolume`: horizontal slice area
  and 3D volume $V_{B \cap \Omega'}(d)$ of $B((0,0,R_{\mathrm{e}}), d) \cap \Omega'$
  (`Appendix_A_1`–`5`).
- `Papers.arxiv_2501_04164.NetworkGeometry.distanceCdf`: satellite distance CDF $F_{D'}(d)$
  (`Theorem_1`, `System_Model_9`–`10`).
- `Papers.arxiv_2501_04164.NetworkGeometry.distancePdf`: satellite distance PDF $f_{D'}(d)$
  (`Corollary_1`, `System_Model_11`–`12`).
- `Papers.arxiv_2501_04164.NetworkGeometry.singleSatVisibleProb`,
  `Papers.arxiv_2501_04164.NetworkGeometry.servingSatVisibleProb`,
  `Papers.arxiv_2501_04164.NetworkGeometry.interferingSatVisibleProb`: visibility probabilities
  $P'$, $P_{\mathrm{S}}$, and $P_{\mathrm{I}}$ (`Corollary_2`–`3`, `System_Model_13`–`14`).
- `Papers.arxiv_2501_04164.NetworkGeometry.condInterferingDistancePdf`: conditional PDF
  $f_{D_{\mathrm{I}}' \mid D_0}(d \mid d_0)$ (`Theorem_2`, `System_Model_15`–`16`, `Appendix_B`).

## Source correspondence
- `TAMS.tex` Section II-A (`\label{Theorem_1}`,
  `\label{System_Model_9}`–`\label{System_Model_14}`), Section III-B
  (`\label{Theorem_2}`, `\label{System_Model_15}`–`\label{System_Model_16}`), and Appendices A–B
  (`\label{Appendix_A_1}`–`\label{Appendix_A_6}`).

## Formalization Notes
- In the overlapping-horizon regime $H_2 < \tilde{H}_1$, equations and print $\tilde{H}_2^2$
  instead of $\tilde{H}_2^2 - \tilde{H}_1^2$ on
  $d \in [H_2, \tilde{H}_1)$, causing a jump discontinuity at $d = H_2$. We formalize the exact
  continuous CDF and PDF and prove `source_overlapping_cdf_discontinuous`.
- Equations– omit the support restriction
  $d \ge d_0$ arising from the serving satellite being nearest at distance $d_0$. We include the
  support indicator $d_0 \le d < \tilde{H}_2$ and prove `source_unshifted_condPdf_not_normalized`.
-/

public section

namespace Papers.arxiv_2501_04164

open scoped Real Topology
open MeasureTheory Set Filter

namespace NetworkGeometry

variable (g : NetworkGeometry)

private lemma hasDerivAt_poly4 (a₄ a₃ a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)
      (4 * a₄ * x ^ 3 + 3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁) x := by
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    simpa using (hasDerivAt_id x).fun_pow 4
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_id x).fun_pow 3
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).fun_pow 2
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h0 : HasDerivAt (fun _ : ℝ => a₀) 0 x := hasDerivAt_const x a₀
  convert ((((h4.const_mul a₄).add (h3.const_mul a₃)).add (h2.const_mul a₂)).add
    (h1.const_mul a₁)).add h0 using 1
  ring

private lemma hasDerivAt_poly4_sub2 (a₄ a₃ a₂ a₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => a₄ * t ^ 4 + a₃ * t ^ 3 - a₂ * t ^ 2 + a₀)
      (4 * a₄ * x ^ 3 + 3 * a₃ * x ^ 2 - 2 * a₂ * x) x := by
  convert hasDerivAt_poly4 a₄ a₃ (-a₂) 0 a₀ x using 1
  · ext; ring
  · ring

private lemma hasDerivAt_poly3_sub0 (a₃ a₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => a₃ * t ^ 3 - a₀) (3 * a₃ * x ^ 2) x := by
  convert hasDerivAt_poly4 0 a₃ 0 0 (-a₀) x using 1
  · ext; ring
  · ring

private lemma hasDerivAt_poly4_sub0 (a₄ a₂ a₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => -a₄ * t ^ 4 + a₂ * t ^ 2 - a₀)
      (-4 * a₄ * x ^ 3 + 2 * a₂ * x) x := by
  convert hasDerivAt_poly4 (-a₄) 0 a₂ 0 (-a₀) x using 1
  · ext; ring
  · ring

private lemma hasDerivAt_poly2_sub0 (a₂ a₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => a₂ * t ^ 2 - a₀) (2 * a₂ * x) x := by
  convert hasDerivAt_poly4 0 0 a₂ 0 (-a₀) x using 1
  · ext; ring
  · ring

private lemma not_continuousAt_of_left_jump {f h : ℝ → ℝ} {x₀ : ℝ}
    (hh : ContinuousAt h x₀) (heq : ∀ x < x₀, f x = h x) (hne : h x₀ ≠ f x₀) :
    ¬ ContinuousAt f x₀ := by
  intro hf
  have hlim1 : Tendsto f (𝓝[<] x₀) (𝓝 (h x₀)) := by
    refine (hh.continuousWithinAt.mono Iio_subset_Iic_self).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (heq x hx).symm
  have hlim2 : Tendsto f (𝓝[<] x₀) (𝓝 (f x₀)) :=
    hf.continuousWithinAt.mono Iio_subset_Iic_self
  exact hne (tendsto_nhds_unique hlim1 hlim2)

/-! ### Ball-Shell Intersection Volume (`Appendix_A_1`–`5`) -/

/-- Horizontal cross-sectional area of $B((0, 0, R_{\mathrm{e}}), d) \cap \Omega'$ at height $z$. -/
noncomputable def ballCapArea (d z : ℝ) : ℝ :=
  if z < g.earthRadius ∨ d ≤ 0 then 0
  else
    Real.pi * max 0 (min (max 0 (d ^ 2 - (z - g.earthRadius) ^ 2))
      (max 0 (g.outerRadius ^ 2 - z ^ 2)) - max 0 (g.innerRadius ^ 2 - z ^ 2))

/-- Volume $V_{B \cap \Omega'}(d)$ of the intersection of the ball of radius $d$ centered at the
terrestrial user $(0, 0, R_{\mathrm{e}})$ with the visible orbital shell $\Omega'$
(`Appendix_A_1`–`5`, with corrected overlapping branch). -/
noncomputable def ballShellIntersectionVolume (d : ℝ) : ℝ :=
  if d < g.minAltitude then 0
  else if d < min g.innerHorizonDist g.maxAltitude then
    (Real.pi / (4 * g.earthRadius)) * d ^ 4 + (2 * Real.pi / 3) * d ^ 3 -
      (Real.pi * g.innerHorizonDist ^ 2 / (2 * g.earthRadius)) * d ^ 2 +
      (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
        (12 * g.earthRadius))
  else if g.innerHorizonDist ≤ g.maxAltitude then
    if d < g.maxAltitude then
      (2 * Real.pi / 3) * d ^ 3 -
        (Real.pi * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude) / 3)
    else if d < g.outerHorizonDist then
      -(Real.pi / (4 * g.earthRadius)) * d ^ 4 +
        (Real.pi * g.outerHorizonDist ^ 2 / (2 * g.earthRadius)) * d ^ 2 -
        (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
          4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
          (12 * g.earthRadius))
    else g.visibleShellVolume
  else
    if d < g.innerHorizonDist then
      (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / (2 * g.earthRadius)) * d ^ 2 -
        (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) -
          g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude)) / (12 * g.earthRadius))
    else if d < g.outerHorizonDist then
      -(Real.pi / (4 * g.earthRadius)) * d ^ 4 +
        (Real.pi * g.outerHorizonDist ^ 2 / (2 * g.earthRadius)) * d ^ 2 -
        (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
          4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
          (12 * g.earthRadius))
    else g.visibleShellVolume

lemma ballCapArea_nonneg (d z : ℝ) : 0 ≤ g.ballCapArea d z := by
  unfold ballCapArea
  split_ifs <;> positivity

lemma ballCapArea_mono {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (z : ℝ) :
    g.ballCapArea d₁ z ≤ g.ballCapArea d₂ z := by
  by_cases h1 : z < g.earthRadius ∨ d₁ ≤ 0
  · simp only [ballCapArea, h1, ↓reduceIte]
    split_ifs <;> positivity
  · have h2 : ¬ (z < g.earthRadius ∨ d₂ ≤ 0) := by
      push Not at h1 ⊢
      exact ⟨h1.1, lt_of_lt_of_le h1.2 hd⟩
    simp only [ballCapArea, h1, h2, ↓reduceIte]
    push Not at h1
    have hsq : d₁ ^ 2 ≤ d₂ ^ 2 := by nlinarith [h1.2]
    gcongr

private noncomputable def singleCapSliceArea (H d z : ℝ) : ℝ :=
  if z < g.earthRadius ∨ d ≤ 0 then 0
  else
    Real.pi * min (max 0 (d ^ 2 - (z - g.earthRadius) ^ 2))
      (max 0 ((g.earthRadius + H) ^ 2 - z ^ 2))

private noncomputable def singleCapBallVolume (H d : ℝ) : ℝ :=
  if d ≤ 0 then 0
  else if d < H then (2 * Real.pi / 3) * d ^ 3
  else if d < Real.sqrt (H * (2 * g.earthRadius + H)) then
    -(Real.pi / (4 * g.earthRadius)) * d ^ 4 +
      (Real.pi * (H * (2 * g.earthRadius + H)) / (2 * g.earthRadius)) * d ^ 2 -
      (Real.pi * H ^ 3 * (4 * g.earthRadius + 3 * H) / (12 * g.earthRadius))
  else g.sphericalCapVolume H

private lemma ballCapArea_eq_sub_on_Icc {d z : ℝ}
    (hz : z ∈ Set.Icc g.earthRadius (g.earthRadius + g.maxAltitude)) :
    g.ballCapArea d z =
      g.singleCapSliceArea g.maxAltitude d z - g.singleCapSliceArea g.minAltitude d z := by
  unfold ballCapArea singleCapSliceArea
  have hnotz : ¬ z < g.earthRadius := not_lt.mpr hz.1
  by_cases hd : d ≤ 0
  · simp [hnotz, hd]
  · simp only [hnotz, hd, or_self, ↓reduceIte, innerRadius_def, outerRadius_def]
    set b := max 0 (d ^ 2 - (z - g.earthRadius) ^ 2)
    set a₁ := max 0 ((g.earthRadius + g.minAltitude) ^ 2 - z ^ 2)
    set a₂ := max 0 ((g.earthRadius + g.maxAltitude) ^ 2 - z ^ 2)
    have ha : a₁ ≤ a₂ := by
      refine max_le_max_left 0 ?_
      have hR := g.earthRadius_pos
      have h1 := g.minAltitude_pos
      have hle := g.altitude_le
      nlinarith
    have hsplit : max 0 (min b a₂ - a₁) = min b a₂ - min b a₁ := by
      rcases le_total b a₁ with hba1 | ha1b
      · rw [min_eq_left (hba1.trans ha), min_eq_left hba1, sub_self,
          max_eq_left (sub_nonpos.mpr hba1)]
      · rw [min_eq_right ha1b]
        rcases le_total b a₂ with hba2 | ha2b
        · rw [min_eq_left hba2, max_eq_right (sub_nonneg.mpr ha1b)]
        · rw [min_eq_right ha2b, max_eq_right (sub_nonneg.mpr ha)]
    rw [hsplit, mul_sub]

private lemma continuousOn_singleCapSliceArea (H d : ℝ) :
    ContinuousOn (g.singleCapSliceArea H d)
      (Set.Icc g.earthRadius (g.earthRadius + g.maxAltitude)) := by
  have heq : EqOn (g.singleCapSliceArea H d)
      (fun t => if d ≤ 0 then 0 else Real.pi * min (max 0 (d ^ 2 - (t - g.earthRadius) ^ 2))
        (max 0 ((g.earthRadius + H) ^ 2 - t ^ 2)))
      (Set.Icc g.earthRadius (g.earthRadius + g.maxAltitude)) := by
    intro t ht; unfold singleCapSliceArea; simp [not_lt.mpr ht.1]
  refine ContinuousOn.congr ?_ heq
  split_ifs <;> fun_prop

private lemma intervalIntegrable_singleCapSliceArea (H d : ℝ) :
    IntervalIntegrable (g.singleCapSliceArea H d) volume
      g.earthRadius (g.earthRadius + g.maxAltitude) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [g.maxAltitude_pos])]
  exact (g.continuousOn_singleCapSliceArea H d).integrableOn_Icc

private lemma intervalIntegrable_ballCapArea (d : ℝ) :
    IntervalIntegrable (g.ballCapArea d) volume
      g.earthRadius (g.earthRadius + g.maxAltitude) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [g.maxAltitude_pos])]
  refine ContinuousOn.integrableOn_Icc (ContinuousOn.congr ?_ fun _ hz =>
    g.ballCapArea_eq_sub_on_Icc hz)
  exact (g.continuousOn_singleCapSliceArea g.maxAltitude d).sub
    (g.continuousOn_singleCapSliceArea g.minAltitude d)

private lemma singleCapSliceArea_eq_integral {H d : ℝ} (hH : 0 < H) (hH2 : H ≤ g.maxAltitude) :
    ∫ z in g.earthRadius..(g.earthRadius + g.maxAltitude), g.singleCapSliceArea H d z =
      g.singleCapBallVolume H d := by
  set Re := g.earthRadius
  set H₂ := g.maxAltitude
  set Ht := Real.sqrt (H * (2 * Re + H))
  have hRe : 0 < Re := g.earthRadius_pos
  have hHtsq : Ht ^ 2 = H * (2 * Re + H) := Real.sq_sqrt (by positivity)
  have hHltHt : H < Ht := by
    have hsq : H ^ 2 < Ht ^ 2 := by rw [hHtsq]; nlinarith
    nlinarith [Real.sqrt_nonneg (H * (2 * Re + H))]
  have hanti (a b c₂ c₁ c₀ : ℝ) :
      ∫ z in a..b, (c₂ * z ^ 2 + c₁ * z + c₀) =
        ((c₂ / 3) * b ^ 3 + (c₁ / 2) * b ^ 2 + c₀ * b) -
          ((c₂ / 3) * a ^ 3 + (c₁ / 2) * a ^ 2 + c₀ * a) := by
    have hd : ∀ z ∈ uIcc a b,
        HasDerivAt (fun t : ℝ => 0 * t ^ 4 + (c₂ / 3) * t ^ 3 + (c₁ / 2) * t ^ 2 + c₀ * t + 0)
          (c₂ * z ^ 2 + c₁ * z + c₀) z := by
      intro z _
      convert hasDerivAt_poly4 0 (c₂ / 3) (c₁ / 2) c₀ 0 z using 1
      ring
    have hint : IntervalIntegrable (fun z => c₂ * z ^ 2 + c₁ * z + c₀) volume a b :=
      (by fun_prop : Continuous fun z => c₂ * z ^ 2 + c₁ * z + c₀).intervalIntegrable a b
    simpa [zero_mul, zero_add, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  unfold singleCapBallVolume
  split_ifs with hd0 hdH hdHt
  · have hzero : EqOn (g.singleCapSliceArea H d) (fun _ => (0 : ℝ)) (uIoo Re (Re + H₂)) := by
      intro z _; unfold singleCapSliceArea; simp [hd0]
    rw [intervalIntegral.integral_congr_uIoo hzero, intervalIntegral.integral_zero]
  · push Not at hd0
    have h1 : EqOn (g.singleCapSliceArea H d)
        (fun z => (-Real.pi) * z ^ 2 + (2 * Real.pi * Re) * z +
          Real.pi * (d ^ 2 - Re ^ 2)) (uIoo Re (Re + d)) := by
      intro z hz
      rw [uIoo_of_le (by linarith)] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (le_of_lt hz.1)
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have hb : 0 ≤ d ^ 2 - (z - Re) ^ 2 := by nlinarith [hz.1, hz.2]
      have hbo : d ^ 2 - (z - Re) ^ 2 ≤ (Re + H) ^ 2 - z ^ 2 := by
        have : 2 * Re * (z - Re) ≤ Ht ^ 2 - d ^ 2 := by rw [hHtsq]; nlinarith [hz.2]
        linarith [show (Re + H) ^ 2 - z ^ 2 - (d ^ 2 - (z - Re) ^ 2) =
          Ht ^ 2 - d ^ 2 - 2 * Re * (z - Re) by rw [hHtsq]; ring]
      rw [max_eq_right hb, max_eq_right (hb.trans hbo), min_eq_left hbo]
      ring
    have h2 : EqOn (g.singleCapSliceArea H d) (fun z => 0 * z ^ 2 + 0 * z + 0)
        (uIoo (Re + d) (Re + H₂)) := by
      intro z hz
      rw [uIoo_of_le (by linarith)] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (by linarith [hz.1])
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have hb : d ^ 2 - (z - Re) ^ 2 ≤ 0 := by nlinarith [hz.1]
      rw [max_eq_left hb, min_eq_left (le_max_left _ _), mul_zero]
      ring
    have hi1 : IntervalIntegrable (g.singleCapSliceArea H d) volume Re (Re + d) :=
      ((by fun_prop : Continuous fun z : ℝ => (-Real.pi) * z ^ 2 + (2 * Real.pi * Re) * z +
        Real.pi * (d ^ 2 - Re ^ 2)).intervalIntegrable _ _).congr_uIoo h1.symm
    have hi2 : IntervalIntegrable (g.singleCapSliceArea H d) volume (Re + d) (Re + H₂) :=
      ((by fun_prop : Continuous fun z : ℝ => (0 : ℝ) * z ^ 2 + 0 * z + 0).intervalIntegrable
        _ _).congr_uIoo h2.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_uIoo h1, intervalIntegral.integral_congr_uIoo h2,
      hanti, hanti]
    ring
  · push Not at hd0 hdH
    set zStar := Re + (Ht ^ 2 - d ^ 2) / (2 * Re)
    have hzStar_gt : Re < zStar := by
      have : 0 < (Ht ^ 2 - d ^ 2) / (2 * Re) := div_pos (by nlinarith) (by linarith)
      linarith
    have hzStar_le : zStar ≤ Re + H := by
      have : (Ht ^ 2 - d ^ 2) / (2 * Re) ≤ H := by
        rw [div_le_iff₀ (by linarith), hHtsq]; nlinarith
      linarith
    have h1 : EqOn (g.singleCapSliceArea H d)
        (fun z => (-Real.pi) * z ^ 2 + (2 * Real.pi * Re) * z +
          Real.pi * (d ^ 2 - Re ^ 2)) (uIoo Re zStar) := by
      intro z hz
      rw [uIoo_of_le hzStar_gt.le] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (le_of_lt hz.1)
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have hzr : 2 * Re * (z - Re) ≤ Ht ^ 2 - d ^ 2 := by
        have := hz.2.le; dsimp [zStar] at this
        have : z - Re ≤ (Ht ^ 2 - d ^ 2) / (2 * Re) := by linarith
        rwa [le_div_iff₀ (by linarith), mul_comm] at this
      have hb : 0 ≤ d ^ 2 - (z - Re) ^ 2 := by
        have : z - Re ≤ H := by linarith [hz.2, hzStar_le]
        nlinarith [hz.1]
      have hbo : d ^ 2 - (z - Re) ^ 2 ≤ (Re + H) ^ 2 - z ^ 2 := by
        linarith [show (Re + H) ^ 2 - z ^ 2 - (d ^ 2 - (z - Re) ^ 2) =
          Ht ^ 2 - d ^ 2 - 2 * Re * (z - Re) by rw [hHtsq]; ring]
      rw [max_eq_right hb, max_eq_right (hb.trans hbo), min_eq_left hbo]
      ring
    have h2 : EqOn (g.singleCapSliceArea H d)
        (fun z => (-Real.pi) * z ^ 2 + 0 * z + Real.pi * (Re + H) ^ 2)
        (uIoo zStar (Re + H)) := by
      intro z hz
      rw [uIoo_of_le hzStar_le] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (by linarith [hz.1, hzStar_gt])
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have hzr : Ht ^ 2 - d ^ 2 ≤ 2 * Re * (z - Re) := by
        have := hz.1.le; dsimp [zStar] at this
        have : (Ht ^ 2 - d ^ 2) / (2 * Re) ≤ z - Re := by linarith
        rwa [div_le_iff₀ (by linarith), mul_comm] at this
      have ho : 0 ≤ (Re + H) ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2, hzStar_gt]
      have hob : (Re + H) ^ 2 - z ^ 2 ≤ d ^ 2 - (z - Re) ^ 2 := by
        linarith [show (Re + H) ^ 2 - z ^ 2 - (d ^ 2 - (z - Re) ^ 2) =
          Ht ^ 2 - d ^ 2 - 2 * Re * (z - Re) by rw [hHtsq]; ring]
      rw [max_eq_right ho, max_eq_right (ho.trans hob), min_eq_right hob]
      ring
    have h3 : EqOn (g.singleCapSliceArea H d) (fun z => 0 * z ^ 2 + 0 * z + 0)
        (uIoo (Re + H) (Re + H₂)) := by
      intro z hz
      rw [uIoo_of_le (by linarith)] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (by linarith [hz.1])
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have ho : (Re + H) ^ 2 - z ^ 2 ≤ 0 := by nlinarith [hz.1]
      rw [max_eq_left ho, min_eq_right (le_max_left _ _), mul_zero]
      ring
    have hi1 : IntervalIntegrable (g.singleCapSliceArea H d) volume Re zStar :=
      ((by fun_prop : Continuous fun z : ℝ => (-Real.pi) * z ^ 2 + (2 * Real.pi * Re) * z +
        Real.pi * (d ^ 2 - Re ^ 2)).intervalIntegrable _ _).congr_uIoo h1.symm
    have hi2 : IntervalIntegrable (g.singleCapSliceArea H d) volume zStar (Re + H) :=
      ((by fun_prop : Continuous fun z : ℝ => (-Real.pi) * z ^ 2 + 0 * z +
        Real.pi * (Re + H) ^ 2).intervalIntegrable _ _).congr_uIoo h2.symm
    have hi3 : IntervalIntegrable (g.singleCapSliceArea H d) volume (Re + H) (Re + H₂) :=
      ((by fun_prop : Continuous fun z : ℝ => (0 : ℝ) * z ^ 2 + 0 * z + 0).intervalIntegrable
        _ _).congr_uIoo h3.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_uIoo h1, intervalIntegral.integral_congr_uIoo h2,
      intervalIntegral.integral_congr_uIoo h3, hanti, hanti, hanti]
    dsimp [zStar]
    rw [hHtsq]
    dsimp only [Re]
    have hRe_ne : g.earthRadius ≠ 0 := ne_of_gt hRe
    field_simp [hRe_ne]
    ring
  · push Not at hd0 hdH hdHt
    have h1 : EqOn (g.singleCapSliceArea H d)
        (fun z => (-Real.pi) * z ^ 2 + 0 * z + Real.pi * (Re + H) ^ 2)
        (uIoo Re (Re + H)) := by
      intro z hz
      rw [uIoo_of_le (by linarith)] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (le_of_lt hz.1)
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have ho : 0 ≤ (Re + H) ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hob : (Re + H) ^ 2 - z ^ 2 ≤ d ^ 2 - (z - Re) ^ 2 := by
        have : Ht ^ 2 ≤ d ^ 2 := by nlinarith [Real.sqrt_nonneg (H * (2 * Re + H))]
        have hdiff : (Re + H) ^ 2 - z ^ 2 - (d ^ 2 - (z - Re) ^ 2) =
            Ht ^ 2 - d ^ 2 - 2 * Re * (z - Re) := by rw [hHtsq]; ring
        nlinarith [hz.1]
      rw [max_eq_right ho, max_eq_right (ho.trans hob), min_eq_right hob]
      ring
    have h2 : EqOn (g.singleCapSliceArea H d) (fun z => 0 * z ^ 2 + 0 * z + 0)
        (uIoo (Re + H) (Re + H₂)) := by
      intro z hz
      rw [uIoo_of_le (by linarith)] at hz
      unfold singleCapSliceArea
      have hnotz : ¬ z < g.earthRadius := not_lt.mpr (by linarith [hz.1])
      have hnotd : ¬ d ≤ 0 := not_le.mpr hd0
      simp only [hnotz, hnotd, or_self, ↓reduceIte]
      have ho : (Re + H) ^ 2 - z ^ 2 ≤ 0 := by nlinarith [hz.1]
      rw [max_eq_left ho, min_eq_right (le_max_left _ _), mul_zero]
      ring
    have hi1 : IntervalIntegrable (g.singleCapSliceArea H d) volume Re (Re + H) :=
      ((by fun_prop : Continuous fun z : ℝ => (-Real.pi) * z ^ 2 + 0 * z +
        Real.pi * (Re + H) ^ 2).intervalIntegrable _ _).congr_uIoo h1.symm
    have hi2 : IntervalIntegrable (g.singleCapSliceArea H d) volume (Re + H) (Re + H₂) :=
      ((by fun_prop : Continuous fun z : ℝ => (0 : ℝ) * z ^ 2 + 0 * z + 0).intervalIntegrable
        _ _).congr_uIoo h2.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_uIoo h1, intervalIntegral.integral_congr_uIoo h2,
      hanti, hanti, sphericalCapVolume_def]
    ring

private lemma singleCapBallVolume_continuous {H : ℝ} (hH : 0 < H) :
    Continuous (g.singleCapBallVolume H) := by
  set Re := g.earthRadius
  set Ht := Real.sqrt (H * (2 * Re + H))
  have hRe : 0 < Re := g.earthRadius_pos
  have hHtsq : Ht ^ 2 = H * (2 * Re + H) := Real.sq_sqrt (by positivity)
  have hHltHt : H < Ht := by
    have hsq : H ^ 2 < Ht ^ 2 := by rw [hHtsq]; nlinarith
    nlinarith [Real.sqrt_nonneg (H * (2 * Re + H))]
  have hRe_ne : Re ≠ 0 := ne_of_gt hRe
  have hc1 : Continuous (fun d : ℝ => if d ≤ 0 then (0 : ℝ) else (2 * Real.pi / 3) * d ^ 3) := by
    refine Continuous.if (fun x hx => ?_) continuous_const (by fun_prop)
    change x ∈ frontier (Set.Iic (0 : ℝ)) at hx
    rw [frontier_Iic, mem_singleton_iff] at hx
    subst hx; ring
  have hc2 : Continuous (fun d : ℝ =>
      if d < H then (if d ≤ 0 then (0 : ℝ) else (2 * Real.pi / 3) * d ^ 3)
      else -(Real.pi / (4 * Re)) * d ^ 4 +
        (Real.pi * (H * (2 * Re + H)) / (2 * Re)) * d ^ 2 -
        (Real.pi * H ^ 3 * (4 * Re + 3 * H) / (12 * Re))) := by
    refine Continuous.if (fun x hx => ?_) hc1 (by fun_prop)
    change x ∈ frontier (Set.Iio H) at hx
    rw [frontier_Iio, mem_singleton_iff] at hx
    subst hx
    rw [ite_eq_right (not_le.mpr hH)]
    field_simp [hRe_ne]; ring
  have heq : g.singleCapBallVolume H =
      (fun d : ℝ => if d < Ht then
        (if d < H then (if d ≤ 0 then 0 else (2 * Real.pi / 3) * d ^ 3)
         else -(Real.pi / (4 * Re)) * d ^ 4 +
           (Real.pi * (H * (2 * Re + H)) / (2 * Re)) * d ^ 2 -
           (Real.pi * H ^ 3 * (4 * Re + 3 * H) / (12 * Re)))
      else g.sphericalCapVolume H) := by
    ext d; unfold singleCapBallVolume; dsimp only [Re, Ht]; split_ifs <;> linarith
  rw [heq]
  refine Continuous.if (fun x hx => ?_) hc2 continuous_const
  change x ∈ frontier (Set.Iio Ht) at hx
  rw [frontier_Iio, mem_singleton_iff] at hx
  subst hx
  rw [ite_eq_right (not_lt.mpr hHltHt.le), sphericalCapVolume_def]
  have hHt4 : Ht ^ 4 = (Ht ^ 2) ^ 2 := by ring
  rw [hHt4, hHtsq]
  dsimp only [Re]
  have hRe_ne' : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  field_simp [hRe_ne']
  ring

private lemma ballShellIntersectionVolume_eq_singleCap_sub (d : ℝ) :
    g.ballShellIntersectionVolume d =
      g.singleCapBallVolume g.maxAltitude d - g.singleCapBallVolume g.minAltitude d := by
  unfold ballShellIntersectionVolume singleCapBallVolume
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  have h1_pos := g.minAltitude_pos
  have h2_pos := g.maxAltitude_pos
  have h1_lt := g.minAltitude_lt_innerHorizonDist
  have h2_lt := g.maxAltitude_lt_outerHorizonDist
  have hle := g.altitude_le
  have hht_le := g.innerHorizonDist_le_outerHorizonDist
  rw [visibleShellVolume_def, sphericalCapVolume_def, sphericalCapVolume_def,
    g.innerHorizonDist_sq, g.outerHorizonDist_sq]
  rcases le_total g.innerHorizonDist g.maxAltitude with hreg | hreg
  · rw [min_eq_left hreg, ite_eq_left hreg]
    rw [innerHorizonDist_def] at h1_lt hht_le hreg ⊢
    rw [outerHorizonDist_def] at h2_lt hht_le ⊢
    split_ifs <;> try linarith
    field_simp [hRe]
    ring
  · rw [min_eq_right hreg]
    rw [innerHorizonDist_def] at h1_lt hht_le hreg ⊢
    rw [outerHorizonDist_def] at h2_lt hht_le ⊢
    split_ifs <;> try linarith
    all_goals field_simp [hRe]
    all_goals ring

/-- `Appendix_A_1`–`5`: `ballShellIntersectionVolume g d` equals the 1D horizontal-slice integral
of $B((0, 0, R_{\mathrm{e}}), d) \cap \Omega'$ across
$z \in [R_{\mathrm{e}}, R_{\mathrm{e}} + H_2]$. -/
theorem ballShellIntersectionVolume_eq_integral (d : ℝ) :
    g.ballShellIntersectionVolume d =
      ∫ z in g.earthRadius..(g.earthRadius + g.maxAltitude), g.ballCapArea d z := by
  have hcongr : EqOn (g.ballCapArea d)
      (fun z => g.singleCapSliceArea g.maxAltitude d z - g.singleCapSliceArea g.minAltitude d z)
      (uIcc g.earthRadius (g.earthRadius + g.maxAltitude)) := by
    intro z hz
    rw [uIcc_of_le (by linarith [g.maxAltitude_pos])] at hz
    exact g.ballCapArea_eq_sub_on_Icc hz
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (g.intervalIntegrable_singleCapSliceArea g.maxAltitude d)
      (g.intervalIntegrable_singleCapSliceArea g.minAltitude d),
    g.singleCapSliceArea_eq_integral g.maxAltitude_pos le_rfl,
    g.singleCapSliceArea_eq_integral g.minAltitude_pos g.altitude_le,
    g.ballShellIntersectionVolume_eq_singleCap_sub]

/-- Continuity of the ball-shell intersection volume $V_{B \cap \Omega'}(d)$ across all
$d \in \mathbb{R}$. -/
theorem ballShellIntersectionVolume_continuous : Continuous g.ballShellIntersectionVolume := by
  have heq : g.ballShellIntersectionVolume =
      fun d => g.singleCapBallVolume g.maxAltitude d - g.singleCapBallVolume g.minAltitude d :=
    funext g.ballShellIntersectionVolume_eq_singleCap_sub
  rw [heq]
  exact (g.singleCapBallVolume_continuous g.maxAltitude_pos).sub
    (g.singleCapBallVolume_continuous g.minAltitude_pos)

/-- Monotonicity of the ball-shell intersection volume $V_{B \cap \Omega'}(d)$ in $d$. -/
theorem ballShellIntersectionVolume_monotone : Monotone g.ballShellIntersectionVolume := by
  intro d₁ d₂ hd
  rw [g.ballShellIntersectionVolume_eq_integral d₁, g.ballShellIntersectionVolume_eq_integral d₂]
  exact intervalIntegral.integral_mono_on (by linarith [g.maxAltitude_pos])
    (g.intervalIntegrable_ballCapArea d₁) (g.intervalIntegrable_ballCapArea d₂)
    fun z _ => g.ballCapArea_mono hd z

lemma ballShellIntersectionVolume_eq_zero_of_le {d : ℝ} (hd : d ≤ g.minAltitude) :
    g.ballShellIntersectionVolume d = 0 := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · unfold ballShellIntersectionVolume; simp [hlt]
  · rw [ballShellIntersectionVolume_eq_singleCap_sub]
    rcases eq_or_lt_of_le g.altitude_le with heq | hlt
    · simp [heq]
    · rw [singleCapBallVolume, singleCapBallVolume]
      have h1 := g.minAltitude_pos
      have h2 := g.maxAltitude_pos
      have hlt1 := g.minAltitude_lt_innerHorizonDist
      have hlt2 := g.maxAltitude_lt_outerHorizonDist
      have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
      rw [innerHorizonDist_def] at hlt1
      rw [outerHorizonDist_def] at hlt2
      split_ifs <;> try linarith
      field_simp [hRe]; ring

lemma ballShellIntersectionVolume_eq_visibleShellVolume_of_ge {d : ℝ}
    (hd : g.outerHorizonDist ≤ d) :
    g.ballShellIntersectionVolume d = g.visibleShellVolume := by
  unfold ballShellIntersectionVolume
  have h1 := g.minAltitude_pos
  have h1_lt := g.minAltitude_lt_innerHorizonDist
  have h2_lt := g.maxAltitude_lt_outerHorizonDist
  have hht := g.innerHorizonDist_le_outerHorizonDist
  have hmin := min_le_left g.innerHorizonDist g.maxAltitude
  split_ifs <;> linarith

lemma ballShellIntersectionVolume_nonneg (d : ℝ) : 0 ≤ g.ballShellIntersectionVolume d := by
  rcases le_total d g.minAltitude with hd | hd
  · rw [g.ballShellIntersectionVolume_eq_zero_of_le hd]
  · rw [← g.ballShellIntersectionVolume_eq_zero_of_le le_rfl]
    exact g.ballShellIntersectionVolume_monotone hd

lemma ballShellIntersectionVolume_le_visibleShellVolume (d : ℝ) :
    g.ballShellIntersectionVolume d ≤ g.visibleShellVolume := by
  rcases le_total d g.outerHorizonDist with hd | hd
  · rw [← g.ballShellIntersectionVolume_eq_visibleShellVolume_of_ge le_rfl]
    exact g.ballShellIntersectionVolume_monotone hd
  · rw [g.ballShellIntersectionVolume_eq_visibleShellVolume_of_ge hd]

/-! ### Satellite Distance CDF (`Theorem_1`, `System_Model_9`–`10`) -/

/-- Cumulative distribution function $F_{D'}(d) = V_{B \cap \Omega'}(d) / V'$ of the distance
from any satellite in the visible shell $\Omega'$ to the terrestrial user (`Theorem_1`). -/
noncomputable def distanceCdf (d : ℝ) : ℝ :=
  g.ballShellIntersectionVolume d / g.visibleShellVolume

lemma distanceCdf_def (d : ℝ) :
    g.distanceCdf d = g.ballShellIntersectionVolume d / g.visibleShellVolume := by rfl

lemma distanceCdf_eq_zero_of_le {d : ℝ} (hd : d ≤ g.minAltitude) : g.distanceCdf d = 0 := by
  rw [distanceCdf_def, g.ballShellIntersectionVolume_eq_zero_of_le hd, zero_div]

lemma distanceCdf_eq_one_of_ge {d : ℝ} (hlt : g.minAltitude < g.maxAltitude)
    (hd : g.outerHorizonDist ≤ d) : g.distanceCdf d = 1 := by
  rw [distanceCdf_def, g.ballShellIntersectionVolume_eq_visibleShellVolume_of_ge hd,
    div_self (ne_of_gt (g.visibleShellVolume_pos hlt))]

/-- Continuity of the distance CDF $F_{D'}(d)$ on $\mathbb{R}$. -/
theorem distanceCdf_continuous : Continuous g.distanceCdf :=
  g.ballShellIntersectionVolume_continuous.div_const _

/-- Monotonicity of the distance CDF $F_{D'}(d)$ on $\mathbb{R}$. -/
theorem distanceCdf_monotone : Monotone g.distanceCdf :=
  g.ballShellIntersectionVolume_monotone.div_const
    (by rcases eq_or_lt_of_le g.altitude_le with heq | hlt
        · simp [visibleShellVolume_def, heq]
        · exact le_of_lt (g.visibleShellVolume_pos hlt))

lemma distanceCdf_nonneg (d : ℝ) : 0 ≤ g.distanceCdf d :=
  div_nonneg (g.ballShellIntersectionVolume_nonneg d)
    (by rcases eq_or_lt_of_le g.altitude_le with heq | hlt
        · simp [visibleShellVolume_def, heq]
        · exact le_of_lt (g.visibleShellVolume_pos hlt))

lemma distanceCdf_le_one (d : ℝ) : g.distanceCdf d ≤ 1 := by
  rcases eq_or_lt_of_le g.altitude_le with heq | hlt
  · simp [distanceCdf_def, visibleShellVolume_def, heq]
  · rw [distanceCdf_def, div_le_one (g.visibleShellVolume_pos hlt)]
    exact g.ballShellIntersectionVolume_le_visibleShellVolume d

lemma distanceCdf_lt_one_of_lt {d : ℝ} (hlt : g.minAltitude < g.maxAltitude)
    (hd : d < g.outerHorizonDist) : g.distanceCdf d < 1 := by
  rw [distanceCdf_def, div_lt_one (g.visibleShellVolume_pos hlt)]
  have hht1_lt_ht2 : g.innerHorizonDist < g.outerHorizonDist := by
    have hsq : g.innerHorizonDist ^ 2 < g.outerHorizonDist ^ 2 := by
      rw [g.innerHorizonDist_sq, g.outerHorizonDist_sq]
      nlinarith [g.earthRadius_pos, g.minAltitude_pos]
    nlinarith [g.innerHorizonDist_nonneg, g.outerHorizonDist_nonneg]
  set d' := max (max d g.innerHorizonDist) g.maxAltitude
  have hd_le_d' : d ≤ d' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hht1_le_d' : g.innerHorizonDist ≤ d' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hH2_le_d' : g.maxAltitude ≤ d' := le_max_right _ _
  have hd'_lt_ht2 : d' < g.outerHorizonDist :=
    max_lt (max_lt hd hht1_lt_ht2) g.maxAltitude_lt_outerHorizonDist
  have hlt2 : g.ballShellIntersectionVolume d' < g.visibleShellVolume := by
    rw [ballShellIntersectionVolume_eq_singleCap_sub]
    have hRe := g.earthRadius_pos
    have h1 := g.minAltitude_pos
    have h2 := g.maxAltitude_pos
    have h1_lt := g.minAltitude_lt_innerHorizonDist
    have h1_eq : g.singleCapBallVolume g.minAltitude d' = g.sphericalCapVolume g.minAltitude := by
      unfold singleCapBallVolume
      have hsqrt_le : Real.sqrt (g.minAltitude * (2 * g.earthRadius + g.minAltitude)) ≤ d' := by
        simpa only [innerHorizonDist_def] using hht1_le_d'
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (not_lt.mpr hsqrt_le)]
    have h2_lt : g.singleCapBallVolume g.maxAltitude d' < g.sphericalCapVolume g.maxAltitude := by
      unfold singleCapBallVolume
      have hd'_lt_sqrt : d' < Real.sqrt (g.maxAltitude * (2 * g.earthRadius + g.maxAltitude)) := by
        simpa only [outerHorizonDist_def] using hd'_lt_ht2
      rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hH2_le_d'), ite_eq_left hd'_lt_sqrt,
        sphericalCapVolume_def]
      have hsq : g.outerHorizonDist ^ 2 = g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) :=
        g.outerHorizonDist_sq
      have hd'_pos : 0 ≤ d' := le_trans h2.le hH2_le_d'
      have hdiff : 0 < g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) - d' ^ 2 := by
        have hlt_sq : d' ^ 2 < g.outerHorizonDist ^ 2 := by
          nlinarith [g.outerHorizonDist_nonneg]
        linarith
      have hsub : (Real.pi / 3) * g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
          (-(Real.pi / (4 * g.earthRadius)) * d' ^ 4 +
            (Real.pi * (g.maxAltitude * (2 * g.earthRadius + g.maxAltitude)) /
              (2 * g.earthRadius)) * d' ^ 2 -
            (Real.pi * g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) /
              (12 * g.earthRadius))) =
          Real.pi * (g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) - d' ^ 2) ^ 2 /
            (4 * g.earthRadius) := by
        field_simp [ne_of_gt hRe]; ring
      have hpos : 0 < Real.pi * (g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) - d' ^ 2) ^ 2 /
          (4 * g.earthRadius) := by positivity
      linarith
    rw [visibleShellVolume_def]; linarith
  exact (g.ballShellIntersectionVolume_monotone hd_le_d').trans_lt hlt2

lemma distanceCdf_pos_of_gt {d : ℝ} (hlt : g.minAltitude < g.maxAltitude)
    (hd : g.minAltitude < d) : 0 < g.distanceCdf d := by
  rw [distanceCdf_def, div_pos_iff_of_pos_right (g.visibleShellVolume_pos hlt)]
  set m := min d (min g.innerHorizonDist g.maxAltitude)
  set d' := (g.minAltitude + m) / 2
  have hm : g.minAltitude < m := lt_min hd (lt_min g.minAltitude_lt_innerHorizonDist hlt)
  have hd'_gt : g.minAltitude < d' := by dsimp [d']; linarith
  have hd'_lt_m : d' < m := by dsimp [d']; linarith
  have hd'_le_d : d' ≤ d := le_of_lt (lt_of_lt_of_le hd'_lt_m (min_le_left _ _))
  have hd'_lt_min : d' < min g.innerHorizonDist g.maxAltitude :=
    lt_of_lt_of_le hd'_lt_m (min_le_right _ _)
  have hval : 0 < g.ballShellIntersectionVolume d' := by
    unfold ballShellIntersectionVolume
    rw [ite_eq_right (not_lt.mpr hd'_gt.le), ite_eq_left hd'_lt_min]
    have hRe := g.earthRadius_pos
    have h1 := g.minAltitude_pos
    have hsq := g.innerHorizonDist_sq
    have hfac :
        (Real.pi / (4 * g.earthRadius)) * d' ^ 4 + (2 * Real.pi / 3) * d' ^ 3 -
          (Real.pi * g.innerHorizonDist ^ 2 / (2 * g.earthRadius)) * d' ^ 2 +
          (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
            (12 * g.earthRadius)) =
        (Real.pi / (12 * g.earthRadius)) * (d' - g.minAltitude) ^ 2 *
          (3 * d' ^ 2 + (8 * g.earthRadius + 6 * g.minAltitude) * d' +
            (4 * g.earthRadius + 3 * g.minAltitude) * g.minAltitude) := by
      rw [hsq]; field_simp [ne_of_gt hRe]; ring
    rw [hfac]
    have hdsub : 0 < d' - g.minAltitude := sub_pos.mpr hd'_gt
    have hd'0 : 0 < d' := lt_trans h1 hd'_gt
    have hpi : 0 < Real.pi / (12 * g.earthRadius) := by positivity
    positivity
  exact hval.trans_le (g.ballShellIntersectionVolume_monotone hd'_le_d)

/-- `Theorem_1` (`System_Model_9`): explicit piecewise distance CDF $F_{D'}(d)$ in the
non-overlapping horizon regime $\tilde{H}_1 \le H_2$. -/
theorem distanceCdf_nonoverlapping (hreg : g.innerHorizonDist ≤ g.maxAltitude) (d : ℝ) :
    g.distanceCdf d =
      if d < g.minAltitude then 0
      else if d < g.innerHorizonDist then
        (Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * d ^ 4 +
          (2 * Real.pi / (3 * g.visibleShellVolume)) * d ^ 3 -
          (Real.pi * g.minAltitude * (2 * g.earthRadius + g.minAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 +
          (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
            (12 * g.earthRadius * g.visibleShellVolume))
      else if d < g.maxAltitude then
        (2 * Real.pi / (3 * g.visibleShellVolume)) * d ^ 3 -
          (Real.pi * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude) /
            (3 * g.visibleShellVolume))
      else if d < g.outerHorizonDist then
        -(Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * d ^ 4 +
          (Real.pi * g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 -
          (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
            4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
            (12 * g.earthRadius * g.visibleShellVolume))
      else 1 := by
  have hlt : g.minAltitude < g.maxAltitude := lt_of_lt_of_le g.minAltitude_lt_innerHorizonDist hreg
  have hV : g.visibleShellVolume ≠ 0 := ne_of_gt (g.visibleShellVolume_pos hlt)
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  have hmin : min g.innerHorizonDist g.maxAltitude = g.innerHorizonDist := min_eq_left hreg
  rw [distanceCdf_def, ballShellIntersectionVolume, hmin, ite_eq_left hreg,
    g.innerHorizonDist_sq, g.outerHorizonDist_sq]
  split_ifs
  · simp
  · field_simp [hRe, hV]
  · field_simp [hV]
  · field_simp [hRe, hV]
  · exact div_self hV

/-- `Theorem_1` (repaired `System_Model_10`): explicit piecewise distance CDF $F_{D'}(d)$ in the
overlapping horizon regime $H_2 < \tilde{H}_1$. -/
theorem distanceCdf_overlapping (hreg : g.maxAltitude < g.innerHorizonDist)
    (hlt : g.minAltitude < g.maxAltitude) (d : ℝ) :
    g.distanceCdf d =
      if d < g.minAltitude then 0
      else if d < g.maxAltitude then
        (Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * d ^ 4 +
          (2 * Real.pi / (3 * g.visibleShellVolume)) * d ^ 3 -
          (Real.pi * g.minAltitude * (2 * g.earthRadius + g.minAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 +
          (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
            (12 * g.earthRadius * g.visibleShellVolume))
      else if d < g.innerHorizonDist then
        (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
          (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 -
          (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) -
            g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude)) /
            (12 * g.earthRadius * g.visibleShellVolume))
      else if d < g.outerHorizonDist then
        -(Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * d ^ 4 +
          (Real.pi * g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 -
          (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
            4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
            (12 * g.earthRadius * g.visibleShellVolume))
      else 1 := by
  have hV : g.visibleShellVolume ≠ 0 := ne_of_gt (g.visibleShellVolume_pos hlt)
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  have hmin : min g.innerHorizonDist g.maxAltitude = g.maxAltitude := min_eq_right hreg.le
  rw [distanceCdf_def, ballShellIntersectionVolume, hmin, ite_eq_right (not_le.mpr hreg),
    g.innerHorizonDist_sq, g.outerHorizonDist_sq]
  split_ifs
  · simp
  · field_simp [hRe, hV]
  · field_simp [hRe, hV]
  · field_simp [hRe, hV]
  · exact div_self hV

/-- Verbatim overlapping-regime CDF formula printed in `System_Model_10`, omitting $-\tilde{H}_1^2$
from the $d^2$ coefficient on $[H_2, \tilde{H}_1)$. -/
noncomputable def paperSourceOverlappingCdf (d : ℝ) : ℝ :=
  if d < g.minAltitude then 0
  else if d < g.maxAltitude then
    (Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * d ^ 4 +
      (2 * Real.pi / (3 * g.visibleShellVolume)) * d ^ 3 -
      (Real.pi * g.minAltitude * (2 * g.earthRadius + g.minAltitude) /
        (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 +
      (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
        (12 * g.earthRadius * g.visibleShellVolume))
  else if d < g.innerHorizonDist then
    (Real.pi * g.outerHorizonDist ^ 2 / (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 -
      (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) -
        g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude)) /
        (12 * g.earthRadius * g.visibleShellVolume))
  else if d < g.outerHorizonDist then
    -(Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * d ^ 4 +
      (Real.pi * g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) /
        (2 * g.earthRadius * g.visibleShellVolume)) * d ^ 2 -
      (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
        4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
        (12 * g.earthRadius * g.visibleShellVolume))
  else 1

/-- Disproof showing that the verbatim formula (`System_Model_10`) is discontinuous at $d = H_2$
in the overlapping regime $H_2 < \tilde{H}_1$ (witnessed at
$R_{\mathrm{e}} = 10, H_1 = 3, H_2 = 5$). -/
theorem source_overlapping_cdf_discontinuous :
    ∃ g : NetworkGeometry, g.maxAltitude < g.innerHorizonDist ∧
      ¬ ContinuousAt g.paperSourceOverlappingCdf g.maxAltitude := by
  let g : NetworkGeometry :=
    { earthRadius := 10, minAltitude := 3, maxAltitude := 5,
      earthRadius_pos := by norm_num, minAltitude_pos := by norm_num,
      altitude_le := by norm_num }
  have hreg : g.maxAltitude < g.innerHorizonDist := by
    have hsq : g.maxAltitude ^ 2 < g.innerHorizonDist ^ 2 := by
      rw [g.innerHorizonDist_sq]; norm_num [g]
    nlinarith [g.innerHorizonDist_nonneg]
  have hlt : g.minAltitude < g.maxAltitude := by norm_num [g]
  refine ⟨g, hreg, ?_⟩
  refine not_continuousAt_of_left_jump g.distanceCdf_continuous.continuousAt (fun d hd => ?_) ?_
  · rw [g.distanceCdf_overlapping hreg hlt d]
    unfold paperSourceOverlappingCdf
    split_ifs <;> rfl
  · have hjump : g.paperSourceOverlappingCdf g.maxAltitude - g.distanceCdf g.maxAltitude =
        (Real.pi * g.innerHorizonDist ^ 2 / (2 * g.earthRadius * g.visibleShellVolume)) *
          g.maxAltitude ^ 2 := by
      rw [g.distanceCdf_overlapping hreg hlt g.maxAltitude]
      unfold paperSourceOverlappingCdf
      simp only [lt_irrefl, ↓reduceIte, not_lt.mpr hlt.le, hreg]
      ring
    have hV : 0 < g.visibleShellVolume := g.visibleShellVolume_pos hlt
    have hRe : 0 < g.earthRadius := g.earthRadius_pos
    have hHt1 : 0 < g.innerHorizonDist := g.innerHorizonDist_pos
    have hH2 : 0 < g.maxAltitude := g.maxAltitude_pos
    have hpos : 0 < (Real.pi * g.innerHorizonDist ^ 2 /
        (2 * g.earthRadius * g.visibleShellVolume)) * g.maxAltitude ^ 2 := by positivity
    intro heq
    linarith

/-! ### Satellite Distance PDF (`Corollary_1`, `System_Model_11`–`12`) -/

/-- Probability density function $f_{D'}(d)$ of the distance from any satellite in the visible
shell $\Omega'$ to the terrestrial user (`Corollary_1`, `System_Model_11` and repaired `12`). -/
noncomputable def distancePdf (d : ℝ) : ℝ :=
  if d < g.minAltitude ∨ g.outerHorizonDist ≤ d then 0
  else if d < min g.innerHorizonDist g.maxAltitude then
    (Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
      (2 * Real.pi / g.visibleShellVolume) * d ^ 2 -
      (Real.pi * g.innerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d
  else if g.innerHorizonDist ≤ g.maxAltitude then
    if d < g.maxAltitude then (2 * Real.pi / g.visibleShellVolume) * d ^ 2
    else -(Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
      (Real.pi * g.outerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d
  else
    if d < g.innerHorizonDist then
      (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
        (g.earthRadius * g.visibleShellVolume)) * d
    else -(Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
      (Real.pi * g.outerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d

lemma distancePdf_nonneg (d : ℝ) : 0 ≤ g.distancePdf d := by
  have hV : 0 ≤ g.visibleShellVolume := by
    rcases eq_or_lt_of_le g.altitude_le with heq | hlt
    · simp [visibleShellVolume_def, heq]
    · exact le_of_lt (g.visibleShellVolume_pos hlt)
  have hRe := g.earthRadius_pos
  have h1 := g.minAltitude_pos
  have h2 := g.maxAltitude_pos
  unfold distancePdf
  split_ifs with h0 h12 hreg h2' hht1
  · exact le_rfl
  · push Not at h0
    have hfac :
        (Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (2 * Real.pi / g.visibleShellVolume) * d ^ 2 -
          (Real.pi * g.innerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d =
        (Real.pi * d / (g.earthRadius * g.visibleShellVolume)) *
          (d - g.minAltitude) * (d + g.minAltitude + 2 * g.earthRadius) := by
      rw [g.innerHorizonDist_sq]; field_simp [ne_of_gt hRe]; ring
    rw [hfac]
    have hd0 : 0 ≤ d := by linarith [h0.1]
    have hdsub : 0 ≤ d - g.minAltitude := sub_nonneg.mpr h0.1
    positivity
  · positivity
  · push Not at h0
    have hfac :
        -(Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (Real.pi * g.outerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d =
        (Real.pi * d / (g.earthRadius * g.visibleShellVolume)) *
          (g.outerHorizonDist - d) * (g.outerHorizonDist + d) := by
      field_simp [ne_of_gt hRe]; ring
    rw [hfac]
    have hd0 : 0 ≤ d := by linarith [h0.1]
    have hht2 : 0 ≤ g.outerHorizonDist := g.outerHorizonDist_nonneg
    have hdsub : 0 ≤ g.outerHorizonDist - d := sub_nonneg.mpr h0.2.le
    positivity
  · push Not at h0
    have hd0 : 0 ≤ d := by linarith [h0.1]
    have hdiff : 0 ≤ g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2 := by
      nlinarith [g.innerHorizonDist_nonneg, g.outerHorizonDist_nonneg,
        g.innerHorizonDist_le_outerHorizonDist]
    positivity
  · push Not at h0
    have hfac :
        -(Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (Real.pi * g.outerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d =
        (Real.pi * d / (g.earthRadius * g.visibleShellVolume)) *
          (g.outerHorizonDist - d) * (g.outerHorizonDist + d) := by
      field_simp [ne_of_gt hRe]; ring
    rw [hfac]
    have hd0 : 0 ≤ d := by linarith [h0.1]
    have hht2 : 0 ≤ g.outerHorizonDist := g.outerHorizonDist_nonneg
    have hdsub : 0 ≤ g.outerHorizonDist - d := sub_nonneg.mpr h0.2.le
    positivity

/-- `Corollary_1` (`System_Model_11`): `distancePdf` is the derivative of `distanceCdf` on each
open subinterval of $(H_1, \tilde{H}_2)$ when $\tilde{H}_1 \le H_2$. -/
theorem distanceCdf_hasDerivAt_nonoverlapping (hreg : g.innerHorizonDist ≤ g.maxAltitude) {d : ℝ}
    (hd : d ∈ Ioo g.minAltitude g.innerHorizonDist ∨
      d ∈ Ioo g.innerHorizonDist g.maxAltitude ∨
      d ∈ Ioo g.maxAltitude g.outerHorizonDist) :
    HasDerivAt g.distanceCdf (g.distancePdf d) d := by
  have hlt : g.minAltitude < g.maxAltitude := lt_of_lt_of_le g.minAltitude_lt_innerHorizonDist hreg
  have hV : g.visibleShellVolume ≠ 0 := ne_of_gt (g.visibleShellVolume_pos hlt)
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  rcases hd with hd1 | hd2 | hd3
  · have hev : g.distanceCdf =ᶠ[𝓝 d] (fun t : ℝ =>
        (Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * t ^ 4 +
          (2 * Real.pi / (3 * g.visibleShellVolume)) * t ^ 3 -
          (Real.pi * g.minAltitude * (2 * g.earthRadius + g.minAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * t ^ 2 +
          (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
            (12 * g.earthRadius * g.visibleShellVolume))) := by
      filter_upwards [Ioo_mem_nhds hd1.1 hd1.2] with t ht
      rw [g.distanceCdf_nonoverlapping hreg t, ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
    refine (hasDerivAt_poly4_sub2 _ _ _ _ d).congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold distancePdf
    rw [min_eq_left hreg, ite_eq_right (by push Not; exact ⟨hd1.1.le, hd1.2.trans_le
      (hreg.trans g.maxAltitude_lt_outerHorizonDist.le)⟩), ite_eq_left hd1.2,
      g.innerHorizonDist_sq]
    field_simp [hRe, hV]
  · have hev : g.distanceCdf =ᶠ[𝓝 d] (fun t : ℝ =>
        (2 * Real.pi / (3 * g.visibleShellVolume)) * t ^ 3 -
          (Real.pi * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude) /
            (3 * g.visibleShellVolume))) := by
      filter_upwards [Ioo_mem_nhds hd2.1 hd2.2] with t ht
      rw [g.distanceCdf_nonoverlapping hreg t,
        ite_eq_right (not_lt.mpr (g.minAltitude_lt_innerHorizonDist.le.trans ht.1.le)),
        ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
    refine (hasDerivAt_poly3_sub0 _ _ d).congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold distancePdf
    rw [min_eq_left hreg, ite_eq_right (by
      push Not; exact ⟨g.minAltitude_lt_innerHorizonDist.le.trans hd2.1.le,
        hd2.2.trans g.maxAltitude_lt_outerHorizonDist⟩),
      ite_eq_right (not_lt.mpr hd2.1.le), ite_eq_left hreg, ite_eq_left hd2.2]
    field_simp [hV]
  · have hev : g.distanceCdf =ᶠ[𝓝 d] (fun t : ℝ =>
        -(Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * t ^ 4 +
          (Real.pi * g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * t ^ 2 -
          (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
            4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
            (12 * g.earthRadius * g.visibleShellVolume))) := by
      filter_upwards [Ioo_mem_nhds hd3.1 hd3.2] with t ht
      rw [g.distanceCdf_nonoverlapping hreg t,
        ite_eq_right (not_lt.mpr (hlt.le.trans ht.1.le)),
        ite_eq_right (not_lt.mpr (hreg.trans ht.1.le)),
        ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
    refine (hasDerivAt_poly4_sub0 _ _ _ d).congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold distancePdf
    rw [min_eq_left hreg, ite_eq_right (by push Not; exact ⟨hlt.le.trans hd3.1.le, hd3.2⟩),
      ite_eq_right (not_lt.mpr (hreg.trans hd3.1.le)), ite_eq_left hreg,
      ite_eq_right (not_lt.mpr hd3.1.le), g.outerHorizonDist_sq]
    field_simp [hRe, hV]

/-- `Corollary_1` (repaired `System_Model_12`): `distancePdf` is the derivative of `distanceCdf`
on each open subinterval of $(H_1, \tilde{H}_2)$ when $H_2 < \tilde{H}_1$. -/
theorem distanceCdf_hasDerivAt_overlapping (hreg : g.maxAltitude < g.innerHorizonDist)
    (hlt : g.minAltitude < g.maxAltitude) {d : ℝ}
    (hd : d ∈ Ioo g.minAltitude g.maxAltitude ∨
      d ∈ Ioo g.maxAltitude g.innerHorizonDist ∨
      d ∈ Ioo g.innerHorizonDist g.outerHorizonDist) :
    HasDerivAt g.distanceCdf (g.distancePdf d) d := by
  have hV : g.visibleShellVolume ≠ 0 := ne_of_gt (g.visibleShellVolume_pos hlt)
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  rcases hd with hd1 | hd2 | hd3
  · have hev : g.distanceCdf =ᶠ[𝓝 d] (fun t : ℝ =>
        (Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * t ^ 4 +
          (2 * Real.pi / (3 * g.visibleShellVolume)) * t ^ 3 -
          (Real.pi * g.minAltitude * (2 * g.earthRadius + g.minAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * t ^ 2 +
          (Real.pi * g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude) /
            (12 * g.earthRadius * g.visibleShellVolume))) := by
      filter_upwards [Ioo_mem_nhds hd1.1 hd1.2] with t ht
      rw [g.distanceCdf_overlapping hreg hlt t, ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
    refine (hasDerivAt_poly4_sub2 _ _ _ _ d).congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold distancePdf
    rw [min_eq_right hreg.le, ite_eq_right (by push Not; exact ⟨hd1.1.le, hd1.2.trans
      g.maxAltitude_lt_outerHorizonDist⟩), ite_eq_left hd1.2, g.innerHorizonDist_sq]
    field_simp [hRe, hV]
  · have hev : g.distanceCdf =ᶠ[𝓝 d] (fun t : ℝ =>
        (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
          (2 * g.earthRadius * g.visibleShellVolume)) * t ^ 2 -
          (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) -
            g.minAltitude ^ 3 * (4 * g.earthRadius + 3 * g.minAltitude)) /
            (12 * g.earthRadius * g.visibleShellVolume))) := by
      filter_upwards [Ioo_mem_nhds hd2.1 hd2.2] with t ht
      rw [g.distanceCdf_overlapping hreg hlt t,
        ite_eq_right (not_lt.mpr (hlt.le.trans ht.1.le)),
        ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
    refine (hasDerivAt_poly2_sub0 _ _ d).congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold distancePdf
    rw [min_eq_right hreg.le, ite_eq_right (by push Not; exact ⟨hlt.le.trans hd2.1.le,
      hd2.2.trans_le g.innerHorizonDist_le_outerHorizonDist⟩),
      ite_eq_right (not_lt.mpr hd2.1.le), ite_eq_right (not_le.mpr hreg), ite_eq_left hd2.2]
    field_simp [hRe, hV]
  · have hev : g.distanceCdf =ᶠ[𝓝 d] (fun t : ℝ =>
        -(Real.pi / (4 * g.earthRadius * g.visibleShellVolume)) * t ^ 4 +
          (Real.pi * g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) /
            (2 * g.earthRadius * g.visibleShellVolume)) * t ^ 2 -
          (Real.pi * (g.maxAltitude ^ 3 * (4 * g.earthRadius + 3 * g.maxAltitude) +
            4 * g.earthRadius * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
            (12 * g.earthRadius * g.visibleShellVolume))) := by
      filter_upwards [Ioo_mem_nhds hd3.1 hd3.2] with t ht
      rw [g.distanceCdf_overlapping hreg hlt t,
        ite_eq_right (not_lt.mpr (g.minAltitude_lt_innerHorizonDist.le.trans ht.1.le)),
        ite_eq_right (not_lt.mpr (hreg.le.trans ht.1.le)),
        ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
    refine (hasDerivAt_poly4_sub0 _ _ _ d).congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold distancePdf
    rw [min_eq_right hreg.le, ite_eq_right (by
      push Not; exact ⟨g.minAltitude_lt_innerHorizonDist.le.trans hd3.1.le, hd3.2⟩),
      ite_eq_right (not_lt.mpr (hreg.le.trans hd3.1.le)),
      ite_eq_right (not_le.mpr hreg), ite_eq_right (not_lt.mpr hd3.1.le), g.outerHorizonDist_sq]
    field_simp [hRe, hV]

private lemma integral_distancePdf_subinterval {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g.distanceCdf (g.distancePdf x) x)
    (hint : IntervalIntegrable g.distancePdf volume a b) :
    ∫ d in a..b, g.distancePdf d = g.distanceCdf b - g.distanceCdf a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    g.distanceCdf_continuous.continuousOn hderiv hint

private lemma intervalIntegrable_distancePdf (a b : ℝ) :
    IntervalIntegrable g.distancePdf volume a b := by
  rcases eq_or_lt_of_le g.altitude_le with heq | hlt
  · have hzero : g.distancePdf = fun _ => (0 : ℝ) := by
      ext d; unfold distancePdf; simp [visibleShellVolume_def, heq]
    rw [hzero]; exact intervalIntegrable_const
  have hpiece : ∀ u v : ℝ, (∀ x ∈ Ioo (min u v) (max u v),
      HasDerivAt g.distanceCdf (g.distancePdf x) x) →
      IntervalIntegrable g.distancePdf volume u v := fun u v hd =>
    intervalIntegral.intervalIntegrable_deriv_of_nonneg
      g.distanceCdf_continuous.continuousOn hd (fun x _ => g.distancePdf_nonneg x)
  have hall : IntervalIntegrable g.distancePdf volume g.minAltitude g.outerHorizonDist := by
    by_cases hreg : g.innerHorizonDist ≤ g.maxAltitude
    · have h1 := hpiece g.minAltitude g.innerHorizonDist fun x hx => by
        rw [min_eq_left g.minAltitude_lt_innerHorizonDist.le,
          max_eq_right g.minAltitude_lt_innerHorizonDist.le] at hx
        exact g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inl hx)
      have h2 := hpiece g.innerHorizonDist g.maxAltitude fun x hx => by
        rw [min_eq_left hreg, max_eq_right hreg] at hx
        exact g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inr (Or.inl hx))
      have h3 := hpiece g.maxAltitude g.outerHorizonDist fun x hx => by
        rw [min_eq_left g.maxAltitude_lt_outerHorizonDist.le,
          max_eq_right g.maxAltitude_lt_outerHorizonDist.le] at hx
        exact g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inr (Or.inr hx))
      exact (h1.trans h2).trans h3
    · push Not at hreg
      have h1 := hpiece g.minAltitude g.maxAltitude fun x hx => by
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hx
        exact g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inl hx)
      have h2 := hpiece g.maxAltitude g.innerHorizonDist fun x hx => by
        rw [min_eq_left hreg.le, max_eq_right hreg.le] at hx
        exact g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inr (Or.inl hx))
      have h3 := hpiece g.innerHorizonDist g.outerHorizonDist fun x hx => by
        rw [min_eq_left g.innerHorizonDist_le_outerHorizonDist,
          max_eq_right g.innerHorizonDist_le_outerHorizonDist] at hx
        exact g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inr (Or.inr hx))
      exact (h1.trans h2).trans h3
  rw [intervalIntegrable_iff, uIoc]
  have hsub : Ioc (min a b) (max a b) ⊆
      Ioc (min a b) g.minAltitude ∪
        Ioc g.minAltitude g.outerHorizonDist ∪
        Ioc g.outerHorizonDist (max a b) := by
    intro x hx
    by_cases h1 : x ≤ g.minAltitude
    · exact Or.inl (Or.inl ⟨hx.1, h1⟩)
    · by_cases h2 : x ≤ g.outerHorizonDist
      · exact Or.inl (Or.inr ⟨not_le.mp h1, h2⟩)
      · exact Or.inr ⟨not_le.mp h2, hx.2⟩
  have h1' : IntegrableOn g.distancePdf (Ioc (min a b) g.minAltitude) := by
    rcases le_total (min a b) g.minAltitude with h | h
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h]
      refine ((continuous_const (y := (0 : ℝ))).intervalIntegrable
        (min a b) g.minAltitude).congr_uIoo ?_
      intro x hx; rw [uIoo_of_le h] at hx
      unfold distancePdf; simp [hx.2]
    · simp [Ioc_eq_empty_of_le h]
  have h2' : IntegrableOn g.distancePdf (Ioc g.minAltitude g.outerHorizonDist) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (hlt.le.trans g.maxAltitude_lt_outerHorizonDist.le)).mp hall
  have h3' : IntegrableOn g.distancePdf (Ioc g.outerHorizonDist (max a b)) := by
    rcases le_total g.outerHorizonDist (max a b) with h | h
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h]
      refine ((continuous_const (y := (0 : ℝ))).intervalIntegrable
        g.outerHorizonDist (max a b)).congr_uIoo ?_
      intro x hx; rw [uIoo_of_le h] at hx
      unfold distancePdf; simp [hx.1.le]
    · simp [Ioc_eq_empty_of_le h]
  exact ((h1'.union h2').union h3').mono_set hsub

private lemma integral_distancePdf_eq_distanceCdf {d₀ : ℝ}
    (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ ≤ g.outerHorizonDist) :
    ∫ d in g.minAltitude..d₀, g.distancePdf d = g.distanceCdf d₀ := by
  rcases eq_or_lt_of_le g.altitude_le with heq | hlt
  · have hzero : g.distancePdf = fun _ => (0 : ℝ) := by
      ext d; unfold distancePdf; simp [visibleShellVolume_def, heq]
    simp [hzero, distanceCdf_def, visibleShellVolume_def, heq]
  have hsub (a b : ℝ) (hab : a ≤ b)
      (hd : ∀ x ∈ Ioo a b, HasDerivAt g.distanceCdf (g.distancePdf x) x) :
      ∫ d in a..b, g.distancePdf d = g.distanceCdf b - g.distanceCdf a :=
    g.integral_distancePdf_subinterval hab hd (g.intervalIntegrable_distancePdf a b)
  suffices h : ∫ d in g.minAltitude..d₀, g.distancePdf d =
      g.distanceCdf d₀ - g.distanceCdf g.minAltitude by
    rwa [g.distanceCdf_eq_zero_of_le le_rfl, sub_zero] at h
  by_cases hreg : g.innerHorizonDist ≤ g.maxAltitude
  · rcases le_total d₀ g.innerHorizonDist with h1 | h1
    · exact hsub _ _ hd₀_lo fun x hx =>
        g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inl ⟨hx.1, hx.2.trans_le h1⟩)
    · rcases le_total d₀ g.maxAltitude with h2 | h2
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            (g.intervalIntegrable_distancePdf g.minAltitude g.innerHorizonDist)
            (g.intervalIntegrable_distancePdf g.innerHorizonDist d₀),
          hsub _ _ g.minAltitude_lt_innerHorizonDist.le fun x hx =>
            g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inl hx),
          hsub _ _ h1 fun x hx =>
            g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inr (Or.inl ⟨hx.1, hx.2.trans_le h2⟩))]
        ring
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            ((g.intervalIntegrable_distancePdf g.minAltitude g.innerHorizonDist).trans
              (g.intervalIntegrable_distancePdf g.innerHorizonDist g.maxAltitude))
            (g.intervalIntegrable_distancePdf g.maxAltitude d₀),
          ← intervalIntegral.integral_add_adjacent_intervals
            (g.intervalIntegrable_distancePdf g.minAltitude g.innerHorizonDist)
            (g.intervalIntegrable_distancePdf g.innerHorizonDist g.maxAltitude),
          hsub _ _ g.minAltitude_lt_innerHorizonDist.le fun x hx =>
            g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inl hx),
          hsub _ _ hreg fun x hx =>
            g.distanceCdf_hasDerivAt_nonoverlapping hreg (Or.inr (Or.inl hx)),
          hsub _ _ h2 fun x hx =>
            g.distanceCdf_hasDerivAt_nonoverlapping hreg
              (Or.inr (Or.inr ⟨hx.1, hx.2.trans_le hd₀_hi⟩))]
        ring
  · push Not at hreg
    rcases le_total d₀ g.maxAltitude with h1 | h1
    · exact hsub _ _ hd₀_lo fun x hx =>
        g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inl ⟨hx.1, hx.2.trans_le h1⟩)
    · rcases le_total d₀ g.innerHorizonDist with h2 | h2
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            (g.intervalIntegrable_distancePdf g.minAltitude g.maxAltitude)
            (g.intervalIntegrable_distancePdf g.maxAltitude d₀),
          hsub _ _ hlt.le fun x hx =>
            g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inl hx),
          hsub _ _ h1 fun x hx =>
            g.distanceCdf_hasDerivAt_overlapping hreg hlt
              (Or.inr (Or.inl ⟨hx.1, hx.2.trans_le h2⟩))]
        ring
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            ((g.intervalIntegrable_distancePdf g.minAltitude g.maxAltitude).trans
              (g.intervalIntegrable_distancePdf g.maxAltitude g.innerHorizonDist))
            (g.intervalIntegrable_distancePdf g.innerHorizonDist d₀),
          ← intervalIntegral.integral_add_adjacent_intervals
            (g.intervalIntegrable_distancePdf g.minAltitude g.maxAltitude)
            (g.intervalIntegrable_distancePdf g.maxAltitude g.innerHorizonDist),
          hsub _ _ hlt.le fun x hx =>
            g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inl hx),
          hsub _ _ hreg.le fun x hx =>
            g.distanceCdf_hasDerivAt_overlapping hreg hlt (Or.inr (Or.inl hx)),
          hsub _ _ h2 fun x hx =>
            g.distanceCdf_hasDerivAt_overlapping hreg hlt
              (Or.inr (Or.inr ⟨hx.1, hx.2.trans_le hd₀_hi⟩))]
        ring

/-- `Corollary_1`: the satellite distance PDF integrates to $1$ over $[H_1, \tilde{H}_2]$. -/
theorem integral_distancePdf_eq_one (hlt : g.minAltitude < g.maxAltitude) :
    ∫ d in g.minAltitude..g.outerHorizonDist, g.distancePdf d = 1 := by
  rw [g.integral_distancePdf_eq_distanceCdf
      (g.altitude_le.trans g.maxAltitude_lt_outerHorizonDist.le) le_rfl,
    g.distanceCdf_eq_one_of_ge hlt le_rfl]

/-! ### Satellite Visibility Probabilities (`Corollary_2`–`3`, `System_Model_13`–`14`) -/

/-- Probability $P' = V' / V$ that any specific satellite lies in the visible shell $\Omega'$
(`Eq_Corollary_1`, `System_Model_13_1`). -/
noncomputable def singleSatVisibleProb : ℝ :=
  g.visibleShellVolume / g.totalShellVolume

/-- Probability $P_{\mathrm{S}} = 1 - (1 - P')^{|\mathcal{A}|}$ that the nearest (serving)
satellite lies in the visible shell $\Omega'$ (`Corollary_2`, `System_Model_13`). -/
noncomputable def servingSatVisibleProb (numSats : ℕ) : ℝ :=
  1 - (1 - g.singleSatVisibleProb) ^ numSats

lemma singleSatVisibleProb_def :
    g.singleSatVisibleProb = g.visibleShellVolume / g.totalShellVolume := by rfl

lemma servingSatVisibleProb_def (numSats : ℕ) :
    g.servingSatVisibleProb numSats = 1 - (1 - g.singleSatVisibleProb) ^ numSats := by rfl

/-- `Corollary_2` (`System_Model_13_1`): closed-form single-satellite visibility probability. -/
theorem singleSatVisibleProb_eq :
    g.singleSatVisibleProb =
      (g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
        g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) /
      (4 * ((g.earthRadius + g.maxAltitude) ^ 3 - (g.earthRadius + g.minAltitude) ^ 3)) := by
  rw [singleSatVisibleProb, g.visibleShellVolume_eq, totalShellVolume_def,
    innerRadius_def, outerRadius_def]
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  calc ((Real.pi / 3) * (g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
          g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude))) /
        ((4 * Real.pi / 3) *
          ((g.earthRadius + g.maxAltitude) ^ 3 - (g.earthRadius + g.minAltitude) ^ 3))
      = ((Real.pi / 3) * (g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
          g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude))) /
        ((Real.pi / 3) * (4 *
          ((g.earthRadius + g.maxAltitude) ^ 3 - (g.earthRadius + g.minAltitude) ^ 3))) := by ring
    _ = _ := mul_div_mul_left _ _ hpi

lemma singleSatVisibleProb_pos (hlt : g.minAltitude < g.maxAltitude) :
    0 < g.singleSatVisibleProb :=
  div_pos (g.visibleShellVolume_pos hlt) (g.totalShellVolume_pos hlt)

lemma singleSatVisibleProb_le_half : g.singleSatVisibleProb ≤ 1 / 2 := by
  rcases eq_or_lt_of_le g.altitude_le with heq | hlt
  · simp [singleSatVisibleProb, visibleShellVolume_def, heq]
  · rw [singleSatVisibleProb, div_le_iff₀ (g.totalShellVolume_pos hlt)]
    linarith [g.visibleShellVolume_le_half_totalShellVolume]

lemma servingSatVisibleProb_nonneg (numSats : ℕ) : 0 ≤ g.servingSatVisibleProb numSats := by
  unfold servingSatVisibleProb
  have h0 : 0 ≤ g.singleSatVisibleProb := by
    rcases eq_or_lt_of_le g.altitude_le with heq | hlt
    · simp [singleSatVisibleProb, visibleShellVolume_def, heq]
    · exact le_of_lt (g.singleSatVisibleProb_pos hlt)
  have h1 : g.singleSatVisibleProb ≤ 1 := g.singleSatVisibleProb_le_half.trans (by norm_num)
  have hpow : (1 - g.singleSatVisibleProb) ^ numSats ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  linarith

lemma servingSatVisibleProb_lt_one (hlt : g.minAltitude < g.maxAltitude) (numSats : ℕ) :
    g.servingSatVisibleProb numSats < 1 := by
  unfold servingSatVisibleProb
  have hpos : 0 < g.singleSatVisibleProb := g.singleSatVisibleProb_pos hlt
  have hle : g.singleSatVisibleProb ≤ 1 / 2 := g.singleSatVisibleProb_le_half
  have hpow : 0 < (1 - g.singleSatVisibleProb) ^ numSats := pow_pos (by linarith) numSats
  linarith

/-- Probability $P_{\mathrm{I}} = \frac{V' - V' F_{D'}(d_0)}{V - V' F_{D'}(d_0)}$ that another
satellite lies in the visible shell $\Omega'$ conditioned on the serving satellite distance
$D_0 = d_0$ (`Corollary_3`, `System_Model_14`). -/
noncomputable def interferingSatVisibleProb (d₀ : ℝ) : ℝ :=
  (g.visibleShellVolume - g.visibleShellVolume * g.distanceCdf d₀) /
    (g.totalShellVolume - g.visibleShellVolume * g.distanceCdf d₀)

lemma interferingSatVisibleProb_def (d₀ : ℝ) :
    g.interferingSatVisibleProb d₀ =
      (g.visibleShellVolume - g.visibleShellVolume * g.distanceCdf d₀) /
        (g.totalShellVolume - g.visibleShellVolume * g.distanceCdf d₀) := by rfl

/-- `Corollary_3` (`System_Model_14`): expanded interfering-satellite visibility probability. -/
theorem interferingSatVisibleProb_eq (d₀ : ℝ) :
    g.interferingSatVisibleProb d₀ =
      ((Real.pi / 3) * (g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
          g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) -
        g.visibleShellVolume * g.distanceCdf d₀) /
      ((4 * Real.pi / 3) * ((g.earthRadius + g.maxAltitude) ^ 3 -
          (g.earthRadius + g.minAltitude) ^ 3) -
        g.visibleShellVolume * g.distanceCdf d₀) := by
  rw [interferingSatVisibleProb, g.visibleShellVolume_eq, totalShellVolume_def,
    innerRadius_def, outerRadius_def]

lemma interferingSatVisibleProb_nonneg (d₀ : ℝ) : 0 ≤ g.interferingSatVisibleProb d₀ := by
  unfold interferingSatVisibleProb
  have hV : 0 ≤ g.visibleShellVolume := by
    rcases eq_or_lt_of_le g.altitude_le with heq | hlt
    · simp [visibleShellVolume_def, heq]
    · exact le_of_lt (g.visibleShellVolume_pos hlt)
  have hVT : g.visibleShellVolume ≤ g.totalShellVolume := by
    have hT : 0 ≤ g.totalShellVolume := by
      rcases eq_or_lt_of_le g.altitude_le with heq | hlt
      · simp [totalShellVolume_def, innerRadius_def, outerRadius_def, heq]
      · exact le_of_lt (g.totalShellVolume_pos hlt)
    linarith [g.visibleShellVolume_le_half_totalShellVolume]
  have hcdf : g.distanceCdf d₀ ≤ 1 := g.distanceCdf_le_one d₀
  have hnum : 0 ≤ g.visibleShellVolume - g.visibleShellVolume * g.distanceCdf d₀ := by nlinarith
  exact div_nonneg hnum (by linarith)

lemma interferingSatVisibleProb_le_one (d₀ : ℝ) : g.interferingSatVisibleProb d₀ ≤ 1 := by
  unfold interferingSatVisibleProb
  have hV : 0 ≤ g.visibleShellVolume := by
    rcases eq_or_lt_of_le g.altitude_le with heq | hlt
    · simp [visibleShellVolume_def, heq]
    · exact le_of_lt (g.visibleShellVolume_pos hlt)
  have hVT : g.visibleShellVolume ≤ g.totalShellVolume := by
    have hT : 0 ≤ g.totalShellVolume := by
      rcases eq_or_lt_of_le g.altitude_le with heq | hlt
      · simp [totalShellVolume_def, innerRadius_def, outerRadius_def, heq]
      · exact le_of_lt (g.totalShellVolume_pos hlt)
    linarith [g.visibleShellVolume_le_half_totalShellVolume]
  have hcdf : g.distanceCdf d₀ ≤ 1 := g.distanceCdf_le_one d₀
  have hnum : 0 ≤ g.visibleShellVolume - g.visibleShellVolume * g.distanceCdf d₀ := by nlinarith
  rcases eq_or_lt_of_le (show 0 ≤ g.totalShellVolume - g.visibleShellVolume * g.distanceCdf d₀ by
    linarith) with hden0 | hden_pos
  · rw [← hden0, div_zero]; norm_num
  · rw [div_le_one hden_pos]; linarith

/-! ### Conditional Interfering Distance PDF (`Theorem_2`, `System_Model_15`–`16`, `Appendix_B`) -/

/-- Conditional PDF $f_{D_{\mathrm{I}}' \mid D_0}(d \mid d_0)$ of the distance from a visible
interfering satellite to the terrestrial user given serving-satellite distance $D_0 = d_0$,
restricted to the physical support $d \in [d_0, \tilde{H}_2)$ (`Theorem_2`). -/
noncomputable def condInterferingDistancePdf (d₀ d : ℝ) : ℝ :=
  if d₀ ≤ d ∧ d < g.outerHorizonDist then
    g.distancePdf d / (1 - g.distanceCdf d₀)
  else 0

lemma condInterferingDistancePdf_def (d₀ d : ℝ) :
    g.condInterferingDistancePdf d₀ d =
      if d₀ ≤ d ∧ d < g.outerHorizonDist then
        g.distancePdf d / (1 - g.distanceCdf d₀)
      else 0 := by rfl

lemma condInterferingDistancePdf_nonneg (d₀ d : ℝ) : 0 ≤ g.condInterferingDistancePdf d₀ d := by
  unfold condInterferingDistancePdf
  split_ifs
  · exact div_nonneg (g.distancePdf_nonneg d) (sub_nonneg.mpr (g.distanceCdf_le_one d₀))
  · exact le_rfl

/-- `Theorem_2` (`System_Model_15`): explicit piecewise conditional interfering distance PDF for
$d \ge d_0$ when $\tilde{H}_1 \le H_2$. -/
theorem condInterferingDistancePdf_nonoverlapping (hreg : g.innerHorizonDist ≤ g.maxAltitude)
    {d₀ d : ℝ} (hd₀ : d₀ ≤ d) :
    g.condInterferingDistancePdf d₀ d =
      if d < g.minAltitude ∨ g.outerHorizonDist ≤ d then 0
      else if d < g.innerHorizonDist then
        ((Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (2 * Real.pi / g.visibleShellVolume) * d ^ 2 -
          (Real.pi * g.innerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d) /
          (1 - g.distanceCdf d₀)
      else if d < g.maxAltitude then
        ((2 * Real.pi / g.visibleShellVolume) * d ^ 2) / (1 - g.distanceCdf d₀)
      else
        (-(Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (Real.pi * g.outerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d) /
          (1 - g.distanceCdf d₀) := by
  unfold condInterferingDistancePdf distancePdf
  rw [min_eq_left hreg, ite_eq_left hreg]
  split_ifs <;> simp_all

/-- `Theorem_2` (repaired `System_Model_16`): explicit piecewise conditional interfering distance
PDF for $d \ge d_0$ when $H_2 < \tilde{H}_1$. -/
theorem condInterferingDistancePdf_overlapping (hreg : g.maxAltitude < g.innerHorizonDist)
    {d₀ d : ℝ} (hd₀ : d₀ ≤ d) :
    g.condInterferingDistancePdf d₀ d =
      if d < g.minAltitude ∨ g.outerHorizonDist ≤ d then 0
      else if d < g.maxAltitude then
        ((Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (2 * Real.pi / g.visibleShellVolume) * d ^ 2 -
          (Real.pi * g.innerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d) /
          (1 - g.distanceCdf d₀)
      else if d < g.innerHorizonDist then
        ((Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
          (g.earthRadius * g.visibleShellVolume)) * d) / (1 - g.distanceCdf d₀)
      else
        (-(Real.pi / (g.earthRadius * g.visibleShellVolume)) * d ^ 3 +
          (Real.pi * g.outerHorizonDist ^ 2 / (g.earthRadius * g.visibleShellVolume)) * d) /
          (1 - g.distanceCdf d₀) := by
  unfold condInterferingDistancePdf distancePdf
  rw [min_eq_right hreg.le, ite_eq_right (not_le.mpr hreg)]
  split_ifs <;> simp_all

/-- `Theorem_2`: for every $d_0 \in [H_1, \tilde{H}_2)$, the conditional interfering-satellite
distance PDF integrates to $1$ over $[d_0, \tilde{H}_2]$. -/
theorem integral_condInterferingDistancePdf_eq_one {d₀ : ℝ}
    (hlt : g.minAltitude < g.maxAltitude)
    (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ < g.outerHorizonDist) :
    ∫ d in d₀..g.outerHorizonDist, g.condInterferingDistancePdf d₀ d = 1 := by
  have hcongr : EqOn (g.condInterferingDistancePdf d₀)
      (fun d => g.distancePdf d / (1 - g.distanceCdf d₀))
      (uIoo d₀ g.outerHorizonDist) := by
    intro d hd
    rw [uIoo_of_le hd₀_hi.le] at hd
    unfold condInterferingDistancePdf
    rw [ite_eq_left ⟨hd.1.le, hd.2⟩]
  have hsplit : ∫ d in d₀..g.outerHorizonDist, g.distancePdf d = 1 - g.distanceCdf d₀ := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (g.intervalIntegrable_distancePdf g.minAltitude d₀)
      (g.intervalIntegrable_distancePdf d₀ g.outerHorizonDist)
    rw [g.integral_distancePdf_eq_distanceCdf hd₀_lo hd₀_hi.le,
      g.integral_distancePdf_eq_one hlt] at hsum
    linarith
  have hden : 1 - g.distanceCdf d₀ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (g.distanceCdf_lt_one_of_lt hlt hd₀_hi))
  rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_div, hsplit,
    div_self hden]

/-- Unshifted conditional PDF expression $f_{D'}(d) / (1 - F_{D'}(d_0))$ printed in
`System_Model_15`–`16` without the $d \ge d_0$ support indicator. -/
noncomputable def paperSourceUnshiftedCondPdf (d₀ d : ℝ) : ℝ :=
  g.distancePdf d / (1 - g.distanceCdf d₀)

/-- Disproof showing that integrating the unshifted formula (`System_Model_15`–`16`) over
$[H_1, \tilde{H}_2)$ fails normalization whenever $H_1 < d_0 < \tilde{H}_2$. -/
theorem source_unshifted_condPdf_not_normalized :
    ∃ (g : NetworkGeometry) (d₀ : ℝ),
      g.minAltitude < d₀ ∧ d₀ < g.outerHorizonDist ∧
      ∫ d in g.minAltitude..g.outerHorizonDist, g.paperSourceUnshiftedCondPdf d₀ d ≠ 1 := by
  let g : NetworkGeometry :=
    { earthRadius := 6371, minAltitude := 160, maxAltitude := 2000,
      earthRadius_pos := by norm_num, minAltitude_pos := by norm_num,
      altitude_le := by norm_num }
  have hlt : g.minAltitude < g.maxAltitude := by norm_num [g]
  have hd₀_lo : g.minAltitude < g.maxAltitude := hlt
  have hd₀_hi : g.maxAltitude < g.outerHorizonDist := g.maxAltitude_lt_outerHorizonDist
  refine ⟨g, g.maxAltitude, hd₀_lo, hd₀_hi, ?_⟩
  unfold paperSourceUnshiftedCondPdf
  rw [intervalIntegral.integral_div, g.integral_distancePdf_eq_one hlt]
  have hcdf_pos : 0 < g.distanceCdf g.maxAltitude := g.distanceCdf_pos_of_gt hlt hd₀_lo
  have hcdf_lt : g.distanceCdf g.maxAltitude < 1 := g.distanceCdf_lt_one_of_lt hlt hd₀_hi
  have hden_pos : 0 < 1 - g.distanceCdf g.maxAltitude := sub_pos.mpr hcdf_lt
  have hgt : 1 < 1 / (1 - g.distanceCdf g.maxAltitude) := by
    rw [one_lt_div hden_pos]; linarith
  exact ne_of_gt hgt

end NetworkGeometry

end Papers.arxiv_2501_04164
