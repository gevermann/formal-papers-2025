module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import Papers.arxiv_2512_06325.LocalLDPUpper

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.EReal.Operations

/-!
# Local LDP Upper Bound, Theorem 1 ($L^1$ Sample-Path LDP), and Remark 1 ($L^p$ Sample-Path LDP)

This module completes the proof of **Theorem 1** (`\label{t.1}`, `wr1.tex` lines 380–390) and
**Remark 1** (`wr1.tex` lines 392–399) for the rescaled Wiener process with Poisson resetting
$\xi_n(t) = n^{-1}\xi(n t)$ ($t \in [0, 1]$) at reset rate $r = \lambda > 0$, together with the
Case-1 disproof of the literal Condition 3 formulation on `cantorStaircase`.

## Main declarations

- `Papers.«arxiv-2512.06325».iInf_limsup_ball_rescaledWienerResetting_le`: local LDP upper bound
  (§3.1.2, lines 534–693).
- `Papers.«arxiv-2512.06325».lowerSemicontinuous_resettingRate`,
  `Papers.«arxiv-2512.06325».isGoodRateFunction_resettingRate`: lower semicontinuity and goodness
  of `resettingRate r` for `0 < r`.
- `Papers.«arxiv-2512.06325».hasLDP_rescaledWienerResetting_lpOne`: **Theorem 1** (`\label{t.1}`).
- `Papers.«arxiv-2512.06325».hasLDP_stdResettingWiener_lpOne`: unconditional concrete realization
  of Theorem 1 on `StdResettingSpace`.
- `Papers.«arxiv-2512.06325».hasLDP_rescaledWienerResetting_lp`,
  `Papers.«arxiv-2512.06325».isGoodRateFunction_resettingRateLp`: **Remark 1** ($1 \le p < \infty$).
- `Papers.«arxiv-2512.06325».not_hasLDP_stdResettingWiener_literalResettingRate`: disproof of the
  literal wording of Condition 3 via rate uniqueness on `cantorStaircase`.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Theorem `\label{t.1}` (lines 380–390): `hasLDP_rescaledWienerResetting_lpOne`,
    `isGoodRateFunction_resettingRate`.
  - Remark 1 (lines 392–399): `hasLDP_rescaledWienerResetting_lp`,
    `isGoodRateFunction_resettingRateLp`.
  - Section 3.1.2, countable exhaustion & LLDP upper bound (lines 642–693):
    `iInf_limsup_ball_rescaledWienerResetting_le`.

## Formalization notes

See `README.md#formalization-notes` (Discrepancy 1: literal Condition 3 of
$\widetilde{\mathbb{AC}}_0[0, 1]$ vs. Cantor staircase, witnessed by
`not_hasLDP_stdResettingWiener_literalResettingRate`).
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Excursion-Bridge Representation and Countable Exhaustion (§3.1.2) -/

private lemma isResettingL2Rep_indicator_of_excursion_eq {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    (_hf_cont1 : ContinuousAt f 1)
    {w_lim : C(unitInterval, ℝ)} {g_lim : ℝ → ℝ}
    (hg_lp : MemLp g_lim 2 unitLebesgue)
    (hw_rep : ∀ t : unitInterval, w_lim t = ∫ x in (0 : ℝ)..t.1, g_lim x)
    (hexc_eq : ∀ t : unitInterval, t.1 ∈ nonzeroIoo f →
      ∀ u₁ u₂ : unitInterval,
        excursionLeft f t < u₁.1 → u₁ ≤ u₂ → u₂.1 < excursionRight f t →
          f u₂ - f u₁ = w_lim u₂ - w_lim u₁) :
    IsResettingL2Rep f ((nonzeroIoo f).indicator g_lim) := by
  let g₀ : ℝ → ℝ := (nonzeroIoo f).indicator g_lim
  have hopen := isOpen_nonzeroIoo hjump
  have hg₀_lp : MemLp g₀ 2 unitLebesgue :=
    MemLp.indicator hopen.measurableSet.nullMeasurableSet hg_lp
  have hg_int1 : IntegrableOn g_lim (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg_lp
  have hg₀_int1 : IntegrableOn g₀ (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg₀_lp
  -- Helper: integral of `g₀` over any subinterval `(α, β) ⊆ nonzeroIoo f` with continuous right end
  have hint_open_sub : ∀ (α β : unitInterval), α < β →
      (∀ u : unitInterval, α < u → u ≤ β → ContinuousAt f u) →
      Set.Ioo α.1 β.1 ⊆ nonzeroIoo f →
      f β - f α = ∫ x in α.1..β.1, g₀ x := by
    intro α β hαβ hcont_sub hsub_ab
    have hαβR : α.1 < β.1 := Subtype.coe_lt_coe.mpr hαβ
    let mid : unitInterval := ⟨(α.1 + β.1) / 2, by linarith [α.2.1], by linarith [β.2.2]⟩
    have hmidU : mid.1 ∈ nonzeroIoo f :=
      hsub_ab ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hA_le : excursionLeft f mid ≤ α.1 :=
      csInf_le ⟨0, fun _ h ↦ h.1⟩
        ⟨α.2.1, ( by dsimp only [mid]; linarith), fun x hx ↦
          hsub_ab ⟨hx.1, hx.2.trans (by dsimp only [mid]; linarith)⟩⟩
    have hB_ge : β.1 ≤ excursionRight f mid :=
      le_csSup ⟨1, fun _ h ↦ h.2.1⟩
        ⟨by dsimp only [mid]; linarith, β.2.2, fun x hx ↦
          hsub_ab ⟨(by dsimp only [mid]; linarith : α.1 < mid.1).trans hx.1, hx.2⟩⟩
    let α_k (k : ℕ) : unitInterval :=
      ⟨α.1 + (β.1 - α.1) / ((k : ℝ) + 3),
        by linarith [α.2.1, show 0 < (β.1 - α.1) / ((k : ℝ) + 3) by positivity],
        by
          have hle : (β.1 - α.1) / ((k : ℝ) + 3) ≤ β.1 - α.1 :=
            div_le_self (by linarith) (by linarith)
          linarith [β.2.2]⟩
    let β_k (k : ℕ) : unitInterval :=
      ⟨β.1 - (β.1 - α.1) / ((k : ℝ) + 3),
        by
          have hle : (β.1 - α.1) / ((k : ℝ) + 3) ≤ β.1 - α.1 :=
            div_le_self (by linarith) (by linarith)
          linarith [α.2.1],
        by linarith [β.2.2, show 0 < (β.1 - α.1) / ((k : ℝ) + 3) by positivity]⟩
    have hstep_eq (k : ℕ) : f (β_k k) - f (α_k k) = ∫ x in (α_k k).1..(β_k k).1, g₀ x := by
      have h1 : α.1 < (α_k k).1 := by
        dsimp only [α_k]; linarith [show 0 < (β.1 - α.1) / ((k : ℝ) + 3) by positivity]
      have h2 : (α_k k) ≤ (β_k k) := by
        change (α_k k).1 ≤ (β_k k).1; dsimp only [α_k, β_k]
        have h3 : 2 * ((β.1 - α.1) / ((k : ℝ) + 3)) ≤ β.1 - α.1 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have h3 : (β_k k).1 < β.1 := by
        dsimp only [β_k]; linarith [show 0 < (β.1 - α.1) / ((k : ℝ) + 3) by positivity]
      rw [hexc_eq mid hmidU (α_k k) (β_k k) (hA_le.trans_lt h1) h2 (h3.trans_le hB_ge),
        hw_rep (β_k k), hw_rep (α_k k)]
      have hi1 : IntervalIntegrable g_lim volume 0 (α_k k).1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (α_k k).2.1).mpr
          (hg_int1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (α_k k).2.2)))
      have hi2 : IntervalIntegrable g_lim volume (α_k k).1 (β_k k).1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Subtype.coe_le_coe.mpr h2)).mpr
          (hg_int1.mono_set (Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc (α_k k).2.1 (β_k k).2.2)))
      rw [sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm,
        intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr h2),
        intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr h2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hxU : x ∈ nonzeroIoo f := hsub_ab ⟨h1.trans hx.1, hx.2.trans_lt h3⟩
      exact (Set.indicator_of_mem hxU g_lim).symm
    have hdiv0 : Tendsto (fun k : ℕ ↦ (β.1 - α.1) / ((k : ℝ) + 3)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
          fun k ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h0
    have hα_tend : Tendsto α_k atTop (𝓝[>] α) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
        Eventually.of_forall fun k ↦ Subtype.coe_lt_coe.mp
          (by dsimp only [α_k]; linarith [show 0 < (β.1 - α.1) / ((k : ℝ) + 3) by positivity])⟩
      simpa [α_k] using tendsto_const_nhds.add hdiv0
    have hβ_tend : Tendsto β_k atTop (𝓝 β) := by
      refine tendsto_subtype_rng.mpr ?_
      simpa [β_k] using tendsto_const_nhds.sub hdiv0
    have hLHS : Tendsto (fun k ↦ f (β_k k) - f (α_k k)) atTop (𝓝 (f β - f α)) :=
      ((hcont_sub β hαβ le_rfl).tendsto.comp hβ_tend).sub
        ((f.isCadlag.tendsto_nhdsGT
          (lt_of_lt_of_le hαβ (show β ≤ (1 : unitInterval) from β.2.2))).comp hα_tend)
    have hint01 : IntervalIntegrable g₀ volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hg₀_int1.mono_set Set.Ioc_subset_Icc_self)
    have hprim : ContinuousOn (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g₀ x) (Set.Icc 0 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hint01
        (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 1)
      rwa [Set.uIcc_of_le zero_le_one] at hp
    have hsplit_g₀ (u v : unitInterval) :
        ∫ x in u.1..v.1, g₀ x = (∫ x in (0 : ℝ)..v.1, g₀ x) - ∫ x in (0 : ℝ)..u.1, g₀ x := by
      rw [eq_sub_iff_add_eq']
      have hu : IntervalIntegrable g₀ volume 0 u.1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le u.2.1).mpr
          (hg₀_int1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right u.2.2)))
      have huv : IntervalIntegrable g₀ volume u.1 v.1 :=
        intervalIntegrable_iff.mpr (hg₀_int1.mono_set
          (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc u.2 v.2)))
      exact intervalIntegral.integral_add_adjacent_intervals hu huv
    have hRHS : Tendsto (fun k ↦ ∫ x in (α_k k).1..(β_k k).1, g₀ x) atTop
        (𝓝 (∫ x in α.1..β.1, g₀ x)) := by
      simp_rw [hsplit_g₀]
      have h1 : Tendsto (fun k ↦ (β_k k).1) atTop (𝓝[Set.Icc 0 1] β.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt.tendsto.comp hβ_tend,
          Eventually.of_forall fun k ↦ (β_k k).2⟩
      have h2 : Tendsto (fun k ↦ (α_k k).1) atTop (𝓝[Set.Icc 0 1] α.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt.tendsto.comp
          (tendsto_nhdsWithin_iff.mp hα_tend).1, Eventually.of_forall fun k ↦ (α_k k).2⟩
      exact ((hprim β.1 β.2).tendsto.comp h1).sub ((hprim α.1 α.2).tendsto.comp h2)
    exact tendsto_nhds_unique hLHS (by simp_rw [hstep_eq]; exact hRHS)
  -- Main proof of `IsResettingL2Rep f g₀`
  refine ⟨hg₀_lp, fun a s has hcont_as ↦ ?_⟩
  rcases eq_or_lt_of_le has with rfl | has_lt
  · simp
  -- `f` is continuous on `[a, s]` (right-continuous at `a`, continuous on `(a, s]`)
  have hcont_clamp : Continuous clampUnit :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
      (fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have hcont_Icc : ContinuousOn (fun x : ℝ ↦ f (clampUnit x)) (Set.Icc a.1 s.1) := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨a.2.1.trans hx.1, hx.2.trans s.2.2⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · -- right-continuous at `a`
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have ha_lt1 : a < 1 := lt_of_lt_of_le has_lt (show s ≤ (1 : unitInterval) from s.2.2)
      obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT ha_lt1)
        ε hε
      refine ⟨δ, hδ, fun y hy hdy ↦ ?_⟩
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨a.2.1.trans hy.1, hy.2.trans s.2.2⟩
      rw [clampUnit_of_mem hy01, clampUnit_of_mem a.2]
      rcases eq_or_lt_of_le hy.1 with rfl | hay
      · simp [hε]
      · exact hb (Subtype.coe_lt_coe.mp hay) hdy
    · have hpt : ContinuousAt f ⟨x, hx01⟩ :=
        hcont_as ⟨x, hx01⟩ (Subtype.coe_lt_coe.mp hax) (Subtype.coe_le_coe.mp hx.2)
      have hcl : clampUnit x = ⟨x, hx01⟩ := clampUnit_of_mem hx01
      exact ((hcl ▸ hpt).comp hcont_clamp.continuousAt).continuousWithinAt
  let Z : Set ℝ := Set.Icc a.1 s.1 ∩ (fun x : ℝ ↦ f (clampUnit x)) ⁻¹' {(0 : ℝ)}
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      (hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      Set.inter_subset_left
  rcases Z.eq_empty_or_nonempty with hZ_emp | hZ_ne
  · -- Zero-free interior `(a, s) ⊆ nonzeroIoo f`
    refine hint_open_sub a s has_lt hcont_as fun x hx ↦ ⟨⟨?_, ?_⟩, ?_⟩
    · exact a.2.1.trans_lt hx.1
    · exact hx.2.trans_le s.2.2
    · intro h0
      have hxZ : x ∈ Z := ⟨⟨hx.1.le, hx.2.le⟩, by
        change f (clampUnit x) = 0
        rw [clampUnit_of_mem ⟨a.2.1.trans hx.1.le, hx.2.le.trans s.2.2⟩]; exact h0⟩
      exact Set.notMem_empty x (hZ_emp ▸ hxZ)
  · -- Nonempty zero set `Z ⊆ [a, s]`: split at `z_min = sInf Z` and `z_max = sSup Z`
    have hZ_bdd_below : BddBelow Z := ⟨a.1, fun _ h ↦ h.1.1⟩
    have hZ_bdd_above : BddAbove Z := ⟨s.1, fun _ h ↦ h.1.2⟩
    let z₁_val : ℝ := sInf Z
    let z₂_val : ℝ := sSup Z
    have hz₁_mem : z₁_val ∈ Z := hZ_comp.isClosed.csInf_mem hZ_ne hZ_bdd_below
    have hz₂_mem : z₂_val ∈ Z := hZ_comp.isClosed.csSup_mem hZ_ne hZ_bdd_above
    have hz₁₂ : z₁_val ≤ z₂_val := csInf_le hZ_bdd_below hz₂_mem
    let z₁ : unitInterval := ⟨z₁_val, a.2.1.trans hz₁_mem.1.1, hz₁_mem.1.2.trans s.2.2⟩
    let z₂ : unitInterval := ⟨z₂_val, a.2.1.trans hz₂_mem.1.1, hz₂_mem.1.2.trans s.2.2⟩
    have hfz₁ : f z₁ = 0 := by
      have h : f (clampUnit z₁_val) = 0 := hz₁_mem.2
      rwa [clampUnit_of_mem z₁.2] at h
    have hfz₂ : f z₂ = 0 := by
      have h : f (clampUnit z₂_val) = 0 := hz₂_mem.2
      rwa [clampUnit_of_mem z₂.2] at h
    -- Part 1: `[a, z₁]`
    have h_part1 : f z₁ - f a = ∫ x in a.1..z₁.1, g₀ x := by
      rcases eq_or_lt_of_le hz₁_mem.1.1 with heq1 | hlt1
      · have hz1_eq : z₁ = a := Subtype.ext heq1.symm
        rw [hz1_eq]; simp
      · refine hint_open_sub a z₁ (Subtype.coe_lt_coe.mp hlt1)
          (fun u hau huz ↦ hcont_as u hau (huz.trans (Subtype.coe_le_coe.mp hz₁_mem.1.2)))
          fun x hx ↦ ⟨⟨a.2.1.trans_lt hx.1, hx.2.trans_le z₁.2.2⟩, fun h0 ↦ ?_⟩
        have hxZ : x ∈ Z := ⟨⟨hx.1.le, hx.2.le.trans hz₁_mem.1.2⟩, by
          change f (clampUnit x) = 0
          rw [clampUnit_of_mem ⟨a.2.1.trans hx.1.le, hx.2.le.trans z₁.2.2⟩]; exact h0⟩
        exact not_lt_of_ge (csInf_le hZ_bdd_below hxZ) hx.2
    -- Part 3: `[z₂, s]`
    have h_part3 : f s - f z₂ = ∫ x in z₂.1..s.1, g₀ x := by
      rcases eq_or_lt_of_le hz₂_mem.1.2 with heq2 | hlt2
      · have hz2_eq : z₂ = s := Subtype.ext heq2
        rw [hz2_eq]; simp
      · refine hint_open_sub z₂ s (Subtype.coe_lt_coe.mp hlt2)
          (fun u hzu hus ↦ hcont_as u (lt_of_le_of_lt (Subtype.coe_le_coe.mp hz₂_mem.1.1) hzu) hus)
          fun x hx ↦ ⟨⟨z₂.2.1.trans_lt hx.1, hx.2.trans_le s.2.2⟩, fun h0 ↦ ?_⟩
        have hxZ : x ∈ Z := ⟨⟨hz₂_mem.1.1.trans hx.1.le, hx.2.le⟩, by
          change f (clampUnit x) = 0
          rw [clampUnit_of_mem ⟨z₂.2.1.trans hx.1.le, hx.2.le.trans s.2.2⟩]; exact h0⟩
        exact not_lt_of_ge (le_csSup hZ_bdd_above hxZ) hx.1
    -- Part 2: `[z₁, z₂]` (`f z₂ - f z₁ = 0 = ∫ x in z₁..z₂, g₀ x`)
    have h_part2 : ∫ x in z₁.1..z₂.1, g₀ x = 0 := by
      change ∫ x in z₁_val..z₂_val, g₀ x = 0
      rcases eq_or_lt_of_le hz₁₂ with heq12 | hlt12
      · rw [heq12, intervalIntegral.integral_same]
      rw [intervalIntegral.integral_of_le hz₁₂, integral_Ioc_eq_integral_Ioo]
      let Q_mid : Set ℚ := {q : ℚ | (q : ℝ) ∈ nonzeroIoo f ∩ Set.Ioo z₁_val z₂_val}
      rcases Q_mid.eq_empty_or_nonempty with hQ_emp | hQ_ne
      · have h0_on : ∀ x ∈ Set.Ioo z₁_val z₂_val, g₀ x = 0 := by
          intro x hx
          dsimp only [g₀]
          refine Set.indicator_of_notMem (fun hxU ↦ ?_) g_lim
          obtain ⟨δ_q, hδ_q, hb_q⟩ := Metric.isOpen_iff.mp (hopen.inter isOpen_Ioo) x ⟨hxU, hx⟩
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ_q / 2 by linarith)
          have hq_in : q ∈ Q_mid := hb_q (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
          exact Set.notMem_empty q (hQ_emp ▸ hq_in)
        exact (setIntegral_congr_fun measurableSet_Ioo h0_on).trans (by simp)
      · obtain ⟨q_enum, hq_range⟩ := (Set.to_countable Q_mid).exists_eq_range hQ_ne
        have hq_in (i : ℕ) : (q_enum i : ℝ) ∈ nonzeroIoo f ∩ Set.Ioo z₁_val z₂_val := by
          have : q_enum i ∈ Q_mid := hq_range ▸ Set.mem_range_self i
          exact this
        let qPt (i : ℕ) : unitInterval :=
          ⟨(q_enum i : ℝ), (nonzeroIoo_subset_Ioo f (hq_in i).1).1.le,
            (nonzeroIoo_subset_Ioo f (hq_in i).1).2.le⟩
        have hqPt_U (i : ℕ) : (qPt i).1 ∈ nonzeroIoo f := (hq_in i).1
        -- Every excursion of `qPt i` lies inside `(z₁_val, z₂_val)` and integrates `g₀` to `0`
        have hexc_sub_mid (i : ℕ) :
            z₁_val ≤ excursionLeft f (qPt i) ∧ excursionRight f (qPt i) ≤ z₂_val := by
          obtain ⟨_, ha_lt, hb_gt, _, hsub_q, _, _, _⟩ :=
            excursion_interval_props hf0 hjump (hqPt_U i)
          refine ⟨?_, ?_⟩
          · by_contra hlt_z1
            have hz1_in : z₁_val ∈ Set.Ioo (excursionLeft f (qPt i)) (excursionRight f (qPt i)) :=
              ⟨not_le.mp hlt_z1, (hq_in i).2.1.trans hb_gt⟩
            exact (hsub_q hz1_in).2 hfz₁
          · by_contra hgt_z2
            have hz2_in : z₂_val ∈ Set.Ioo (excursionLeft f (qPt i)) (excursionRight f (qPt i)) :=
              ⟨ha_lt.trans (hq_in i).2.2, not_le.mp hgt_z2⟩
            exact (hsub_q hz2_in).2 hfz₂
        have hexc_int_zero (i : ℕ) :
            ∫ x in Set.Ioo (excursionLeft f (qPt i)) (excursionRight f (qPt i)), g₀ x = 0 := by
          obtain ⟨ha0_i, ha_lt_i, hb_gt_i, hb1_i, hsub_i, _, hb_notU, hfa_i⟩ :=
            excursion_interval_props hf0 hjump (hqPt_U i)
          obtain ⟨hz1_le_a, hb_le_z2⟩ := hexc_sub_mid i
          let α_i : unitInterval :=
            ⟨excursionLeft f (qPt i), ha0_i, (ha_lt_i.trans hb_gt_i).le.trans hb1_i⟩
          let β_i : unitInterval :=
            ⟨excursionRight f (qPt i), ha0_i.trans (ha_lt_i.trans hb_gt_i).le, hb1_i⟩
          have hfα : f α_i = 0 := hfa_i α_i.2
          have hfβ : f β_i = 0 := by
            rcases eq_or_lt_of_le hb1_i with hb_eq1 | hb_lt1
            · have hz2_eq1 : z₂_val = 1 := le_antisymm z₂.2.2 (hb_eq1 ▸ hb_le_z2)
              have hβ_eq_z2 : β_i = z₂ := Subtype.ext (hb_eq1.trans hz2_eq1.symm)
              rw [hβ_eq_z2, hfz₂]
            · by_contra hne0
              exact hb_notU ⟨⟨ha0_i.trans_lt (ha_lt_i.trans hb_gt_i), hb_lt1⟩, hne0⟩
          have hcont_sub_i : ∀ u : unitInterval, α_i < u → u ≤ β_i → ContinuousAt f u := by
            intro u hau hub
            refine hcont_as u ?_ ?_
            · exact Subtype.coe_lt_coe.mp
                ((hz₁_mem.1.1.trans hz1_le_a).trans_lt (Subtype.coe_lt_coe.mpr hau))
            · exact Subtype.coe_le_coe.mp
                ((Subtype.coe_le_coe.mpr hub).trans (hb_le_z2.trans hz₂_mem.1.2))
          have hdiff := hint_open_sub α_i β_i (Subtype.coe_lt_coe.mp (ha_lt_i.trans hb_gt_i))
            hcont_sub_i hsub_i
          rw [hfα, hfβ, sub_self,
            intervalIntegral.integral_of_le (ha_lt_i.trans hb_gt_i).le,
            integral_Ioc_eq_integral_Ioo] at hdiff
          exact hdiff.symm
        let S_k (k : ℕ) : Finset (ℝ × ℝ) :=
          (Finset.range (k + 1)).image fun i ↦ (excursionLeft f (qPt i), excursionRight f (qPt i))
        let W_k (k : ℕ) : Set ℝ := ⋃ p ∈ S_k k, Set.Ioo p.1 p.2
        have hWk_meas (k : ℕ) : MeasurableSet (W_k k) :=
          Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
        have hWk_int0 (k : ℕ) : ∫ x in Set.Ioo z₁_val z₂_val, (W_k k).indicator g₀ x = 0 := by
          have hsub_Wk : W_k k ⊆ Set.Ioo z₁_val z₂_val := by
            intro x hx
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨(hexc_sub_mid i).1.trans_lt hxp.1, hxp.2.trans_le (hexc_sub_mid i).2⟩
          rw [setIntegral_indicator (hWk_meas k), Set.inter_eq_self_of_subset_right hsub_Wk]
          have hdisj_Sk : PairwiseDisjoint (S_k k : Set (ℝ × ℝ)) (fun p ↦ Set.Ioo p.1 p.2) := by
            intro p₁ hp₁ p₂ hp₂ hne
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
            rcases excursion_eq_or_disjoint hf0 hjump (hqPt_U i₁) (hqPt_U i₂) with heq | hd
            · exact absurd heq hne
            · exact hd
          rw [integral_biUnion_finset (S_k k) (fun _ _ ↦ measurableSet_Ioo) hdisj_Sk
            fun p hp ↦ hg₀_int1.mono_set fun x hx ↦
              ⟨z₁.2.1.trans (hsub_Wk (Set.mem_biUnion hp hx)).1.le,
               (hsub_Wk (Set.mem_biUnion hp hx)).2.le.trans z₂.2.2⟩]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          exact hexc_int_zero i
        have hpt_tend : ∀ x ∈ Set.Ioo z₁_val z₂_val,
            Tendsto (fun k : ℕ ↦ (W_k k).indicator g₀ x) atTop (𝓝 (g₀ x)) := by
          intro x hx
          by_cases hxU : x ∈ nonzeroIoo f
          · let xPt : unitInterval := ⟨x, z₁.2.1.trans hx.1.le, hx.2.le.trans z₂.2.2⟩
            have hxPt_U : xPt.1 ∈ nonzeroIoo f := hxU
            obtain ⟨_, ha_x, hb_x, _, hsub_x, _, _, _⟩ := excursion_interval_props hf0 hjump hxPt_U
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (lt_min hb_x hx.2 : x < min (excursionRight f xPt) z₂_val)
            have hq_mid : q ∈ Q_mid :=
              ⟨hsub_x ⟨ha_x.trans hq1, lt_of_lt_of_le hq2 (min_le_left _ _)⟩,
              ⟨hx.1.trans hq1, lt_of_lt_of_le hq2 (min_le_right _ _)⟩⟩
            obtain ⟨i₀, hi₀⟩ := Set.mem_range.mp (hq_range ▸ hq_mid)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop i₀] with k hk
            have heq_exc : (excursionLeft f (qPt i₀), excursionRight f (qPt i₀)) =
                (excursionLeft f xPt, excursionRight f xPt) := by
              rcases excursion_eq_or_disjoint hf0 hjump (hqPt_U i₀) hxPt_U with heq | hd
              · exact heq
              · exfalso
                have hqi : (q_enum i₀ : ℝ) = (q : ℝ) := congrArg Rat.cast hi₀
                obtain ⟨_, ha_q, hb_q, _, _, _, _, _⟩ :=
                  excursion_interval_props hf0 hjump (hqPt_U i₀)
                have h1_in : (q_enum i₀ : ℝ) ∈
                    Set.Ioo (excursionLeft f (qPt i₀)) (excursionRight f (qPt i₀)) :=
                  ⟨ha_q, hb_q⟩
                have h2_in : (q_enum i₀ : ℝ) ∈
                    Set.Ioo (excursionLeft f xPt) (excursionRight f xPt) :=
                  ⟨hqi ▸ (ha_x.trans hq1), hqi ▸ lt_of_lt_of_le hq2 (min_le_left _ _)⟩
                exact Set.disjoint_left.mp hd h1_in h2_in
            have hx_Wk : x ∈ W_k k := by
              refine Set.mem_iUnion₂.mpr ⟨(excursionLeft f (qPt i₀), excursionRight f (qPt i₀)),
                Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), ?_⟩
              rw [heq_exc]
              exact ⟨ha_x, hb_x⟩
            exact (Set.indicator_of_mem hx_Wk g₀).symm
          · have hg0x : g₀ x = 0 := Set.indicator_of_notMem hxU g_lim
            have hind0 (k : ℕ) : (W_k k).indicator g₀ x = 0 :=
              Set.indicator_apply_eq_zero.mpr fun _ ↦ hg0x
            simp [hind0, hg0x]
        have hg₀_Ioo : IntegrableOn g₀ (Set.Ioo z₁_val z₂_val) volume :=
          hg₀_int1.mono_set fun x hx ↦ ⟨z₁.2.1.trans hx.1.le, hx.2.le.trans z₂.2.2⟩
        have hdom := tendsto_integral_of_dominated_convergence
          (μ := volume.restrict (Set.Ioo z₁_val z₂_val))
          (fun x ↦ |g₀ x|)
          (fun k ↦ hg₀_Ioo.aestronglyMeasurable.indicator (hWk_meas k))
          hg₀_Ioo.abs
          (fun k ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            by_cases hx : x ∈ W_k k <;> simp [hx])
          ((ae_restrict_mem measurableSet_Ioo).mono hpt_tend)
        simp_rw [hWk_int0] at hdom
        exact tendsto_nhds_unique tendsto_const_nhds hdom |>.symm
    -- Reassemble `[a, z₁] + [z₁, z₂] + [z₂, s] = [a, s]`
    have hi_a_z1 : IntervalIntegrable g₀ volume a.1 z₁.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz₁_mem.1.1).mpr
        (hg₀_int1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc a.2.1 z₁.2.2)))
    have hi_z1_z2 : IntervalIntegrable g₀ volume z₁.1 z₂.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz₁₂).mpr
        (hg₀_int1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc z₁.2.1 z₂.2.2)))
    have hi_z2_s : IntervalIntegrable g₀ volume z₂.1 s.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz₂_mem.1.2).mpr
        (hg₀_int1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc z₂.2.1 s.2.2)))
    have hsum12 := intervalIntegral.integral_add_adjacent_intervals hi_a_z1 hi_z1_z2
    have hsum123 := intervalIntegral.integral_add_adjacent_intervals
      (hi_a_z1.trans hi_z1_z2) hi_z2_s
    rw [← hsum123, ← hsum12, ← h_part1, h_part2, ← h_part3, hfz₁, hfz₂]
    ring

/-! ### Section 3.1.2: Local LDP Upper Bound -/

/-- **Local LDP Upper Bound (§3.1.2, `wr1.tex` lines 534–693)**:
for any reset rate `0 < r`, any Wiener process `B` independent of a rate-`r` Poisson process `ν`,
and any `u : Lp ℝ 1 unitLebesgue`,
`⨅ ε > 0, limsup_{n → ∞} invSpeed n * log P(ξ_n ∈ ball u ε) ≤ -(resettingRate r u : EReal)`. -/
theorem iInf_limsup_ball_rescaledWienerResetting_le {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (_hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    (u : Lp ℝ 1 unitLebesgue) :
    (⨅ (ε : ℝ) (_ : 0 < ε),
      limsup (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log
            ((P.map (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n))
              (Metric.ball u ε))) atTop) ≤
      -(resettingRate r u : EReal) := by
  have := hν.isProbabilityMeasure
  let ξ_lp := rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous
  let ξ_cad := rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous
  let w_path := rescaledBrownianPath B hB_cont
  set J : EReal := ⨅ (ε : ℝ) (_ : 0 < ε),
    limsup (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
        ENNReal.log ((P.map (ξ_lp n)) (Metric.ball u ε))) atTop
  -- First note `J ≤ 0`
  have hJ_le0 : J ≤ 0 := by
    refine iInf₂_le_of_le 1 zero_lt_one ?_
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans_eq (limsup_const (0 : EReal))
    have hm := measurable_rescaledWienerResettingLpOne hB_meas hB_cont hν.measurable hν.monotone
      hν.right_continuous n
    have hle1 : (P.map (ξ_lp n)) (Metric.ball u 1) ≤ 1 := by
      rw [Measure.map_apply hm Metric.isOpen_ball.measurableSet]
      exact prob_le_one
    exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle1)
      (EReal.coe_nonneg.mpr (NNReal.coe_nonneg (invSpeed _ n)))).trans_eq (by simp)
  have hJ_le_limsup (ε : ℝ) (hε : 0 < ε) :
      J ≤ limsup (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (ξ_lp n)) (Metric.ball u ε))) atTop :=
    iInf₂_le ε hε
  -- Finite-threshold criterion: `(-C : EReal) ≤ U(ε)` for all `ε > 0` implies `I(u) ≤ ofReal C`
  suffices hcrit : ∀ C : ℝ, 0 ≤ C →
      (∀ ε : ℝ, 0 < ε → ((-C : ℝ) : EReal) ≤
        limsup (fun n : ℕ ↦
          ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
            ENNReal.log ((P.map (ξ_lp n)) (Metric.ball u ε))) atTop) →
      resettingRate r u ≤ ENNReal.ofReal C by
    generalize J = J₀ at hJ_le0 hJ_le_limsup ⊢
    match J₀ with
    | ⊥ => exact bot_le
    | ⊤ => exact absurd hJ_le0 (not_le.mpr EReal.zero_lt_top)
    | (z : ℝ) =>
      have hz0 : z ≤ 0 := EReal.coe_le_coe_iff.mp (hJ_le0.trans_eq EReal.coe_zero.symm)
      have hrate := hcrit (-z) (by linarith) fun ε hε ↦ by
        simpa only [neg_neg] using hJ_le_limsup ε hε
      have hneg := EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate)
      rwa [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_neg, neg_neg] at hneg
  intro C hC hU
  -- Step U1: `u ∈ closure (boundedVariationCadlagSet 1 M_bv)`, giving `f : CadlagUnitInterval`
  let N_bv : ℝ := C + 1
  have hN_bv : 0 < N_bv := by positivity
  let S_bv : Set (Lp ℝ 1 unitLebesgue) :=
    closure (boundedVariationCadlagSet 1 (2 * Real.sqrt (2 * N_bv)))
  have hu_mem_bv : u ∈ S_bv := by
    by_contra hu_not
    obtain ⟨δ, hδ, hball_compl⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl u hu_not
    let ε₀ : ℝ := δ / 4
    have hε₀ : 0 < ε₀ := by positivity
    have hsub_cth : Metric.ball u ε₀ ⊆ (Metric.cthickening (2 * ε₀) S_bv)ᶜ := by
      intro v hv hv_cth
      have hv_th : v ∈ Metric.thickening (3 * ε₀) S_bv :=
        Metric.cthickening_subset_thickening' (by positivity) (by linarith) S_bv hv_cth
      obtain ⟨y, hy_S, hdy⟩ := Metric.mem_thickening_iff.mp hv_th
      have hy_ball : y ∈ Metric.ball u δ := by
        rw [Metric.mem_ball] at hv ⊢
        have := dist_triangle y v u
        rw [dist_comm v y] at hdy
        dsimp only [ε₀] at hv hdy
        linarith
      exact hball_compl hy_ball hy_S
    have hub_bv := limsup_compl_cthickening_boundedVariation_le 1 ENNReal.one_ne_top
      hB hB_meas hB_cont hν.measurable hν.monotone hν.right_continuous hν.eval_zero hN_bv hε₀
    have hcongr_bv : limsup (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (ξ_lp n)) (Metric.cthickening (2 * ε₀) S_bv)ᶜ)) atTop =
        limsup (fun n : ℕ ↦
          (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log ((P.map (ξ_lp n)) (Metric.cthickening (2 * ε₀) S_bv)ᶜ)) atTop :=
      limsup_congr ((eventually_gt_atTop 0).mono fun n hn ↦
        invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _)
    have hle_N : (-C : EReal) ≤ (-N_bv : EReal) :=
      (hU ε₀ hε₀).trans <|
        ((limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub_cth))
            (EReal.coe_nonneg.mpr (invSpeed _ n).2))).trans_eq hcongr_bv).trans hub_bv
    have hlt_N : (-N_bv : EReal) < (-C : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      dsimp only [N_bv]; linarith
    exact not_lt_of_ge hle_N hlt_N
  obtain ⟨f, hf_cont1, hf_eq_u⟩ :=
    exists_cadlag_of_mem_closure_boundedVariationCadlagSet (by positivity) hu_mem_bv
  -- Step U2: Compact `K₀ ⊆ C(unitInterval, ℝ)`, `f 0 = 0`, and jump-to-zero property
  obtain ⟨K_w, hKw_comp, hKw_tail⟩ :=
    isExponentiallyTight_iff_forall_real.mp
      (isExponentiallyTight_rescaledBrownian_continuous hB hB_meas hB_cont) (C + 2)
  let K₀ : Set C(unitInterval, ℝ) := K_w ∩ {w | w 0 = 0}
  have hK0_comp : IsCompact K₀ :=
    hKw_comp.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hU_K0 : ∀ ε : ℝ, 0 < ε → (-C : EReal) ≤
      limsup (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P ({ω | w_path n ω ∈ K₀} ∩
            {ω | dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε}))) atTop := by
    intro ε hε
    have hle_add (n : ℕ) : ((P.map (ξ_lp n)) (Metric.ball u ε)) ≤
        P ({ω | w_path n ω ∈ K₀} ∩
          {ω | dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε}) +
        ((P.map (w_path n)) K_wᶜ) := by
      rw [Measure.map_apply (measurable_rescaledWienerResettingLpOne hB_meas hB_cont hν.measurable
        hν.monotone hν.right_continuous n) Metric.isOpen_ball.measurableSet,
        Measure.map_apply (measurable_rescaledBrownianPath hB_meas hB_cont n)
          hKw_comp.isClosed.isOpen_compl.measurableSet]
      have hsub : ξ_lp n ⁻¹' Metric.ball u ε ⊆
          (({ω | w_path n ω ∈ K₀} ∩
            {ω | dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε}) ∪
            {ω | B 0 ω ≠ 0}) ∪ (w_path n ⁻¹' K_wᶜ) := by
        intro ω hω
        by_cases hw_in : w_path n ω ∈ K_w
        · by_cases h0 : B 0 ω = 0
          · have hw0 : w_path n ω 0 = 0 := by
              rw [rescaledBrownianPath_apply]
              have h0_eq : (⟨(n : ℝ) * (0 : unitInterval).1,
                  mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ : ℝ≥0) = 0 := by
                ext; simp
              rw [(congrArg (fun u : ℝ≥0 ↦ B u ω) h0_eq).trans h0, mul_zero]
            refine Or.inl (Or.inl ⟨⟨hw_in, hw0⟩, ?_⟩)
            rw [hf_eq_u]; exact hω
          · exact Or.inl (Or.inr h0)
        · exact Or.inr hw_in
      calc P (ξ_lp n ⁻¹' Metric.ball u ε)
          ≤ P (({ω | w_path n ω ∈ K₀} ∩
              {ω | dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε}) ∪
                {ω | B 0 ω ≠ 0}) + P (w_path n ⁻¹' K_wᶜ) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ P ({ω | w_path n ω ∈ K₀} ∩
              {ω | dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε}) +
              P {ω | B 0 ω ≠ 0} + P (w_path n ⁻¹' K_wᶜ) :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = P ({ω | w_path n ω ∈ K₀} ∩
              {ω | dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε}) +
              P (w_path n ⁻¹' K_wᶜ) := by
            rw [ae_iff.mp hB.eval_zero_ae_eq_zero, add_zero]
    have hmax := ((hU ε hε).trans (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle_add n))
        (EReal.coe_nonneg.mpr (invSpeed _ n).2)))).trans_eq
      (limsup_mul_log_add (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop) _ _)
    rcases le_max_iff.mp hmax with h1 | h2
    · exact h1
    · exfalso
      have hlt_C : ((-(C + 2) : ℝ) : EReal) < ((-C : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      exact not_lt_of_ge h2 (hKw_tail.trans hlt_C)
  obtain ⟨hf0, hjump⟩ := cadlag_zero_and_jump_zero_of_good_trajectories hB_cont hν.monotone
    hν.right_continuous hK0_comp hf_cont1 fun ε hε ↦ by
      obtain ⟨n, ω, hn1, hwK, hd⟩ := exists_witness_of_neg_le_limsup (hU_K0 ε hε)
      exact ⟨n, ω, hn1, hwK, hd⟩
  -- Step U4: Countable exhaustion of `nonzeroIoo f` using Step U3
  let Q_all : Set ℚ := {q : ℚ | (q : ℝ) ∈ nonzeroIoo f}
  rcases Q_all.eq_empty_or_nonempty with hQ_emp | hQ_ne
  · -- `nonzeroIoo f = ∅`, hence `u = 0` and `resettingRate r u = 0 ≤ ofReal C`
    have hu_zero : u = 0 := by
      rw [← hf_eq_u]
      ext1
      have hnot1 : ∀ᵐ x ∂unitLebesgue, x < 1 := by
        rw [ae_iff, unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
        have hsub : {x : ℝ | ¬ x < 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} :=
          fun x ⟨hnot, _, hx1⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hx1 (not_lt.mp hnot))
        exact le_antisymm ((measure_mono hsub).trans_eq (measure_singleton 1)) bot_le
      filter_upwards [cadlagToLpOne_coeFn f, Lp.coeFn_zero ℝ 1 unitLebesgue,
        ae_restrict_mem measurableSet_Icc, hnot1] with x hfx h0x hxIcc hxlt1
      rw [hfx, h0x, Pi.zero_apply, clampUnit_of_mem hxIcc]
      rcases eq_or_lt_of_le hxIcc.1 with rfl | hxpos
      · exact hf0
      · by_contra hne
        have hxU : x ∈ nonzeroIoo f := ⟨⟨hxpos, hxlt1⟩, hne⟩
        obtain ⟨δ_q, hδ_q, hb_q⟩ := Metric.isOpen_iff.mp (isOpen_nonzeroIoo hjump) x hxU
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ_q / 2 by linarith)
        have hq_in : q ∈ Q_all := hb_q (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
        exact Set.notMem_empty q (hQ_emp ▸ hq_in)
    rw [hu_zero, resettingRate_zero]
    exact zero_le
  · obtain ⟨q_enum, hq_range⟩ := (Set.to_countable Q_all).exists_eq_range hQ_ne
    have hq_U (i : ℕ) : (q_enum i : ℝ) ∈ nonzeroIoo f := by
      have : q_enum i ∈ Q_all := hq_range ▸ Set.mem_range_self i
      exact this
    let qPt (i : ℕ) : unitInterval :=
      ⟨(q_enum i : ℝ), (nonzeroIoo_subset_Ioo f (hq_U i)).1.le,
        (nonzeroIoo_subset_Ioo f (hq_U i)).2.le⟩
    have hqPt_U (i : ℕ) : (qPt i).1 ∈ nonzeroIoo f := hq_U i
    let P_fin (k : ℕ) : Finset (ℝ × ℝ) :=
      (Finset.range (k + 1)).image fun i ↦ (excursionLeft f (qPt i), excursionRight f (qPt i))
    have hP_ne (k : ℕ) : (P_fin k).Nonempty :=
      ⟨(excursionLeft f (qPt 0), excursionRight f (qPt 0)),
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩
    have hP_prop (k : ℕ) : ∀ p ∈ P_fin k, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ha0, hat, htb, hb1, _, _, _, _⟩ := excursion_interval_props hf0 hjump (hqPt_U i)
      exact ⟨ha0, hat.trans htb, hb1⟩
    have hP_disj (k : ℕ) : ∀ p₁ ∈ P_fin k, ∀ p₂ ∈ P_fin k, p₁ ≠ p₂ →
        Disjoint (Set.Ioo p₁.1 p₁.2) (Set.Ioo p₂.1 p₂.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
      rcases excursion_eq_or_disjoint hf0 hjump (hqPt_U i₁) (hqPt_U i₂) with heq | hd
      · exact absurd heq hne
      · exact hd
    -- Monotone open approximations `U_k ⊆ nonzeroIoo f` with `⋃ k, U_k = nonzeroIoo f`
    let shrinkL (k : ℕ) (p : ℝ × ℝ) : ℝ := p.1 + min ((p.2 - p.1) / 3) (1 / ((k : ℝ) + 3))
    let shrinkR (k : ℕ) (p : ℝ × ℝ) : ℝ := p.2 - min ((p.2 - p.1) / 3) (1 / ((k : ℝ) + 3))
    let U_k (k : ℕ) : Set ℝ := ⋃ p ∈ P_fin k, Set.Ioo (shrinkL k p) (shrinkR k p)
    have hUk_mono : Monotone U_k := by
      intro k₁ k₂ hk x hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      refine Set.mem_iUnion₂.mpr ⟨(excursionLeft f (qPt i), excursionRight f (qPt i)),
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hk 1))), ?_⟩
      have hdiv_le : 1 / ((k₂ : ℝ) + 3) ≤ 1 / ((k₁ : ℝ) + 3) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 3)
      have hmin_le : min ((excursionRight f (qPt i) - excursionLeft f (qPt i)) / 3)
          (1 / ((k₂ : ℝ) + 3)) ≤
          min ((excursionRight f (qPt i) - excursionLeft f (qPt i)) / 3) (1 / ((k₁ : ℝ) + 3)) :=
        min_le_min le_rfl hdiv_le
      exact ⟨by dsimp only [shrinkL] at hxp ⊢; linarith [hxp.1],
        by dsimp only [shrinkR] at hxp ⊢; linarith [hxp.2]⟩
    have hUk_iUnion : (⋃ k : ℕ, U_k k) = nonzeroIoo f := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun k x hx ↦ ?_) (fun x hxU ↦ ?_)
      · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨_, hat, htb, _, hsub_i, _, _, _⟩ := excursion_interval_props hf0 hjump (hqPt_U i)
        have hmin_pos : 0 < min ((excursionRight f (qPt i) - excursionLeft f (qPt i)) / 3)
            (1 / ((k : ℝ) + 3)) := lt_min (by linarith) (by positivity)
        exact hsub_i ⟨by dsimp only [shrinkL] at hxp; linarith [hxp.1],
          by dsimp only [shrinkR] at hxp; linarith [hxp.2]⟩
      · let xPt : unitInterval :=
          ⟨x, (nonzeroIoo_subset_Ioo f hxU).1.le, (nonzeroIoo_subset_Ioo f hxU).2.le⟩
        have hxPt_U : xPt.1 ∈ nonzeroIoo f := hxU
        obtain ⟨_, ha_x, hb_x, _, hsub_x, _, _, _⟩ := excursion_interval_props hf0 hjump hxPt_U
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb_x
        have hq_all : q ∈ Q_all := hsub_x ⟨ha_x.trans hq1, hq2⟩
        obtain ⟨i₀, hi₀⟩ := Set.mem_range.mp (hq_range ▸ hq_all)
        have heq_exc : (excursionLeft f (qPt i₀), excursionRight f (qPt i₀)) =
            (excursionLeft f xPt, excursionRight f xPt) := by
          rcases excursion_eq_or_disjoint hf0 hjump (hqPt_U i₀) hxPt_U with heq | hd
          · exact heq
          · exfalso
            have hqi : (q_enum i₀ : ℝ) = (q : ℝ) := congrArg Rat.cast hi₀
            obtain ⟨_, ha_q, hb_q, _, _, _, _, _⟩ := excursion_interval_props hf0 hjump (hqPt_U i₀)
            have h1_in : (q_enum i₀ : ℝ) ∈
                Set.Ioo (excursionLeft f (qPt i₀)) (excursionRight f (qPt i₀)) := ⟨ha_q, hb_q⟩
            have h2_in : (q_enum i₀ : ℝ) ∈
                Set.Ioo (excursionLeft f xPt) (excursionRight f xPt) :=
              ⟨hqi ▸ (ha_x.trans hq1), hqi ▸ hq2⟩
            exact Set.disjoint_left.mp hd h1_in h2_in
        let d_x : ℝ := min (x - excursionLeft f xPt) (excursionRight f xPt - x)
        have hdx : 0 < d_x := lt_min (sub_pos.mpr ha_x) (sub_pos.mpr hb_x)
        obtain ⟨N_x, hN_x⟩ := exists_nat_gt (1 / d_x)
        let k := max i₀ N_x
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr
          ⟨(excursionLeft f (qPt i₀), excursionRight f (qPt i₀)),
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (le_max_left i₀ N_x))), ?_⟩⟩
        have h1k : 1 / ((k : ℝ) + 3) < d_x := by
          rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hdx]
          exact hN_x.trans (by
            have : (N_x : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right i₀ N_x); linarith)
        have hmin_lt : min ((excursionRight f xPt - excursionLeft f xPt) / 3)
            (1 / ((k : ℝ) + 3)) < d_x := (min_le_right _ _).trans_lt h1k
        have hd1 := min_le_left (x - excursionLeft f xPt) (excursionRight f xPt - x)
        have hd2 := min_le_right (x - excursionLeft f xPt) (excursionRight f xPt - x)
        rw [heq_exc]
        exact ⟨by dsimp only [shrinkL]; linarith, by dsimp only [shrinkR]; linarith⟩
    -- Apply Step U3 at each level `k`
    have hex_level : ∀ k : ℕ, ∃ (V_k : ℝ) (w_k : C(unitInterval, ℝ)),
        ENNReal.ofReal V_k = volume (U_k k) ∧
        0 ≤ V_k ∧ (r : ℝ) * V_k ≤ C ∧
        cameronMartinRate w_k ≤ ENNReal.ofReal (C - (r : ℝ) * V_k) ∧
        ∀ i ≤ k, ∀ u₁ u₂ : unitInterval,
          shrinkL k (excursionLeft f (qPt i), excursionRight f (qPt i)) ≤ u₁.1 →
          u₁ ≤ u₂ →
          u₂.1 ≤ shrinkR k (excursionLeft f (qPt i), excursionRight f (qPt i)) →
          f u₂ - f u₁ = w_k u₂ - w_k u₁ := by
      intro k
      obtain ⟨m, _, A, B, hAB_mem, hAB_surj, hAB_prop, hAB_ord⟩ :=
        sort_disjoint_excursion_finset (P_fin k) (hP_ne k) (hP_prop k) (hP_disj k)
      let a_k (j : Fin m) : ℝ := shrinkL k (A j, B j)
      let b_k (j : Fin m) : ℝ := shrinkR k (A j, B j)
      have hab_k (j : Fin m) : a_k j < b_k j := by
        dsimp only [a_k, b_k, shrinkL, shrinkR]
        have hlt := (hAB_prop j).2.1
        have hle : min ((B j - A j) / 3) (1 / ((k : ℝ) + 3)) ≤ (B j - A j) / 3 := min_le_left _ _
        linarith
      have hAa (j : Fin m) : A j < a_k j := by
        dsimp only [a_k, shrinkL]
        have hpos : 0 < min ((B j - A j) / 3) (1 / ((k : ℝ) + 3)) :=
          lt_min (by linarith [(hAB_prop j).2.1]) (by positivity)
        linarith
      have hbB (j : Fin m) : b_k j < B j := by
        dsimp only [b_k, shrinkR]
        have hpos : 0 < min ((B j - A j) / 3) (1 / ((k : ℝ) + 3)) :=
          lt_min (by linarith [(hAB_prop j).2.1]) (by positivity)
        linarith
      have hsub_k (j : Fin m) : Set.Icc (a_k j) (b_k j) ⊆ nonzeroIoo f := by
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (hAB_mem j)
        obtain ⟨_, _, _, _, hsub_i, _, _, _⟩ := excursion_interval_props hf0 hjump (hqPt_U i)
        have hA : excursionLeft f (qPt i) = A j := congrArg Prod.fst heq
        have hB : excursionRight f (qPt i) = B j := congrArg Prod.snd heq
        intro x hx
        exact hsub_i ⟨by rw [hA]; linarith [hAa j, hx.1], by rw [hB]; linarith [hbB j, hx.2]⟩
      have hord_k : ∀ {j₁ j₂ : Fin m}, j₁ < j₂ → b_k j₁ < a_k j₂ := fun hij ↦
        (hbB _).trans ((hAB_ord hij).trans_lt (hAa _))
      obtain ⟨hpen_k, w_k, hcm_k, hdiff_k⟩ :=
        finite_intervals_cameronMartin_witness hB hB_meas hB_cont hν hindep hK0_comp hC hf0 hjump
          hU_K0 hab_k hsub_k hord_k
      let V_k : ℝ := ∑ j : Fin m, (b_k j - a_k j)
      have hVk_nn : 0 ≤ V_k := Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hab_k j).le
      have hUk_eq : U_k k = ⋃ j ∈ (Finset.univ : Finset (Fin m)), Set.Ioo (a_k j) (b_k j) := by
        ext x; simp only [U_k, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
        exact ⟨fun ⟨p, hp, hxp⟩ ↦ by
            obtain ⟨j, hjA, hjB⟩ := hAB_surj p hp
            refine ⟨j, ?_⟩
            dsimp only [a_k, b_k]
            rwa [hjA, hjB, Prod.mk.eta],
          fun ⟨j, hxj⟩ ↦ ⟨(A j, B j), hAB_mem j, hxj⟩⟩
      have hdisj_ab : PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
          (fun j ↦ Set.Ioo (a_k j) (b_k j)) := by
        intro j₁ _ j₂ _ hne
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hord_k hlt, hx2.1]
        · exact absurd rfl hne
        · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx2.2, hord_k hgt, hx1.1]
      have hvol_Uk : ENNReal.ofReal V_k = volume (U_k k) := by
        rw [hUk_eq, measure_biUnion_finset hdisj_ab (fun _ _ ↦ measurableSet_Ioo)]
        dsimp only [V_k]
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.mpr (hab_k j).le]
        exact Finset.sum_congr rfl fun j _ ↦ (Real.volume_Ioo).symm
      refine ⟨V_k, w_k, hvol_Uk, hVk_nn, hpen_k, hcm_k, fun i hik u₁ u₂ hu₁ hu₁₂ hu₂ ↦ ?_⟩
      have hp_in : (excursionLeft f (qPt i), excursionRight f (qPt i)) ∈ P_fin k :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
      obtain ⟨j, hjA, hjB⟩ := hAB_surj _ hp_in
      have hu1_in : u₁.1 ∈ Set.Icc (a_k j) (b_k j) := by
        dsimp only [a_k, b_k]; rw [hjA, hjB]
        exact ⟨hu₁, (Subtype.coe_le_coe.mpr hu₁₂).trans hu₂⟩
      have hu2_in : u₂.1 ∈ Set.Icc (a_k j) (b_k j) := by
        dsimp only [a_k, b_k]; rw [hjA, hjB]
        exact ⟨hu₁.trans (Subtype.coe_le_coe.mpr hu₁₂), hu₂⟩
      have h1 := hdiff_k j u₁ hu1_in
      have h2 := hdiff_k j u₂ hu2_in
      linarith
    choose V_seq w_seq hV_vol hV_nn hV_pen hw_cm hw_exc using hex_level
    -- Compactness of `{w | cameronMartinRate w ≤ ofReal C}` gives a convergent subsequence `w_lim`
    have hw_in_sub (k : ℕ) : cameronMartinRate (w_seq k) ≤ ENNReal.ofReal C :=
      (hw_cm k).trans (ENNReal.ofReal_le_ofReal
        (by linarith [mul_nonneg r.coe_nonneg (hV_nn k)]))
    obtain ⟨w_lim, _, φ, hφ_mono, hw_tend⟩ :=
      (isGoodRateFunction_cameronMartinRate.isCompact_sublevel (ENNReal.ofReal C)
        ENNReal.ofReal_ne_top).isSeqCompact hw_in_sub
    -- Convergence `V_seq k → (volume (nonzeroIoo f)).toReal`
    have hvol_fin : volume (nonzeroIoo f) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Icc])
        (measure_mono ((nonzeroIoo_subset_Ioo f).trans Set.Ioo_subset_Icc_self))
    have hV_tend : Tendsto V_seq atTop (𝓝 (volume (nonzeroIoo f)).toReal) := by
      have hm_tend : Tendsto (fun k ↦ volume (U_k k)) atTop (𝓝 (volume (nonzeroIoo f))) := by
        rw [← hUk_iUnion]
        exact MeasureTheory.tendsto_measure_iUnion_atTop hUk_mono
      have hto_tend := (ENNReal.tendsto_toReal hvol_fin).comp hm_tend
      refine hto_tend.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hV_vol k, ENNReal.toReal_ofReal (hV_nn k)]
    have hpen_lim : (r : ℝ) * (volume (nonzeroIoo f)).toReal ≤ C :=
      le_of_tendsto (tendsto_const_nhds.mul hV_tend) (Eventually.of_forall hV_pen)
    have hcm_lim : cameronMartinRate w_lim ≤
        ENNReal.ofReal (C - (r : ℝ) * (volume (nonzeroIoo f)).toReal) := by
      have hlsc := isGoodRateFunction_cameronMartinRate.lowerSemicontinuous
      refine le_of_forall_lt_imp_le_of_dense fun α hα ↦ ?_
      have hev_gt : ∀ᶠ k : ℕ in atTop, α < cameronMartinRate (w_seq (φ k)) :=
        hw_tend.eventually (hlsc.isOpen_preimage α |>.mem_nhds hα)
      have hrhs_tend : Tendsto (fun k ↦ ENNReal.ofReal (C - (r : ℝ) * V_seq (φ k))) atTop
          (𝓝 (ENNReal.ofReal (C - (r : ℝ) * (volume (nonzeroIoo f)).toReal))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hV_tend.comp hφ_mono.tendsto_atTop)))
      exact ge_of_tendsto hrhs_tend (hev_gt.mono fun k hk ↦ hk.le.trans (hw_cm (φ k)))
    -- Verify `hexc_eq` on every excursion component of `nonzeroIoo f`
    have hexc_eq : ∀ t : unitInterval, t.1 ∈ nonzeroIoo f →
        ∀ u₁ u₂ : unitInterval,
          excursionLeft f t < u₁.1 → u₁ ≤ u₂ → u₂.1 < excursionRight f t →
            f u₂ - f u₁ = w_lim u₂ - w_lim u₁ := by
      intro t htU u₁ u₂ hu₁ hu₁₂ hu₂
      obtain ⟨_, ha_t, hb_t, _, hsub_t, _, _, _⟩ := excursion_interval_props hf0 hjump htU
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb_t
      have hq_all : q ∈ Q_all := hsub_t ⟨ha_t.trans hq1, hq2⟩
      obtain ⟨i₀, hi₀⟩ := Set.mem_range.mp (hq_range ▸ hq_all)
      have heq_exc : (excursionLeft f (qPt i₀), excursionRight f (qPt i₀)) =
          (excursionLeft f t, excursionRight f t) := by
        rcases excursion_eq_or_disjoint hf0 hjump (hqPt_U i₀) htU with heq | hd
        · exact heq
        · exfalso
          have hqi : (q_enum i₀ : ℝ) = (q : ℝ) := congrArg Rat.cast hi₀
          obtain ⟨_, ha_q, hb_q, _, _, _, _, _⟩ := excursion_interval_props hf0 hjump (hqPt_U i₀)
          have h1_in : (q_enum i₀ : ℝ) ∈
              Set.Ioo (excursionLeft f (qPt i₀)) (excursionRight f (qPt i₀)) := ⟨ha_q, hb_q⟩
          have h2_in : (q_enum i₀ : ℝ) ∈
              Set.Ioo (excursionLeft f t) (excursionRight f t) :=
            ⟨hqi ▸ (ha_t.trans hq1), hqi ▸ hq2⟩
          exact Set.disjoint_left.mp hd h1_in h2_in
      obtain ⟨heq_L, heq_R⟩ := Prod.mk.inj heq_exc
      let gap : ℝ := min (u₁.1 - excursionLeft f t) (excursionRight f t - u₂.1)
      have hgap : 0 < gap := lt_min (sub_pos.mpr hu₁) (sub_pos.mpr hu₂)
      obtain ⟨N_g, hN_g⟩ := exists_nat_gt (1 / gap)
      have hev_eq : ∀ᶠ k : ℕ in atTop, f u₂ - f u₁ = w_seq (φ k) u₂ - w_seq (φ k) u₁ := by
        filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop (max i₀ N_g)] with k hk
        have hik : i₀ ≤ φ k := (le_max_left i₀ N_g).trans hk
        have h1k : 1 / (((φ k : ℕ) : ℝ) + 3) < gap := by
          rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hgap]
          exact hN_g.trans (by
            have : (N_g : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr ((le_max_right i₀ N_g).trans hk)
            linarith)
        refine hw_exc (φ k) i₀ hik u₁ u₂ ?_ hu₁₂ ?_
        · dsimp only [shrinkL]
          rw [heq_L, heq_R]
          have hle := (min_le_right ((excursionRight f t - excursionLeft f t) / 3)
            (1 / (((φ k : ℕ) : ℝ) + 3))).trans h1k.le
          linarith [min_le_left (u₁.1 - excursionLeft f t) (excursionRight f t - u₂.1)]
        · dsimp only [shrinkR]
          rw [heq_L, heq_R]
          have hle := (min_le_right ((excursionRight f t - excursionLeft f t) / 3)
            (1 / (((φ k : ℕ) : ℝ) + 3))).trans h1k.le
          linarith [min_le_right (u₁.1 - excursionLeft f t) (excursionRight f t - u₂.1)]
      have hw_diff_tend : Tendsto (fun k ↦ w_seq (φ k) u₂ - w_seq (φ k) u₁) atTop
          (𝓝 (w_lim u₂ - w_lim u₁)) :=
        (((Continuous.tendsto (by fun_prop : Continuous fun w : C(unitInterval, ℝ) ↦ w u₂) _).comp
          hw_tend).sub
          ((Continuous.tendsto (by fun_prop : Continuous fun w : C(unitInterval, ℝ) ↦ w u₁) _).comp
            hw_tend))
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev_eq) hw_diff_tend
    -- Conclude `resettingRate r u ≤ ENNReal.ofReal C` via `IsResettingL2Rep`
    rw [← hf_eq_u, resettingRate_cadlagToLpOne r hf0 hjump]
    refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ ↦ ?_
    have hcm_lt : cameronMartinRate w_lim < cameronMartinRate w_lim + ε' :=
      ENNReal.lt_add_right (hcm_lim.trans_lt ENNReal.ofReal_lt_top).ne
        (ENNReal.coe_pos.mpr hε').ne'
    conv_lhs at hcm_lt => rw [cameronMartinRate_def]
    obtain ⟨g_lim, hlt1⟩ := iInf_lt_iff.mp hcm_lt
    obtain ⟨⟨hg_lp, hw_rep⟩, hlt2⟩ := iInf_lt_iff.mp hlt1
    have hrep₀ := isResettingL2Rep_indicator_of_excursion_eq hf0 hjump hf_cont1 hg_lp hw_rep hexc_eq
    rw [resettingRateCadlag_eq_of_isResettingL2Rep r hf0 hjump hrep₀,
      volume_nonzeroIcc_eq_volume_nonzeroIoo, setIntegral_nonzeroIcc_eq_nonzeroIoo]
    have hint_le : ∫ x in nonzeroIoo f, ((nonzeroIoo f).indicator g_lim x) ^ 2 ≤
        ∫ x in Set.Icc (0 : ℝ) 1, g_lim x ^ 2 := by
      have hcongr : ∫ x in nonzeroIoo f, ((nonzeroIoo f).indicator g_lim x) ^ 2 =
          ∫ x in nonzeroIoo f, g_lim x ^ 2 :=
        setIntegral_congr_fun (isOpen_nonzeroIoo hjump).measurableSet fun x hx ↦ by simp [hx]
      rw [hcongr]
      exact setIntegral_mono_set (integrableOn_sq_of_memLp hg_lp)
        (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall ((nonzeroIoo_subset_Ioo f).trans Set.Ioo_subset_Icc_self))
    have hvol_eq : (r : ℝ≥0∞) * volume (nonzeroIoo f) =
        ENNReal.ofReal ((r : ℝ) * (volume (nonzeroIoo f)).toReal) := by
      rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal hvol_fin]
    calc (r : ℝ≥0∞) * volume (nonzeroIoo f) +
          ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIoo f, ((nonzeroIoo f).indicator g_lim x) ^ 2)
        ≤ ENNReal.ofReal ((r : ℝ) * (volume (nonzeroIoo f)).toReal) +
            (cameronMartinRate w_lim + ε') := by
          rw [hvol_eq]
          exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans hlt2.le)
      _ ≤ ENNReal.ofReal ((r : ℝ) * (volume (nonzeroIoo f)).toReal) +
            ENNReal.ofReal (C - (r : ℝ) * (volume (nonzeroIoo f)).toReal) + ε' := by
          rw [← add_assoc]
          exact add_le_add (add_le_add le_rfl hcm_lim) le_rfl
      _ = ENNReal.ofReal C + ε' := by
          rw [← ENNReal.ofReal_add (mul_nonneg r.coe_nonneg ENNReal.toReal_nonneg)
            (sub_nonneg.mpr hpen_lim)]
          ring_nf

/-! ### Theorem 1 (`\label{t.1}`), Goodness of `resettingRate`, Remark 1, and Case-1 Disproof -/

/-- Exact local LDP representation for `resettingRate r` (`0 < r`) on any probability space
carrying an independent Wiener process and rate-`r` Poisson process. -/
theorem neg_resettingRate_eq_iInf_limsup_ball {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    (u : Lp ℝ 1 unitLebesgue) :
    -(resettingRate r u : EReal) =
      ⨅ (ε : ℝ) (_ : 0 < ε),
        limsup (fun n : ℕ ↦
          ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
            ENNReal.log
              ((P.map (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n))
                (Metric.ball u ε))) atTop := by
  refine le_antisymm ?_
    (iInf_limsup_ball_rescaledWienerResetting_le hr hB hB_meas hB_cont hν hindep u)
  refine le_iInf₂ fun ε hε ↦ ?_
  have hlow := le_liminf_ball_rescaledWienerResetting hr hB hB_meas hB_cont hν hindep u hε
  have hcongr : liminf (fun n : ℕ ↦
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log
        ((P.map (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n))
          (Metric.ball u ε))) atTop =
      liminf (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log
          ((P.map (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n))
            (Metric.ball u ε))) atTop :=
    liminf_congr ((eventually_gt_atTop 0).mono fun n hn ↦
      (invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _).symm)
  exact (hlow.trans_eq hcongr).trans liminf_le_limsup

/-- `resettingRate r` (`0 < r`) is lower semicontinuous on $L^1([0, 1])$. -/
theorem lowerSemicontinuous_resettingRate {r : ℝ≥0} (hr : 0 < r) :
    LowerSemicontinuous (resettingRate r) := by
  have hν := isPoissonProcess_stdResettingPoisson r
  have heq := fun u ↦ neg_resettingRate_eq_iInf_limsup_ball hr
    isPreBrownianReal_stdResettingBrownian measurable_stdResettingBrownian
    continuous_stdResettingBrownian hν (indepFun_stdResettingBrownian_stdResettingPoisson r) u
  intro u a ha
  have hneg_lt : -(resettingRate r u : EReal) < -(a : EReal) :=
    EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr ha)
  rw [heq u] at hneg_lt
  obtain ⟨ε, hlt1⟩ := iInf_lt_iff.mp hneg_lt
  obtain ⟨hε, hlt2⟩ := iInf_lt_iff.mp hlt1
  refine Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun v hv ↦ ?_⟩
  have hsub : Metric.ball v (ε / 2) ⊆ Metric.ball u ε := fun w hw ↦ by
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w v u]
  have hneg_v : -(resettingRate r v : EReal) < -(a : EReal) := by
    rw [heq v]
    refine (iInf₂_le (ε / 2) (half_pos hε)).trans_lt ?_
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
        (EReal.coe_nonneg.mpr (invSpeed _ n).2))).trans_lt hlt2
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.neg_lt_neg_iff.mp hneg_v)

/-- `resettingRate r` (`0 < r`) is a **good rate function** on $L^1([0, 1])$: it is lower
semicontinuous and all of its finite sublevel sets are compact. -/
theorem isGoodRateFunction_resettingRate {r : ℝ≥0} (hr : 0 < r) :
    IsGoodRateFunction (resettingRate r) := by
  have hν := isPoissonProcess_stdResettingPoisson r
  refine isGoodRateFunction_of_ball_bounds_of_isExponentiallyTight
    (l := atTop) (ε := invSpeed fun n : ℕ ↦ (n : ℝ))
    (μ := fun n ↦ stdResettingMeasure.map
      (rescaledWienerResettingLpOne stdResettingBrownian (stdResettingPoisson r)
        continuous_stdResettingBrownian hν.monotone hν.right_continuous n))
    (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop)
    (eventually_invSpeed_pos tendsto_natCast_atTop_atTop)
    (lowerSemicontinuous_resettingRate hr)
    (isExponentiallyTight_rescaledWienerResetting_lpOne
      isPreBrownianReal_stdResettingBrownian measurable_stdResettingBrownian
      continuous_stdResettingBrownian hν.measurable hν.monotone hν.right_continuous hν.eval_zero)
    (fun u δ hδ ↦ ?_)
    (fun u ↦ iInf_limsup_ball_rescaledWienerResetting_le hr
      isPreBrownianReal_stdResettingBrownian measurable_stdResettingBrownian
      continuous_stdResettingBrownian hν (indepFun_stdResettingBrownian_stdResettingPoisson r) u)
  have hlow := le_liminf_ball_rescaledWienerResetting hr
    isPreBrownianReal_stdResettingBrownian measurable_stdResettingBrownian
    continuous_stdResettingBrownian hν (indepFun_stdResettingBrownian_stdResettingPoisson r) u hδ
  refine hlow.trans_eq (liminf_congr ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
  exact (invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _).symm

/-- **Theorem 1 (`\label{t.1}`, `wr1.tex` lines 380–390)**:
for any reset rate `0 < r` and any probability space `(Ω, P)` carrying a standard Brownian motion
`B` independent of a homogeneous rate-`r` Poisson process `ν`, the rescaled resetting Wiener
trajectories $\xi_n(t) = n^{-1}\xi(n t)$ satisfy a full large deviation principle on
$L^1([0, 1])$ at speed $n \to +\infty$ with good rate functional `resettingRate r`. -/
theorem hasLDP_rescaledWienerResetting_lpOne {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n))
      (resettingRate r) := by
  refine hasLDP_of_ball_bounds_of_isExponentiallyTight
    (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop)
    (eventually_invSpeed_pos tendsto_natCast_atTop_atTop)
    (lowerSemicontinuous_resettingRate hr)
    (isExponentiallyTight_rescaledWienerResetting_lpOne hB hB_meas hB_cont
      hν.measurable hν.monotone hν.right_continuous hν.eval_zero)
    (fun u δ hδ ↦ ?_)
    (fun u ↦ iInf_limsup_ball_rescaledWienerResetting_le hr hB hB_meas hB_cont hν hindep u)
  have hlow := le_liminf_ball_rescaledWienerResetting hr hB hB_meas hB_cont hν hindep u hδ
  refine hlow.trans_eq (liminf_congr ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
  exact (invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _).symm

/-- Unconditional concrete realization of **Theorem 1** on `StdResettingSpace` for every reset rate
`0 < r`. -/
theorem hasLDP_stdResettingWiener_lpOne {r : ℝ≥0} (hr : 0 < r) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ stdResettingMeasure.map
        (rescaledWienerResettingLpOne stdResettingBrownian (stdResettingPoisson r)
          continuous_stdResettingBrownian (isPoissonProcess_stdResettingPoisson r).monotone
          (isPoissonProcess_stdResettingPoisson r).right_continuous n))
      (resettingRate r) :=
  hasLDP_rescaledWienerResetting_lpOne hr isPreBrownianReal_stdResettingBrownian
    measurable_stdResettingBrownian continuous_stdResettingBrownian
    (isPoissonProcess_stdResettingPoisson r)
    (indepFun_stdResettingBrownian_stdResettingPoisson r)

/-- **Remark 1 (`wr1.tex` lines 392–399)**:
for every $p \in [1, \infty)$ (`1 ≤ p`, `p ≠ ∞`) and `0 < r`, the rescaled resetting Wiener
trajectories satisfy a full large deviation principle on $L^p([0, 1])$ at speed $n \to +\infty$
with rate functional `resettingRateLp p r`. -/
theorem hasLDP_rescaledWienerResetting_lp {Ω : Type*} [MeasurableSpace Ω]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledWienerResettingLp p B ν hB_cont hν.monotone hν.right_continuous n))
      (resettingRateLp p r) := by
  have hmap_eq : (fun n : ℕ ↦
      (P.map (rescaledWienerResettingLp p B ν hB_cont hν.monotone hν.right_continuous n)).map
        (lpToLpOne p)) =
      fun n ↦ P.map
        (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n) := by
    ext n : 1
    rw [Measure.map_map (continuous_lpToLpOne p).measurable
      (measurable_rescaledWienerResettingLp p hp_top hB_meas hB_cont hν.measurable hν.monotone
        hν.right_continuous n)]
    congr 1; funext ω
    exact lpToLpOne_cadlagToLp p _
  have hldp1 := hasLDP_rescaledWienerResetting_lpOne hr hB hB_meas hB_cont hν hindep
  rw [← hmap_eq] at hldp1
  exact hasLDP_of_continuous_injective_map
    (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop)
    (continuous_lpToLpOne p) (lpToLpOne_injective p)
    (isExponentiallyTight_rescaledWienerResetting_lp p hp_top hB hB_meas hB_cont
      hν.measurable hν.monotone hν.right_continuous hν.eval_zero)
    hldp1

/-- `resettingRateLp p r` (`1 ≤ p < ∞`, `0 < r`) is a **good rate function** on $L^p([0, 1])$. -/
theorem isGoodRateFunction_resettingRateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {r : ℝ≥0} (hr : 0 < r) :
    IsGoodRateFunction (resettingRateLp p r) := by
  have hν := isPoissonProcess_stdResettingPoisson r
  have hmap_eq : (fun n : ℕ ↦
      (stdResettingMeasure.map
        (rescaledWienerResettingLp p stdResettingBrownian (stdResettingPoisson r)
          continuous_stdResettingBrownian hν.monotone hν.right_continuous n)).map (lpToLpOne p)) =
      fun n ↦ stdResettingMeasure.map
        (rescaledWienerResettingLpOne stdResettingBrownian (stdResettingPoisson r)
          continuous_stdResettingBrownian hν.monotone hν.right_continuous n) := by
    ext n : 1
    rw [Measure.map_map (continuous_lpToLpOne p).measurable
      (measurable_rescaledWienerResettingLp p hp_top measurable_stdResettingBrownian
        continuous_stdResettingBrownian hν.measurable hν.monotone hν.right_continuous n)]
    congr 1; funext ω
    exact lpToLpOne_cadlagToLp p _
  have hldp1 := hasLDP_stdResettingWiener_lpOne hr
  rw [← hmap_eq] at hldp1
  exact isGoodRateFunction_comp_of_continuous_injective_map
    (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop)
    (continuous_lpToLpOne p) (lpToLpOne_injective p)
    (isExponentiallyTight_rescaledWienerResetting_lp p hp_top
      isPreBrownianReal_stdResettingBrownian measurable_stdResettingBrownian
      continuous_stdResettingBrownian hν.measurable hν.monotone hν.right_continuous hν.eval_zero)
    hldp1

/-- **Case-1 Source Discrepancy Disproof (Theorem 1 literal Condition 3)**:
for every `0 < r`, the rescaled resetting Wiener process on `StdResettingSpace` does **not**
satisfy the LDP on $L^1([0, 1])$ with `literalResettingRate r`, because `literalResettingRate r`
evaluates to at most `r < ⊤` on `cantorStaircase` whereas the unique true LDP rate `resettingRate r`
evaluates to `⊤`. -/
theorem not_hasLDP_stdResettingWiener_literalResettingRate {r : ℝ≥0} (hr : 0 < r) :
    ¬ HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ stdResettingMeasure.map
        (rescaledWienerResettingLpOne stdResettingBrownian (stdResettingPoisson r)
          continuous_stdResettingBrownian (isPoissonProcess_stdResettingPoisson r).monotone
          (isPoissonProcess_stdResettingPoisson r).right_continuous n))
      (literalResettingRate r) := by
  intro hlit
  have heq := (hasLDP_stdResettingWiener_lpOne hr).rate_unique hlit
  have hval := congrFun heq (continuousToLpOne cantorStaircase)
  rw [resettingRate_cantorStaircase_eq_top r] at hval
  have hle := literalResettingRate_cantorStaircase_le r
  rw [← hval] at hle
  exact ENNReal.coe_ne_top (top_le_iff.mp hle)

end Papers.arxiv_2512_06325
