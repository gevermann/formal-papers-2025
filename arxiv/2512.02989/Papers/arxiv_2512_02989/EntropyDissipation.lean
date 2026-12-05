module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2512_02989.ContinuousEntropy
public import Papers.arxiv_2512_02989.KineticEntropy
public import Papers.arxiv_2512_02989.SchemeProperties

import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Shallow Water Entropy Dissipation on 2-Canal Networks (`arXiv:2512.02989v1`, §4.4)

Formalization under standard Lean axioms of Section 4.4 Proposition 2 (`main_Tenna.tex:720-745`)
of Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks: Application to Shallow Water
and Blood Flow Equations* (`arXiv:2512.02989v1`), building on the one-cell Perthame semi-circle
kinetic Lax–Friedrichs entropy inequality (`swEntropy_conservativeUpdate_lf_le` in
`KineticEntropy.lean`) and the explicit 2-canal relaxation scheme (`SchemeProperties.lean`).

## Main declarations

* `twoCanalStep_sw_entropy_sum_le`: cellwise summed discrete Lax–Friedrichs entropy inequality
  (`main_Tenna.tex:724`) under CFL and dry-safe Perthame subcharacteristic wave-speed bounds on
  all canal cells and the junction intermediate state `uStar`.
* `twoCanalStep_sw_entropy_telescoped_le`: telescoped 2-canal entropy balance (`main_Tenna.tex:733`)
  cancelling external no-flux boundary entropy fluxes and isolating the junction flux difference
  `swLFEntropyFlux g lamL (UL NL) uStar - swLFEntropyFlux g lamR uStar (UR 1)`.
* `twoCanalStep_sw_entropy_dissipation_of_junction_nonneg`: single-step total discrete entropy
  dissipation assuming nonnegativity of the junction Lax–Friedrichs entropy flux jump.
* `twoCanalIter_sw_entropy_dissipation`: multi-step `n`-step total discrete entropy dissipation
  under step-wise CFL, Perthame wave-speed bounds, and junction flux jump nonnegativity.
* `counterexample_prop2_junction_sum_nonzero`, `counterexample_prop2_junction_diff_neg`,
  `counterexample_prop2_global_entropy_increase`: three counterexamples witnessing Proposition 2
  discrepancies (`main_Tenna.tex:720, 737, 741`).

## Source correspondence

* Proposition 2 (`main_Tenna.tex:720-745`): `twoCanalStep_sw_entropy_sum_le` (`main_Tenna.tex:724`),
  `twoCanalStep_sw_entropy_telescoped_le` (`main_Tenna.tex:733`),
  `twoCanalStep_sw_entropy_dissipation_of_junction_nonneg`, and
  `twoCanalIter_sw_entropy_dissipation`.

## Formalization notes

* In `main_Tenna.tex:741`, the proof claims `G_{N_ℓ+1/2,ℓ} + G_{1/2,r} = 0` by conservation of
  entropy flux across the junction; in fact, even on a steady strictly subcritical state, the sum
  `swLFEntropyFlux g lamL (UL NL) uStar + swLFEntropyFlux g lamR uStar (UR 1)` is nonzero
  (`counterexample_prop2_junction_sum_nonzero`), and the telescoped sum yields the difference
  `G_{N_ℓ+1/2,ℓ} - G_{1/2,r}` (`twoCanalStep_sw_entropy_telescoped_le`).
* Even the corrected junction jump `swLFEntropyFlux g lamL (UL NL) uStar - swLFEntropyFlux g lamR
  uStar (UR 1)` can be strictly negative (`counterexample_prop2_junction_diff_neg`).
* Unconditional global discrete entropy dissipation (`main_Tenna.tex:720`) fails on strictly
  subcritical positive initial data satisfying CFL `≤ 1 / 2` and strict Perthame wave-speed
  bounds (`counterexample_prop2_global_entropy_increase`), so Proposition 2 holds conditionally on
  `0 ≤ swLFEntropyFlux g lamL (UL NL) uStar - swLFEntropyFlux g lamR uStar (UR 1)`.
-/

public section

noncomputable section

open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2512_02989

/-! ### 1. Cellwise and Telescoped 2-Canal Discrete Entropy Inequalities -/

section DiscreteEntropyDissipation

private lemma sw_waveSpeed_reflectiveGhost {g lam : ℝ} {u : Fin 2 → ℝ}
    (hu : 0 ≤ u 0 ∧ (u 0 = 0 → u 1 = 0) ∧
      (0 < u 0 → |swVel u| + Real.sqrt (2 * g * u 0) ≤ lam)) :
    0 ≤ reflectiveGhost u 0 ∧ (reflectiveGhost u 0 = 0 → reflectiveGhost u 1 = 0) ∧
      (0 < reflectiveGhost u 0 →
        (|swVel (reflectiveGhost u)| + Real.sqrt (2 * g * reflectiveGhost u 0)) ≤ lam) := by
  refine ⟨by simp [reflectiveGhost_zero, hu.1], fun h0 ↦ ?_, fun hp ↦ ?_⟩
  · simp [reflectiveGhost_one, hu.2.1 (by simpa [reflectiveGhost_zero] using h0)]
  · simpa [reflectiveGhost_zero, swVel_reflectiveGhost, abs_neg] using
      hu.2.2 (by simpa [reflectiveGhost_zero] using hp)

private lemma extLeft_waveSpeed {g : ℝ} {NL : ℤ} (hNL : 1 ≤ NL) {lamL lamR : ℝ}
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧
      (0 < UL i 0 → |swVel (UL i)| + Real.sqrt (2 * g * UL i 0) ≤ lamL))
    (huStarL : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamL))
    {k : ℤ} :
    0 ≤ extLeft NL lamL lamR UL UR k 0 ∧
      (extLeft NL lamL lamR UL UR k 0 = 0 → extLeft NL lamL lamR UL UR k 1 = 0) ∧
      (0 < extLeft NL lamL lamR UL UR k 0 →
        (|swVel (extLeft NL lamL lamR UL UR k)| +
          Real.sqrt (2 * g * extLeft NL lamL lamR UL UR k 0)) ≤ lamL) := by
  by_cases hk0 : k ≤ 0
  · rw [extLeft_of_le_zero NL lamL lamR UL UR hk0]
    exact sw_waveSpeed_reflectiveGhost (hUL 1 (Finset.mem_Icc.mpr ⟨le_rfl, hNL⟩))
  · by_cases hkN : k ≤ NL
    · rw [extLeft_of_mem_Icc lamL lamR UL UR (by omega) hkN]
      exact hUL k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
    · rw [extLeft_of_gt lamL lamR UL UR (by omega) (by omega)]
      exact huStarL

private lemma extRight_waveSpeed {g : ℝ} (NL : ℤ) {NR : ℤ} (hNR : 1 ≤ NR) {lamL lamR : ℝ}
    {UL UR : ℤ → Fin 2 → ℝ}
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧
      (0 < UR j 0 → |swVel (UR j)| + Real.sqrt (2 * g * UR j 0) ≤ lamR))
    (huStarR : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamR))
    {k : ℤ} :
    0 ≤ extRight NL NR lamL lamR UL UR k 0 ∧
      (extRight NL NR lamL lamR UL UR k 0 = 0 → extRight NL NR lamL lamR UL UR k 1 = 0) ∧
      (0 < extRight NL NR lamL lamR UL UR k 0 →
        (|swVel (extRight NL NR lamL lamR UL UR k)| +
          Real.sqrt (2 * g * extRight NL NR lamL lamR UL UR k 0)) ≤ lamR) := by
  by_cases hk0 : k ≤ 0
  · rw [extRight_of_le_zero NL NR lamL lamR UL UR hk0]
    exact huStarR
  · by_cases hkN : k ≤ NR
    · rw [extRight_of_mem_Icc NL lamL lamR UL UR (by omega) hkN]
      exact hUR k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
    · rw [extRight_of_gt NL lamL lamR UL UR (by omega) (by omega)]
      exact sw_waveSpeed_reflectiveGhost (hUR NR (Finset.mem_Icc.mpr ⟨hNR, le_rfl⟩))

/-- Cellwise summed discrete Lax–Friedrichs entropy inequality (`main_Tenna.tex:724`) on the
2-canal shallow water network under CFL and dry-safe Perthame wave-speed bounds. -/
theorem twoCanalStep_sw_entropy_sum_le {g : ℝ} (hg : 0 < g) {NL NR : ℤ}
    (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    (UL UR : ℤ → Fin 2 → ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧
      (0 < UL i 0 → |swVel (UL i)| + Real.sqrt (2 * g * UL i 0) ≤ lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧
      (0 < UR j 0 → |swVel (UR j)| + Real.sqrt (2 * g * UR j 0) ≤ lamR))
    (huStarL : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamL))
    (huStarR : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamR)) :
    let step := twoCanalStep (swFlux g) NL NR dt dx lamL lamR UL UR
    let uL := extLeft NL lamL lamR UL UR
    let uR := extRight NL NR lamL lamR UL UR
    ∑ i ∈ Finset.Icc 1 NL, (swEntropy g (step.1 i) - swEntropy g (UL i) +
      (dt / dx) * (swLFEntropyFlux g lamL (uL i) (uL (i + 1)) -
        swLFEntropyFlux g lamL (uL (i - 1)) (uL i))) +
    ∑ j ∈ Finset.Icc 1 NR, (swEntropy g (step.2 j) - swEntropy g (UR j) +
      (dt / dx) * (swLFEntropyFlux g lamR (uR j) (uR (j + 1)) -
        swLFEntropyFlux g lamR (uR (j - 1)) (uR j))) ≤ 0 := by
  intro step uL uR
  refine add_nonpos (Finset.sum_nonpos fun i hi ↦ ?_) (Finset.sum_nonpos fun j hj ↦ ?_)
  · obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    have hcell := swEntropy_conservativeUpdate_lf_le hg hdt hdx hlamL hcflL (u := uL) (i := i)
      fun _ _ ↦ extLeft_waveSpeed hNL hUL huStarL
    simpa only [step, twoCanalStep_fst_apply, uL,
      extLeft_of_mem_Icc lamL lamR UL UR hi1 hiN] using hcell
  · obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    have hcell := swEntropy_conservativeUpdate_lf_le hg hdt hdx hlamR hcflR (u := uR) (i := j)
      fun _ _ ↦ extRight_waveSpeed NL hNR hUR huStarR
    simpa only [step, twoCanalStep_snd_apply, uR,
      extRight_of_mem_Icc NL lamL lamR UL UR hj1 hjN] using hcell

/-- Telescoped discrete entropy inequality (`main_Tenna.tex:733`) on the 2-canal shallow water
network: external reflective no-flux boundary entropy fluxes vanish, leaving the junction
Lax–Friedrichs entropy flux difference `(dt / dx) * (G_LF(UL NL, uStar) - G_LF(uStar, UR 1))`. -/
theorem twoCanalStep_sw_entropy_telescoped_le {g : ℝ} (hg : 0 < g) {NL NR : ℤ}
    (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    (UL UR : ℤ → Fin 2 → ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧
      (0 < UL i 0 → |swVel (UL i)| + Real.sqrt (2 * g * UL i 0) ≤ lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧
      (0 < UR j 0 → |swVel (UR j)| + Real.sqrt (2 * g * UR j 0) ≤ lamR))
    (huStarL : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamL))
    (huStarR : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamR)) :
    let step := twoCanalStep (swFlux g) NL NR dt dx lamL lamR UL UR
    let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
    (∑ i ∈ Finset.Icc 1 NL, (swEntropy g (step.1 i) - swEntropy g (UL i))) +
      (∑ j ∈ Finset.Icc 1 NR, (swEntropy g (step.2 j) - swEntropy g (UR j))) +
      (dt / dx) * (swLFEntropyFlux g lamL (UL NL) uStar -
        swLFEntropyFlux g lamR uStar (UR 1)) ≤ 0 := by
  intro step uStar
  have hsum := twoCanalStep_sw_entropy_sum_le hg hNL hNR hdt hdx hlamL hlamR hcflL hcflR UL UR
    hUL hUR huStarL huStarR
  dsimp only at hsum
  set uL := extLeft NL lamL lamR UL UR
  set uR := extRight NL NR lamL lamR UL UR
  let FL : ℤ → ℝ := fun k ↦ swLFEntropyFlux g lamL (uL k) (uL (k + 1))
  let FR : ℤ → ℝ := fun k ↦ swLFEntropyFlux g lamR (uR k) (uR (k + 1))
  have htelL : ∑ i ∈ Finset.Icc 1 NL,
      (swLFEntropyFlux g lamL (uL i) (uL (i + 1)) - swLFEntropyFlux g lamL (uL (i - 1)) (uL i)) =
      swLFEntropyFlux g lamL (UL NL) uStar := by
    have hcongr : ∑ i ∈ Finset.Icc 1 NL, (swLFEntropyFlux g lamL (uL i) (uL (i + 1)) -
        swLFEntropyFlux g lamL (uL (i - 1)) (uL i)) =
        ∑ i ∈ Finset.Icc 1 NL, (FL i - FL (i - 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [FL, show i - 1 + 1 = i by omega]
    rw [hcongr, sum_Icc_sub_pred_int FL hNL, show (1 : ℤ) - 1 = 0 by omega]
    have hFL0 : FL 0 = 0 := by
      simp only [FL, uL, show (0 : ℤ) + 1 = 1 by omega,
        extLeft_of_le_zero NL lamL lamR UL UR (le_refl 0),
        extLeft_of_mem_Icc lamL lamR UL UR (le_refl 1) hNL,
        swLFEntropyFlux_reflectiveGhost_left]
    have hFLN : FL NL = swLFEntropyFlux g lamL (UL NL) uStar := by
      simp only [FL, uL, uStar, extLeft_of_mem_Icc lamL lamR UL UR hNL (le_refl NL),
        extLeft_of_gt lamL lamR UL UR (by omega : 0 ≤ NL) (lt_add_one NL)]
    rw [hFL0, hFLN, sub_zero]
  have htelR : ∑ j ∈ Finset.Icc 1 NR,
      (swLFEntropyFlux g lamR (uR j) (uR (j + 1)) - swLFEntropyFlux g lamR (uR (j - 1)) (uR j)) =
      -swLFEntropyFlux g lamR uStar (UR 1) := by
    have hcongr : ∑ j ∈ Finset.Icc 1 NR, (swLFEntropyFlux g lamR (uR j) (uR (j + 1)) -
        swLFEntropyFlux g lamR (uR (j - 1)) (uR j)) =
        ∑ j ∈ Finset.Icc 1 NR, (FR j - FR (j - 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [FR, show j - 1 + 1 = j by omega]
    rw [hcongr, sum_Icc_sub_pred_int FR hNR, show (1 : ℤ) - 1 = 0 by omega]
    have hFRN : FR NR = 0 := by
      simp only [FR, uR, extRight_of_mem_Icc NL lamL lamR UL UR hNR (le_refl NR),
        extRight_of_gt NL lamL lamR UL UR (by omega : 0 ≤ NR) (lt_add_one NR),
        swLFEntropyFlux_reflectiveGhost_right]
    have hFR0 : FR 0 = swLFEntropyFlux g lamR uStar (UR 1) := by
      simp only [FR, uR, uStar, show (0 : ℤ) + 1 = 1 by omega,
        extRight_of_le_zero NL NR lamL lamR UL UR (le_refl 0),
        extRight_of_mem_Icc NL lamL lamR UL UR (le_refl 1) hNR]
    rw [hFRN, hFR0, zero_sub]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    htelL, htelR] at hsum
  linarith

/-- Single-step total discrete entropy dissipation for the 2-canal shallow water scheme when the
junction Lax–Friedrichs entropy flux jump is nonnegative
(`0 ≤ G_LF(UL NL, uStar) - G_LF(uStar, UR 1)`). -/
theorem twoCanalStep_sw_entropy_dissipation_of_junction_nonneg {g : ℝ} (hg : 0 < g) {NL NR : ℤ}
    (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hlamL : 0 < lamL) (hlamR : 0 < lamR)
    (hcflL : (dt / dx) * lamL ≤ 1) (hcflR : (dt / dx) * lamR ≤ 1)
    (UL UR : ℤ → Fin 2 → ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ UL i 0 ∧ (UL i 0 = 0 → UL i 1 = 0) ∧
      (0 < UL i 0 → |swVel (UL i)| + Real.sqrt (2 * g * UL i 0) ≤ lamL))
    (hUR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ UR j 0 ∧ (UR j 0 = 0 → UR j 1 = 0) ∧
      (0 < UR j 0 → |swVel (UR j)| + Real.sqrt (2 * g * UR j 0) ≤ lamR))
    (huStarL : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamL))
    (huStarR : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamR))
    (hJ : let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
      0 ≤ swLFEntropyFlux g lamL (UL NL) uStar - swLFEntropyFlux g lamR uStar (UR 1)) :
    let step := twoCanalStep (swFlux g) NL NR dt dx lamL lamR UL UR
    ∑ i ∈ Finset.Icc 1 NL, swEntropy g (step.1 i) +
        ∑ j ∈ Finset.Icc 1 NR, swEntropy g (step.2 j) ≤
      ∑ i ∈ Finset.Icc 1 NL, swEntropy g (UL i) +
        ∑ j ∈ Finset.Icc 1 NR, swEntropy g (UR j) := by
  intro step
  have htel := twoCanalStep_sw_entropy_telescoped_le hg hNL hNR hdt hdx hlamL hlamR hcflL hcflR
    UL UR hUL hUR huStarL huStarR
  dsimp only at htel hJ
  have hJmul : 0 ≤ (dt / dx) * (swLFEntropyFlux g lamL (UL NL)
      (junctionSolveSW lamL lamR (UL NL) (UR 1)) -
      swLFEntropyFlux g lamR (junctionSolveSW lamL lamR (UL NL) (UR 1)) (UR 1)) :=
    mul_nonneg (div_nonneg hdt hdx.le) hJ
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htel
  linarith

/-- Multi-step `n`-step total discrete entropy dissipation for `twoCanalIter (swFlux g)` under
step-wise CFL, dry-safe Perthame wave-speed bounds, and nonnegative junction entropy flux jumps. -/
theorem twoCanalIter_sw_entropy_dissipation {g : ℝ} (hg : 0 < g) {NL NR : ℤ}
    (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) {dx : ℝ} (hdx : 0 < dx) (dt lamL lamR : ℕ → ℝ)
    (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ)
    (hdt : ∀ k < n, 0 ≤ dt k) (hlamL : ∀ k < n, 0 < lamL k) (hlamR : ∀ k < n, 0 < lamR k)
    (hcflL : ∀ k < n, (dt k / dx) * lamL k ≤ 1) (hcflR : ∀ k < n, (dt k / dx) * lamR k ≤ 1)
    (hUL : ∀ k < n, ∀ i ∈ Finset.Icc 1 NL,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ k
      0 ≤ p.1 i 0 ∧ (p.1 i 0 = 0 → p.1 i 1 = 0) ∧
        (0 < p.1 i 0 → |swVel (p.1 i)| + Real.sqrt (2 * g * p.1 i 0) ≤ lamL k))
    (hUR : ∀ k < n, ∀ j ∈ Finset.Icc 1 NR,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ k
      0 ≤ p.2 j 0 ∧ (p.2 j 0 = 0 → p.2 j 1 = 0) ∧
        (0 < p.2 j 0 → |swVel (p.2 j)| + Real.sqrt (2 * g * p.2 j 0) ≤ lamR k))
    (huStarL : ∀ k < n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ k
      let uStar := junctionSolveSW (lamL k) (lamR k) (p.1 NL) (p.2 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamL k))
    (huStarR : ∀ k < n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ k
      let uStar := junctionSolveSW (lamL k) (lamR k) (p.1 NL) (p.2 1)
      0 ≤ uStar 0 ∧ (uStar 0 = 0 → uStar 1 = 0) ∧
        (0 < uStar 0 → |swVel uStar| + Real.sqrt (2 * g * uStar 0) ≤ lamR k))
    (hJ : ∀ k < n,
      let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ k
      let uStar := junctionSolveSW (lamL k) (lamR k) (p.1 NL) (p.2 1)
      0 ≤ swLFEntropyFlux g (lamL k) (p.1 NL) uStar -
        swLFEntropyFlux g (lamR k) uStar (p.2 1)) :
    let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ n
    dx * ∑ i ∈ Finset.Icc 1 NL, swEntropy g (p.1 i) +
        dx * ∑ j ∈ Finset.Icc 1 NR, swEntropy g (p.2 j) ≤
      dx * ∑ i ∈ Finset.Icc 1 NL, swEntropy g (UL₀ i) +
        dx * ∑ j ∈ Finset.Icc 1 NR, swEntropy g (UR₀ j) := by
  induction n with
  | zero =>
    simp only [twoCanalIter_zero]
    exact le_rfl
  | succ m ih =>
    have hm : m < m + 1 := Nat.lt_succ_self m
    have hstep := twoCanalStep_sw_entropy_dissipation_of_junction_nonneg hg hNL hNR
      (hdt m hm) hdx (hlamL m hm) (hlamR m hm) (hcflL m hm) (hcflR m hm)
      (twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ m).1
      (twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ m).2
      (hUL m hm) (hUR m hm) (huStarL m hm) (huStarR m hm) (hJ m hm)
    have hstep_dx :
        dx * ∑ i ∈ Finset.Icc 1 NL,
            swEntropy g ((twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ (m + 1)).1 i) +
          dx * ∑ j ∈ Finset.Icc 1 NR,
            swEntropy g ((twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ (m + 1)).2 j) ≤
          dx * ∑ i ∈ Finset.Icc 1 NL,
            swEntropy g ((twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ m).1 i) +
          dx * ∑ j ∈ Finset.Icc 1 NR,
            swEntropy g ((twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ m).2 j) := by
      rw [← mul_add, ← mul_add, twoCanalIter_succ]
      exact mul_le_mul_of_nonneg_left hstep hdx.le
    have him := ih (fun k hk ↦ hdt k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hlamL k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hlamR k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hcflL k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hcflR k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hUL k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hUR k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ huStarL k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ huStarR k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hJ k (Nat.lt_succ_of_lt hk))
    linarith

end DiscreteEntropyDissipation

/-! ### 2. Proposition 2 Counterexamples (`main_Tenna.tex:720, 737, 741`) -/

section Proposition2Counterexamples

/-- Counterexample refuting `G_{N_ℓ+1/2,ℓ} + G_{1/2,r} = 0` (`main_Tenna.tex:741`) on a steady
strictly subcritical 2-canal state (`UL _ = ![2, 1]`, `UR _ = ![2, 1]`, `g = 1`, `lamL = lamR = 4`,
`uStar = ![2, 1]`) satisfying strict Perthame wave-speed bounds `< 4`. -/
theorem counterexample_prop2_junction_sum_nonzero :
    let g := (1 : ℝ)
    let NL : ℤ := 1
    let lamL := (4 : ℝ)
    let lamR := (4 : ℝ)
    let UL : ℤ → Fin 2 → ℝ := fun _ ↦ ![2, 1]
    let UR : ℤ → Fin 2 → ℝ := fun _ ↦ ![2, 1]
    let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
    0 < g ∧ 0 < lamL ∧ 0 < lamR ∧
      0 < UL NL 0 ∧ 0 < UR 1 0 ∧ 0 < uStar 0 ∧
      IsSubcriticalSW g (UL NL 0) (swVel (UL NL)) ∧
      IsSubcriticalSW g (UR 1 0) (swVel (UR 1)) ∧
      IsSubcriticalSW g (uStar 0) (swVel uStar) ∧
      (|swVel (UL NL)| + Real.sqrt (2 * g * UL NL 0)) < lamL ∧
      (|swVel (UR 1)| + Real.sqrt (2 * g * UR 1 0)) < lamR ∧
      (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) < lamL ∧
      (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) < lamR ∧
      uStar = ![2, 1] ∧
      swLFEntropyFlux g lamL (UL NL) uStar + swLFEntropyFlux g lamR uStar (UR 1) ≠ 0 := by
  intro g NL lamL lamR UL UR uStar
  have huStar : uStar = ![2, 1] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [uStar, UL, UR, lamL, lamR, junctionSolveSW_zero, junctionSolveSW_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> norm_num
  rw [huStar]
  refine ⟨by norm_num, by norm_num, by norm_num, by dsimp only [UL]; norm_num,
    by dsimp only [UR]; norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals
    simp only [UL, UR, g, lamL, lamR, isSubcriticalSW_iff, swVel_def, swLFEntropyFlux_def,
      swEntropy_def, swEntropyFlux_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [show (2 : ℝ) * 1 * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (2 : ℝ) * 1 * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (2 : ℝ) * 1 * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (2 : ℝ) * 1 * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · norm_num

/-- Counterexample showing that the corrected telescoped junction Lax–Friedrichs entropy flux
difference `G_LF(uL, uStar) - G_LF(uStar, uR)` can be strictly negative on strictly subcritical
positive states satisfying strict Perthame wave-speed bounds. -/
theorem counterexample_prop2_junction_diff_neg :
    let g := (1 : ℝ)
    let lamL := (3 : ℝ)
    let lamR := (3 : ℝ)
    let uL : Fin 2 → ℝ := ![1, 0]
    let uR : Fin 2 → ℝ := ![2, 0]
    let uStar := junctionSolveSW lamL lamR uL uR
    0 < g ∧ 0 < lamL ∧ 0 < lamR ∧
      0 < uL 0 ∧ 0 < uR 0 ∧ 0 < uStar 0 ∧
      IsSubcriticalSW g (uL 0) (swVel uL) ∧
      IsSubcriticalSW g (uR 0) (swVel uR) ∧
      (|swVel uL| + Real.sqrt (2 * g * uL 0)) < lamL ∧
      (|swVel uR| + Real.sqrt (2 * g * uR 0)) < lamR ∧
      (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) < lamL ∧
      (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) < lamR ∧
      uStar = ![3 / 2, -3 / 2] ∧
      swLFEntropyFlux g lamL uL uStar - swLFEntropyFlux g lamR uStar uR < 0 := by
  intro g lamL lamR uL uR uStar
  have huStar : uStar = ![3 / 2, -3 / 2] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [uStar, uL, uR, lamL, lamR, junctionSolveSW_zero, junctionSolveSW_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> norm_num
  have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt3 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  rw [huStar]
  refine ⟨by norm_num, by norm_num, by norm_num, by dsimp only [uL]; norm_num,
    by dsimp only [uR]; norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals
    simp only [uL, uR, g, lamL, lamR, isSubcriticalSW_iff, swVel_def, swLFEntropyFlux_def,
      swEntropy_def, swEntropyFlux_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  · norm_num [Real.sqrt_one]
  · rw [show |(0 : ℝ) / 2| = 0 by norm_num, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [show (2 : ℝ) * 1 * 1 = 2 by norm_num]; linarith
  · rw [show (2 : ℝ) * 1 * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show |((-3 : ℝ) / 2) / (3 / 2)| = 1 by norm_num,
      show (2 : ℝ) * 1 * (3 / 2) = 3 by norm_num]
    linarith
  · rw [show |((-3 : ℝ) / 2) / (3 / 2)| = 1 by norm_num,
      show (2 : ℝ) * 1 * (3 / 2) = 3 by norm_num]
    linarith
  · norm_num

/-- Counterexample refuting unconditional global discrete entropy dissipation
(`main_Tenna.tex:720`): on strictly subcritical positive resting data `UL _ = ![1, 0]`,
`UR _ = ![4, 0]` with `g = 1`, `NL = NR = 1`, `dx = 1`, `dt = 1 / 16`, `lamL = lamR = 8`,
CFL `≤ 1 / 2` on both canals and at the junction, and strict Perthame wave-speed bounds `< 8`
on `UL 1`, `UR 1`, and `uStar = ![5 / 2, -12]`, the total discrete shallow water entropy strictly
increases after one step. -/
theorem counterexample_prop2_global_entropy_increase :
    let g := (1 : ℝ)
    let NL : ℤ := 1
    let NR : ℤ := 1
    let dx := (1 : ℝ)
    let dt := (1 / 16 : ℝ)
    let lamL := (8 : ℝ)
    let lamR := (8 : ℝ)
    let UL : ℤ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let UR : ℤ → Fin 2 → ℝ := fun _ ↦ ![4, 0]
    let uStar := junctionSolveSW lamL lamR (UL NL) (UR 1)
    let step := twoCanalStep (swFlux g) NL NR dt dx lamL lamR UL UR
    0 < g ∧ 0 ≤ dt ∧ 0 < dt ∧ 0 < dx ∧ 0 < lamL ∧ 0 < lamR ∧
      (dt / dx) * lamL ≤ 1 / 2 ∧ (dt / dx) * lamR ≤ 1 / 2 ∧
      (dt / dx) * lamL ≤ 1 ∧ (dt / dx) * lamR ≤ 1 ∧
      (dt / dx) * (|swVel (UL 1)| + Real.sqrt (g * UL 1 0)) ≤ 1 / 2 ∧
      (dt / dx) * (|swVel (UR 1)| + Real.sqrt (g * UR 1 0)) ≤ 1 / 2 ∧
      (dt / dx) * (|swVel uStar| + Real.sqrt (g * uStar 0)) ≤ 1 / 2 ∧
      (dt / dx) * (|swVel (UL 1)| + Real.sqrt (2 * g * UL 1 0)) ≤ 1 / 2 ∧
      (dt / dx) * (|swVel (UR 1)| + Real.sqrt (2 * g * UR 1 0)) ≤ 1 / 2 ∧
      (dt / dx) * (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) ≤ 1 / 2 ∧
      0 < UL 1 0 ∧ 0 < UR 1 0 ∧ 0 < uStar 0 ∧
      IsSubcriticalSW g (UL 1 0) (swVel (UL 1)) ∧
      IsSubcriticalSW g (UR 1 0) (swVel (UR 1)) ∧
      (|swVel (UL 1)| + Real.sqrt (2 * g * UL 1 0)) < lamL ∧
      (|swVel (UR 1)| + Real.sqrt (2 * g * UR 1 0)) < lamR ∧
      (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) < lamL ∧
      (|swVel uStar| + Real.sqrt (2 * g * uStar 0)) < lamR ∧
      uStar = ![5 / 2, -12] ∧
      dx * ∑ i ∈ Finset.Icc 1 NL, swEntropy g (UL i) +
          dx * ∑ j ∈ Finset.Icc 1 NR, swEntropy g (UR j) <
        dx * ∑ i ∈ Finset.Icc 1 NL, swEntropy g (step.1 i) +
          dx * ∑ j ∈ Finset.Icc 1 NR, swEntropy g (step.2 j) := by
  intro g NL NR dx dt lamL lamR UL UR uStar step
  have huStar : uStar = ![5 / 2, -12] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [uStar, UL, UR, lamL, lamR, junctionSolveSW_zero, junctionSolveSW_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> norm_num
  have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt5 : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt8 : Real.sqrt 8 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hstep1 : step.1 1 = ![7 / 4, -6249 / 1280] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [step, twoCanalStep_fst_apply, conservativeUpdate_def,
      extLeft_of_le_zero NL lamL lamR UL UR (show (1 : ℤ) - 1 ≤ 0 by omega),
      extLeft_of_mem_Icc lamL lamR UL UR (show (1 : ℤ) ≤ 1 by omega)
        (show (1 : ℤ) ≤ NL by omega),
      extLeft_of_gt lamL lamR UL UR (show (0 : ℤ) ≤ NL by omega) (show NL < 1 + 1 by omega),
      show (1 : ℤ) - 1 + 1 = 1 by omega]
    rw [show junctionSolveSW lamL lamR (UL NL) (UR 1) = uStar from rfl, huStar]
    simp only [UL, laxFriedrichsFlux_def, swFlux_def, reflectiveGhost_def,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, g, dt, dx, lamL]
    constructor <;> norm_num
  have hstep2 : step.2 1 = ![13 / 4, -1731 / 1280] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [step, twoCanalStep_snd_apply, conservativeUpdate_def,
      extRight_of_le_zero NL NR lamL lamR UL UR (show (1 : ℤ) - 1 ≤ 0 by omega),
      extRight_of_mem_Icc NL lamL lamR UL UR (show (1 : ℤ) ≤ 1 by omega)
        (show (1 : ℤ) ≤ NR by omega),
      extRight_of_gt NL lamL lamR UL UR (show (0 : ℤ) ≤ NR by omega) (show NR < 1 + 1 by omega),
      show (1 : ℤ) - 1 + 1 = 1 by omega]
    rw [show junctionSolveSW lamL lamR (UL NL) (UR 1) = uStar from rfl, huStar]
    simp only [UR, laxFriedrichsFlux_def, swFlux_def, reflectiveGhost_def,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, g, dt, dx, lamR]
    constructor <;> norm_num
  have hwsL : |swVel (UL 1)| + Real.sqrt (2 * g * UL 1 0) < lamL := by
    simp only [UL, g, lamL, swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(0 : ℝ) / 1| = 0 by norm_num, show (2 : ℝ) * 1 * 1 = 2 by norm_num]; linarith
  have hwsR : |swVel (UR 1)| + Real.sqrt (2 * g * UR 1 0) < lamR := by
    simp only [UR, g, lamR, swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(0 : ℝ) / 4| = 0 by norm_num, show (2 : ℝ) * 1 * 4 = 8 by norm_num]; linarith
  have hwsStarL : |swVel uStar| + Real.sqrt (2 * g * uStar 0) < lamL := by
    rw [huStar]
    simp only [g, lamL, swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(-12 : ℝ) / (5 / 2)| = 24 / 5 by norm_num,
      show (2 : ℝ) * 1 * (5 / 2) = 5 by norm_num]; linarith
  have hwsStarR : |swVel uStar| + Real.sqrt (2 * g * uStar 0) < lamR := by
    simpa only [lamL, lamR] using hwsStarL
  have hwsL8 : |swVel (UL 1)| + Real.sqrt (2 * g * UL 1 0) < 8 := by
    dsimp only [lamL] at hwsL; exact hwsL
  have hwsR8 : |swVel (UR 1)| + Real.sqrt (2 * g * UR 1 0) < 8 := by
    dsimp only [lamR] at hwsR; exact hwsR
  have hwsStar8 : |swVel uStar| + Real.sqrt (2 * g * uStar 0) < 8 := by
    dsimp only [lamL] at hwsStarL; exact hwsStarL
  have hsqL : Real.sqrt (g * UL 1 0) ≤ Real.sqrt (2 * g * UL 1 0) :=
    Real.sqrt_le_sqrt (by dsimp only [g, UL]; norm_num)
  have hsqR : Real.sqrt (g * UR 1 0) ≤ Real.sqrt (2 * g * UR 1 0) :=
    Real.sqrt_le_sqrt (by dsimp only [g, UR]; norm_num)
  have hsqStar : Real.sqrt (g * uStar 0) ≤ Real.sqrt (2 * g * uStar 0) :=
    Real.sqrt_le_sqrt (by rw [huStar]; dsimp only [g]; norm_num)
  have hcfl_of : ∀ {x : ℝ}, x < 8 → (dt / dx) * x ≤ 1 / 2 := fun {x} hx ↦
    le_trans (mul_le_mul_of_nonneg_left hx.le (by dsimp only [dt, dx]; norm_num))
      (by dsimp only [dt, dx]; norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hcfl_of (by linarith), hcfl_of (by linarith), hcfl_of (by linarith),
    hcfl_of hwsL8, hcfl_of hwsR8, hcfl_of hwsStar8,
    by dsimp only [UL]; norm_num, by dsimp only [UR]; norm_num, by rw [huStar]; norm_num,
    ?_, ?_, hwsL, hwsR, hwsStarL, hwsStarR, huStar, ?_⟩
  · simp only [UL, g, isSubcriticalSW_iff, swVel_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Real.sqrt_one]
  · simp only [UR, g, isSubcriticalSW_iff, swVel_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(0 : ℝ) / 4| = 0 by norm_num, Real.lt_sqrt (by norm_num)]; norm_num
  · simp only [NL, NR, Finset.Icc_self, Finset.sum_singleton, hstep1, hstep2]
    simp only [UL, UR, dx, g, swEntropy_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Proposition2Counterexamples

end Papers.arxiv_2512_02989
