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

public import PaperLib.Analysis.ConservationLaw.BarotropicWave
public import Papers.arxiv_2512_02989.DiscreteKinetic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shallow Water and Arterial Blood Flow Lax Wave Curves (`arXiv:2512.02989v1`, Appendix A)

Formalization of Appendix A (`\label{Appendix:Solution_Riemann}`, `main_Tenna.tex:1369-1461`)
of Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks: Application to Shallow Water
and Blood Flow Equations* (`arXiv:2512.02989v1`), under standard Lean axioms, bridging shallow
water and inviscid (`ν = 0, α = 1`) arterial Lax wave curves to
`PaperLib.Analysis.ConservationLaw.BarotropicWave`.

## Main declarations

* `swPhiL`, `swPhiR`, `swPhiL_eq_backWaveCurve`, `swPhiR_eq_frontWaveCurve`,
  `existsUnique_swRiemann_nonneg_iff`, `existsUnique_swRiemann_pos_iff`,
  `swPhiL_shock_rankineHugoniot`, `swPhiR_shock_rankineHugoniot`, `swCritPlus`, `swCritMinus`,
  `isCriticalSW_iff_critCurves`, `isCriticalSW_iff_sq`: shallow water Lax wave curves, sharp
  Riemann solvability, Rankine–Hugoniot jump relations, and critical transitional curves.
* `bfPsiL`, `bfPsiR`, `bfPsiL_eq_backWaveCurve`, `bfPsiR_eq_frontWaveCurve`,
  `existsUnique_bfRiemann_nonneg_iff`, `existsUnique_bfRiemann_pos_iff`,
  `bfPsiL_shock_rankineHugoniot`, `bfPsiR_shock_rankineHugoniot`: inviscid arterial Lax wave
  curves, sharp Riemann solvability, and Rankine–Hugoniot jump satisfaction.
* `counterexample_bfPsiL_plus_neg_radicand`, `counterexample_bfPsiL_plus_not_rankineHugoniot`:
  counterexamples to the printed `+` sign in the arterial shock branches
  (`main_Tenna.tex:1449,1457`).
-/

public section

noncomputable section

open ConservationLaw Filter NumericalAnalysis.FiniteVolume Set
open scoped Topology

namespace Papers.arxiv_2512_02989

/-! ### 1. Appendix A.0.1: Shallow Water Riemann Problem on a Flat Bottom -/

section ShallowWaterRiemann

private lemma strictAntiOn_Ici_zero_of_Ioi {f : ℝ → ℝ} (hIoi : StrictAntiOn f (Ioi 0))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hzero : ∀ r, 0 < r → r ≤ r₀ → f r < f 0) :
    StrictAntiOn f (Ici 0) := by
  intro x hx y _ hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · set m := min y r₀
    rcases eq_or_lt_of_le (min_le_left y r₀) with hmy | hmy
    · rw [← hmy]; exact hzero m (lt_min hy_pos hr₀) (min_le_right y r₀)
    · exact (hIoi (lt_min hy_pos hr₀) hy_pos hmy).trans
        (hzero m (lt_min hy_pos hr₀) (min_le_right y r₀))
  · exact hIoi hx_pos hy_pos hxy

private lemma strictMonoOn_Ici_zero_of_Ioi {f : ℝ → ℝ} (hIoi : StrictMonoOn f (Ioi 0))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hzero : ∀ r, 0 < r → r ≤ r₀ → f 0 < f r) :
    StrictMonoOn f (Ici 0) := by
  intro x hx y _ hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · set m := min y r₀
    rcases eq_or_lt_of_le (min_le_left y r₀) with hmy | hmy
    · rw [← hmy]; exact hzero m (lt_min hy_pos hr₀) (min_le_right y r₀)
    · exact (hzero m (lt_min hy_pos hr₀) (min_le_right y r₀)).trans
        (hIoi (lt_min hy_pos hr₀) hy_pos hmy)
  · exact hIoi hx_pos hy_pos hxy

private lemma continuousOn_Ici_zero_of_Ioi_of_le {f g : ℝ → ℝ}
    (hIoi : ContinuousOn f (Ioi 0)) (hg : Continuous g) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (heq : ∀ x ≤ r₀, f x = g x) :
    ContinuousOn f (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · refine hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (heq 0 hr₀.le)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr₀)] with y hy
    exact heq y hy.le
  · exact ((hIoi x hx_pos).continuousAt (Ioi_mem_nhds hx_pos)).continuousWithinAt

private lemma existsUnique_inter_Ici_zero_iff {φL φR : ℝ → ℝ}
    (hcL : ContinuousOn φL (Ici 0)) (hcR : ContinuousOn φR (Ici 0))
    (haL : StrictAntiOn φL (Ici 0)) (hmR : StrictMonoOn φR (Ici 0))
    (htL : Tendsto φL atTop atBot) (htR : Tendsto φR atTop atTop) :
    (∃! x : ℝ, 0 ≤ x ∧ φL x = φR x) ↔ φR 0 ≤ φL 0 := by
  let d : ℝ → ℝ := fun x ↦ φL x - φR x
  have hd_cont : ContinuousOn d (Ici 0) := hcL.sub hcR
  have hd_anti : StrictAntiOn d (Ici 0) := fun x hx y hy hxy ↦
    sub_lt_sub (haL hx hy hxy) (hmR hx hy hxy)
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨x, ⟨hx, heq⟩, _⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · linarith
    · have hlt := hd_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx_pos
      dsimp only [d] at hlt; linarith
  · have ht_bot : Tendsto d atTop atBot := by
      rw [tendsto_atBot]; intro b
      filter_upwards [tendsto_atBot.mp htL (b / 2), tendsto_atTop.mp htR (-b / 2)] with x h1 h2
      dsimp only [d]; linarith
    obtain ⟨b, hb_lt, hb_nn⟩ := ((ht_bot.eventually_lt_atBot 0).and (eventually_ge_atTop 0)).exists
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hb_nn
      (hd_cont.mono Icc_subset_Ici_self) ⟨hb_lt.le, sub_nonneg.mpr hle⟩
    exact ⟨x, ⟨hx_mem.1, sub_eq_zero.mp hx_eq⟩, fun y ⟨hy, hy_eq⟩ ↦
      hd_anti.injOn (mem_Ici.mpr hy) (mem_Ici.mpr hx_mem.1)
        ((sub_eq_zero.mpr hy_eq).trans hx_eq.symm)⟩

private lemma existsUnique_inter_Ioi_zero_iff {φL φR : ℝ → ℝ}
    (hcL : ContinuousOn φL (Ici 0)) (hcR : ContinuousOn φR (Ici 0))
    (haL : StrictAntiOn φL (Ici 0)) (hmR : StrictMonoOn φR (Ici 0))
    (htL : Tendsto φL atTop atBot) (htR : Tendsto φR atTop atTop) :
    (∃! x : ℝ, 0 < x ∧ φL x = φR x) ↔ φR 0 < φL 0 := by
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨x, ⟨hx, heq⟩, _⟩
    linarith [haL (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx,
      hmR (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx]
  · obtain ⟨x, ⟨hx_nn, hx_eq⟩, hx_uniq⟩ :=
      (existsUnique_inter_Ici_zero_iff hcL hcR haL hmR htL htR).mpr hlt.le
    have hx_ne : x ≠ 0 := by rintro rfl; linarith
    exact ⟨x, ⟨lt_of_le_of_ne hx_nn hx_ne.symm, hx_eq⟩, fun y ⟨hy, hy_eq⟩ ↦
      hx_uniq y ⟨hy.le, hy_eq⟩⟩

/-- Shallow water left-going (1-family) Lax wave curve `Φ_ℓ(h)` on a flat bottom. -/
def swPhiL (g hL vL h : ℝ) : ℝ :=
  if h ≤ hL then vL - 2 * (Real.sqrt (g * h) - Real.sqrt (g * hL))
  else vL - (h - hL) * Real.sqrt (g * (h + hL) / (2 * h * hL))

/-- Shallow water right-going (2-family) Lax wave curve `Φ_r(h)` on a flat bottom. -/
def swPhiR (g hR vR h : ℝ) : ℝ :=
  if h ≤ hR then vR + 2 * (Real.sqrt (g * h) - Real.sqrt (g * hR))
  else vR + (h - hR) * Real.sqrt (g * (h + hR) / (2 * h * hR))

theorem swPhiL_def (g hL vL h : ℝ) :
    swPhiL g hL vL h =
      if h ≤ hL then vL - 2 * (Real.sqrt (g * h) - Real.sqrt (g * hL))
      else vL - (h - hL) * Real.sqrt (g * (h + hL) / (2 * h * hL)) := by rfl

theorem swPhiR_def (g hR vR h : ℝ) :
    swPhiR g hR vR h =
      if h ≤ hR then vR + 2 * (Real.sqrt (g * h) - Real.sqrt (g * hR))
      else vR + (h - hR) * Real.sqrt (g * (h + hR) / (2 * h * hR)) := by rfl

@[simp, grind =] theorem swPhiL_self (g hL vL : ℝ) : swPhiL g hL vL hL = vL := by simp [swPhiL_def]
@[simp, grind =] theorem swPhiR_self (g hR vR : ℝ) : swPhiR g hR vR hR = vR := by simp [swPhiR_def]

/-- Dry-bed evaluation `Φ_ℓ(0) = v_ℓ + 2 √(g h_ℓ)` for `0 ≤ h_ℓ`. -/
theorem swPhiL_zero_depth (g : ℝ) {hL : ℝ} (hhL : 0 ≤ hL) (vL : ℝ) :
    swPhiL g hL vL 0 = vL + 2 * Real.sqrt (g * hL) := by
  simp only [swPhiL_def, hhL, ↓reduceIte, mul_zero, Real.sqrt_zero]; ring

/-- Dry-bed evaluation `Φ_r(0) = v_r - 2 √(g h_r)` for `0 ≤ h_r`. -/
theorem swPhiR_zero_depth (g : ℝ) {hR : ℝ} (hhR : 0 ≤ hR) (vR : ℝ) :
    swPhiR g hR vR 0 = vR - 2 * Real.sqrt (g * hR) := by
  simp only [swPhiR_def, hhR, ↓reduceIte, mul_zero, Real.sqrt_zero]; ring

private lemma sw_rarefactionIntegral_eq {g a b : ℝ} (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) :
    rarefactionIntegral (fun r ↦ g * r) a b = 2 * (Real.sqrt (g * b) - Real.sqrt (g * a)) := by
  rw [rarefactionIntegral_def]
  have hmin : 0 < min a b := lt_min ha hb
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x ↦ 2 * Real.sqrt (g * x)) (Real.sqrt (g * s) / s) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hmin (mem_uIcc.mp hs |>.elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))
    have hgs : 0 < g * s := mul_pos hg hs_pos
    refine ((((hasDerivAt_id' s).const_mul g).sqrt hgs.ne').const_mul 2).congr_deriv ?_
    have hsq : Real.sqrt (g * s) ^ 2 = g * s := Real.sq_sqrt hgs.le
    have hsne : Real.sqrt (g * s) ≠ 0 := (Real.sqrt_pos.mpr hgs).ne'
    field_simp [hs_pos.ne', hsne]
    linarith [hsq]
  have hcont : ContinuousOn (fun s ↦ Real.sqrt (g * s) / s) (uIcc a b) :=
    ((continuous_const.mul continuous_id).sqrt.continuousOn).div continuousOn_id fun s hs ↦
      (lt_of_lt_of_le hmin (mem_uIcc.mp hs |>.elim
        (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring

private lemma sw_sqrt_shockJumpFactor_eq {g h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : h₀ < h) :
    Real.sqrt (shockJumpFactor (fun r ↦ (1 / 2 : ℝ) * g * r ^ 2) h₀ h) =
      (h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀)) := by
  have hh_pos : 0 < h := hh₀.trans hh
  have hfac : shockJumpFactor (fun r ↦ (1 / 2 : ℝ) * g * r ^ 2) h₀ h =
      (h - h₀) ^ 2 * (g * (h + h₀) / (2 * h * h₀)) := by
    rw [shockJumpFactor_def]; field_simp [hh₀.ne', hh_pos.ne']; ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hh.le)]

/-- Exact bridge: `swPhiL` coincides on `(0, ∞)` with `ConservationLaw.backWaveCurve` for
shallow water pressure `P(r) = (1 / 2) g r²`. -/
theorem swPhiL_eq_backWaveCurve {g hL h : ℝ} (hg : 0 < g) (hhL : 0 < hL) (hh : 0 < h) (vL : ℝ) :
    swPhiL g hL vL h =
      backWaveCurve (fun r ↦ (1 / 2 : ℝ) * g * r ^ 2) (fun r ↦ g * r) hL vL h := by
  rw [swPhiL_def, backWaveCurve_def]
  split_ifs with hle
  · rw [sw_rarefactionIntegral_eq hg hhL hh]
  · rw [backShockVelocity_def, sw_sqrt_shockJumpFactor_eq hhL (not_le.mp hle)]

/-- Exact bridge: `swPhiR` coincides on `(0, ∞)` with `ConservationLaw.frontWaveCurve` for
shallow water pressure `P(r) = (1 / 2) g r²`. -/
theorem swPhiR_eq_frontWaveCurve {g hR h : ℝ} (hg : 0 < g) (hhR : 0 < hR) (hh : 0 < h) (vR : ℝ) :
    swPhiR g hR vR h =
      frontWaveCurve (fun r ↦ (1 / 2 : ℝ) * g * r ^ 2) (fun r ↦ g * r) hR vR h := by
  rw [swPhiR_def, frontWaveCurve_def]
  split_ifs with hle
  · rw [sw_rarefactionIntegral_eq hg hh hhR]; ring
  · rw [frontShockVelocity_def, shockJumpFactor_symm,
      sw_sqrt_shockJumpFactor_eq hhR (not_le.mp hle)]

private lemma strictMonoOn_swP {g : ℝ} (hg : 0 < g) :
    StrictMonoOn (fun r : ℝ ↦ (1 / 2 : ℝ) * g * r ^ 2) (Ioi 0) := fun x hx y _ hxy ↦ by
  have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by decide)
  nlinarith

private lemma tendsto_swP_atTop {g : ℝ} (hg : 0 < g) :
    Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * g * r ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < (1 / 2 : ℝ) * g by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  change (1 / 2 : ℝ) * g * r ≤ (1 / 2 : ℝ) * g * r ^ 2
  have hr2 : r ≤ r ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hr2 (by positivity)

/-- `swPhiL g hL vL` is strictly decreasing on `[0, ∞)` for `0 < g` and `0 < hL`. -/
theorem strictAntiOn_swPhiL {g hL : ℝ} (hg : 0 < g) (hhL : 0 < hL) (vL : ℝ) :
    StrictAntiOn (swPhiL g hL vL) (Ici 0) := by
  refine strictAntiOn_Ici_zero_of_Ioi ((strictAntiOn_backWaveCurve (strictMonoOn_swP hg)
    (continuous_const.mul continuous_id).continuousOn (fun r hr ↦ mul_pos hg hr) hhL).congr
    (fun r hr ↦ (swPhiL_eq_backWaveCurve hg hhL hr vL).symm)) hhL fun r hr hrL ↦ ?_
  rw [swPhiL_zero_depth g hhL.le vL]
  simp only [swPhiL_def, hrL, ↓reduceIte]
  linarith [Real.sqrt_pos.mpr (mul_pos hg hr)]

/-- `swPhiR g hR vR` is strictly increasing on `[0, ∞)` for `0 < g` and `0 < hR`. -/
theorem strictMonoOn_swPhiR {g hR : ℝ} (hg : 0 < g) (hhR : 0 < hR) (vR : ℝ) :
    StrictMonoOn (swPhiR g hR vR) (Ici 0) := by
  refine strictMonoOn_Ici_zero_of_Ioi ((strictMonoOn_frontWaveCurve (strictMonoOn_swP hg)
    (continuous_const.mul continuous_id).continuousOn (fun r hr ↦ mul_pos hg hr) hhR).congr
    (fun r hr ↦ (swPhiR_eq_frontWaveCurve hg hhR hr vR).symm)) hhR fun r hr hrR ↦ ?_
  rw [swPhiR_zero_depth g hhR.le vR]
  simp only [swPhiR_def, hrR, ↓reduceIte]
  linarith [Real.sqrt_pos.mpr (mul_pos hg hr)]

/-- `swPhiL g hL vL` is continuous on `[0, ∞)` for `0 < g` and `0 < hL`. -/
theorem continuousOn_swPhiL {g hL : ℝ} (hg : 0 < g) (hhL : 0 < hL) (vL : ℝ) :
    ContinuousOn (swPhiL g hL vL) (Ici 0) := by
  refine continuousOn_Ici_zero_of_Ioi_of_le
    ((continuousOn_backWaveCurve (continuous_const.mul (continuous_pow 2)).continuousOn
      (continuous_const.mul continuous_id).continuousOn hhL).congr
      (fun r hr ↦ swPhiL_eq_backWaveCurve hg hhL hr vL))
    (g := fun r ↦ vL - 2 * (Real.sqrt (g * r) - Real.sqrt (g * hL)))
    (by fun_prop) hhL (fun r hr ↦ by simp only [swPhiL_def, hr, ↓reduceIte])

/-- `swPhiR g hR vR` is continuous on `[0, ∞)` for `0 < g` and `0 < hR`. -/
theorem continuousOn_swPhiR {g hR : ℝ} (hg : 0 < g) (hhR : 0 < hR) (vR : ℝ) :
    ContinuousOn (swPhiR g hR vR) (Ici 0) := by
  refine continuousOn_Ici_zero_of_Ioi_of_le
    ((continuousOn_frontWaveCurve (continuous_const.mul (continuous_pow 2)).continuousOn
      (continuous_const.mul continuous_id).continuousOn hhR).congr
      (fun r hr ↦ swPhiR_eq_frontWaveCurve hg hhR hr vR))
    (g := fun r ↦ vR + 2 * (Real.sqrt (g * r) - Real.sqrt (g * hR)))
    (by fun_prop) hhR (fun r hr ↦ by simp only [swPhiR_def, hr, ↓reduceIte])

/-- High-depth limit `lim_{h → +∞} Φ_ℓ(h) = -∞`. -/
theorem tendsto_swPhiL_atTop_atBot {g hL : ℝ} (hg : 0 < g) (hhL : 0 < hL) (vL : ℝ) :
    Tendsto (swPhiL g hL vL) atTop atBot := by
  refine (tendsto_backWaveCurve_atTop_atBot (P' := fun r ↦ g * r)
    (tendsto_swP_atTop hg) hhL (uₗ := vL)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (swPhiL_eq_backWaveCurve hg hhL hh vL).symm

/-- High-depth limit `lim_{h → +∞} Φ_r(h) = +∞`. -/
theorem tendsto_swPhiR_atTop_atTop {g hR : ℝ} (hg : 0 < g) (hhR : 0 < hR) (vR : ℝ) :
    Tendsto (swPhiR g hR vR) atTop atTop := by
  refine (tendsto_frontWaveCurve_atTop_atTop (P' := fun r ↦ g * r)
    (tendsto_swP_atTop hg) hhR (uᵣ := vR)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (swPhiR_eq_frontWaveCurve hg hhR hh vR).symm

/-- Sharp shallow water Riemann solvability on `[0, ∞)`: a unique `h^* ≥ 0` with
`Φ_ℓ(h^*) = Φ_r(h^*)` exists iff `v_r - 2 √(g h_r) ≤ v_ℓ + 2 √(g h_ℓ)`. -/
theorem existsUnique_swRiemann_nonneg_iff {g hL hR : ℝ} (hg : 0 < g) (hhL : 0 < hL)
    (hhR : 0 < hR) (vL vR : ℝ) :
    (∃! h : ℝ, 0 ≤ h ∧ swPhiL g hL vL h = swPhiR g hR vR h) ↔
      vR - 2 * Real.sqrt (g * hR) ≤ vL + 2 * Real.sqrt (g * hL) := by
  rw [← swPhiL_zero_depth g hhL.le vL, ← swPhiR_zero_depth g hhR.le vR]
  exact existsUnique_inter_Ici_zero_iff (continuousOn_swPhiL hg hhL vL)
    (continuousOn_swPhiR hg hhR vR) (strictAntiOn_swPhiL hg hhL vL)
    (strictMonoOn_swPhiR hg hhR vR) (tendsto_swPhiL_atTop_atBot hg hhL vL)
    (tendsto_swPhiR_atTop_atTop hg hhR vR)

/-- Sharp non-vacuum shallow water Riemann solvability on `(0, ∞)`: a unique `h^* > 0` with
`Φ_ℓ(h^*) = Φ_r(h^*)` exists iff `v_r - 2 √(g h_r) < v_ℓ + 2 √(g h_ℓ)`. -/
theorem existsUnique_swRiemann_pos_iff {g hL hR : ℝ} (hg : 0 < g) (hhL : 0 < hL)
    (hhR : 0 < hR) (vL vR : ℝ) :
    (∃! h : ℝ, 0 < h ∧ swPhiL g hL vL h = swPhiR g hR vR h) ↔
      vR - 2 * Real.sqrt (g * hR) < vL + 2 * Real.sqrt (g * hL) := by
  rw [← swPhiL_zero_depth g hhL.le vL, ← swPhiR_zero_depth g hhR.le vR]
  exact existsUnique_inter_Ioi_zero_iff (continuousOn_swPhiL hg hhL vL)
    (continuousOn_swPhiR hg hhR vR) (strictAntiOn_swPhiL hg hhL vL)
    (strictMonoOn_swPhiR hg hhR vR) (tendsto_swPhiL_atTop_atBot hg hhL vL)
    (tendsto_swPhiR_atTop_atTop hg hhR vR)

/-- Rankine–Hugoniot jump satisfaction along the shallow water 1-shock branch (`h_ℓ < h`). -/
theorem swPhiL_shock_rankineHugoniot {g hL h : ℝ} (hg : 0 < g) (hhL : 0 < hL) (hh : hL < h)
    (vL : ℝ) :
    let P := fun r : ℝ ↦ (1 / 2 : ℝ) * g * r ^ 2
    let σ := backShockSpeed P hL vL h
    let v := swPhiL g hL vL h
    σ • (swState h v - swState hL vL) = swFlux g (swState h v) - swFlux g (swState hL vL) := by
  intro P σ v
  have hh_pos : 0 < h := hhL.trans hh
  have hv_eq : v = backShockVelocity P hL vL h := by
    dsimp only [v]; rw [swPhiL_eq_backWaveCurve hg hhL hh_pos vL, backWaveCurve_of_gt _ _ hh]
  obtain ⟨hRH0, _, hRH1⟩ := (isCargoLeRouxRH_iff P σ hL 0 vL h 0
    (backShockVelocity P hL vL h)).mp
    (isCargoLeRouxRH_backShock hhL hh (strictMonoOn_swP hg hhL hh_pos hh).le)
  rw [hv_eq, swFlux_swState g hh_pos.ne', swFlux_swState g hhL.ne']
  ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, swState_zero, Matrix.cons_val_zero]
    linarith
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, swState_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    dsimp only [P] at hRH1; linarith

/-- Rankine–Hugoniot jump satisfaction along the shallow water 2-shock branch (`h_r < h`). -/
theorem swPhiR_shock_rankineHugoniot {g hR h : ℝ} (hg : 0 < g) (hhR : 0 < hR) (hh : hR < h)
    (vR : ℝ) :
    let P := fun r : ℝ ↦ (1 / 2 : ℝ) * g * r ^ 2
    let σ := frontShockSpeed P hR vR h
    let v := swPhiR g hR vR h
    σ • (swState hR vR - swState h v) = swFlux g (swState hR vR) - swFlux g (swState h v) := by
  intro P σ v
  have hh_pos : 0 < h := hhR.trans hh
  have hv_eq : v = frontShockVelocity P hR vR h := by
    dsimp only [v]; rw [swPhiR_eq_frontWaveCurve hg hhR hh_pos vR, frontWaveCurve_of_gt _ _ hh]
  obtain ⟨hRH0, _, hRH1⟩ := (isCargoLeRouxRH_iff P σ h 0 (frontShockVelocity P hR vR h)
    hR 0 vR).mp (isCargoLeRouxRH_frontShock hhR hh (strictMonoOn_swP hg hhR hh_pos hh).le)
  rw [hv_eq, swFlux_swState g hh_pos.ne', swFlux_swState g hhR.ne']
  ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, swState_zero, Matrix.cons_val_zero]
    linarith
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, swState_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    dsimp only [P] at hRH1; linarith

/-- Upper critical shallow water regime transitional curve `𝒞⁺(h) = √(g h)`. -/
def swCritPlus (g h : ℝ) : ℝ := Real.sqrt (g * h)

/-- Lower critical shallow water regime transitional curve `𝒞⁻(h) = -√(g h)`. -/
def swCritMinus (g h : ℝ) : ℝ := -Real.sqrt (g * h)

theorem swCritPlus_def (g h : ℝ) : swCritPlus g h = Real.sqrt (g * h) := by rfl
theorem swCritMinus_def (g h : ℝ) : swCritMinus g h = -Real.sqrt (g * h) := by rfl

/-- Flow is critical (`IsCriticalSW g h v`) iff `v` lies on `swCritPlus` or `swCritMinus`. -/
theorem isCriticalSW_iff_critCurves (g h v : ℝ) :
    IsCriticalSW g h v ↔ v = swCritPlus g h ∨ v = swCritMinus g h := by
  rw [isCriticalSW_iff, swCritPlus_def, swCritMinus_def, abs_eq (Real.sqrt_nonneg (g * h))]

/-- For `0 ≤ g * h`, critical shallow water flow is equivalent to `v² = g h`. -/
theorem isCriticalSW_iff_sq {g h : ℝ} (hgh : 0 ≤ g * h) (v : ℝ) :
    IsCriticalSW g h v ↔ v ^ 2 = g * h := by
  rw [isCriticalSW_iff]
  exact ⟨fun hv ↦ by rw [← sq_abs, hv, Real.sq_sqrt hgh],
    fun hv ↦ by rw [← Real.sqrt_sq_eq_abs, hv]⟩

end ShallowWaterRiemann

/-! ### 2. Appendix A.0.2: Arterial Blood Flow Riemann Problem on a Flat Bottom -/

section BloodFlowRiemann

/-- Arterial blood flow left-going (1-family) Lax wave curve `Ψ_ℓ(a)` for `ν = 0, α = 1`,
using nested `Real.sqrt` for `(a / a₀)^{1/4}` and pressure jump `π(a) - π(a_ℓ)` for `a > a_ℓ`. -/
def bfPsiL (β ρ a₀ aL vL a : ℝ) : ℝ :=
  if a ≤ aL then
    vL - 4 * Real.sqrt (β / (2 * ρ)) *
      (Real.sqrt (Real.sqrt (a / a₀)) - Real.sqrt (Real.sqrt (aL / a₀)))
  else
    vL - Real.sqrt (((a - aL) / (a * aL)) *
      ((bfIntegratedPressure β a₀ a - bfIntegratedPressure β a₀ aL) / ρ))

/-- Arterial blood flow right-going (2-family) Lax wave curve `Ψ_r(a)` for `ν = 0, α = 1`. -/
def bfPsiR (β ρ a₀ aR vR a : ℝ) : ℝ :=
  if a ≤ aR then
    vR + 4 * Real.sqrt (β / (2 * ρ)) *
      (Real.sqrt (Real.sqrt (a / a₀)) - Real.sqrt (Real.sqrt (aR / a₀)))
  else
    vR + Real.sqrt (((a - aR) / (a * aR)) *
      ((bfIntegratedPressure β a₀ a - bfIntegratedPressure β a₀ aR) / ρ))

theorem bfPsiL_def (β ρ a₀ aL vL a : ℝ) :
    bfPsiL β ρ a₀ aL vL a =
      if a ≤ aL then
        vL - 4 * Real.sqrt (β / (2 * ρ)) *
          (Real.sqrt (Real.sqrt (a / a₀)) - Real.sqrt (Real.sqrt (aL / a₀)))
      else
        vL - Real.sqrt (((a - aL) / (a * aL)) *
          ((bfIntegratedPressure β a₀ a - bfIntegratedPressure β a₀ aL) / ρ)) := by rfl

theorem bfPsiR_def (β ρ a₀ aR vR a : ℝ) :
    bfPsiR β ρ a₀ aR vR a =
      if a ≤ aR then
        vR + 4 * Real.sqrt (β / (2 * ρ)) *
          (Real.sqrt (Real.sqrt (a / a₀)) - Real.sqrt (Real.sqrt (aR / a₀)))
      else
        vR + Real.sqrt (((a - aR) / (a * aR)) *
          ((bfIntegratedPressure β a₀ a - bfIntegratedPressure β a₀ aR) / ρ)) := by rfl

@[simp, grind =]
theorem bfPsiL_self (β ρ a₀ aL vL : ℝ) : bfPsiL β ρ a₀ aL vL aL = vL := by simp [bfPsiL_def]

@[simp, grind =]
theorem bfPsiR_self (β ρ a₀ aR vR : ℝ) : bfPsiR β ρ a₀ aR vR aR = vR := by simp [bfPsiR_def]

/-- Collapsed-vessel evaluation `Ψ_ℓ(0) = v_ℓ + 4 √(β / (2 ρ)) (a_ℓ / a₀)^{1/4}` for `0 ≤ a_ℓ`. -/
theorem bfPsiL_zero_area (β ρ a₀ : ℝ) {aL : ℝ} (haL : 0 ≤ aL) (vL : ℝ) :
    bfPsiL β ρ a₀ aL vL 0 =
      vL + 4 * Real.sqrt (β / (2 * ρ)) * Real.sqrt (Real.sqrt (aL / a₀)) := by
  simp only [bfPsiL_def, haL, ↓reduceIte, zero_div, Real.sqrt_zero]; ring

/-- Collapsed-vessel evaluation `Ψ_r(0) = v_r - 4 √(β / (2 ρ)) (a_r / a₀)^{1/4}` for `0 ≤ a_r`. -/
theorem bfPsiR_zero_area (β ρ a₀ : ℝ) {aR : ℝ} (haR : 0 ≤ aR) (vR : ℝ) :
    bfPsiR β ρ a₀ aR vR 0 =
      vR - 4 * Real.sqrt (β / (2 * ρ)) * Real.sqrt (Real.sqrt (aR / a₀)) := by
  simp only [bfPsiR_def, haR, ↓reduceIte, zero_div, Real.sqrt_zero]; ring

private lemma bf_rarefactionIntegral_eq {β ρ a₀ a₁ a₂ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    rarefactionIntegral (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) a₁ a₂ =
      4 * Real.sqrt (β / (2 * ρ)) *
        (Real.sqrt (Real.sqrt (a₂ / a₀)) - Real.sqrt (Real.sqrt (a₁ / a₀))) := by
  rw [rarefactionIntegral_def]
  have hmin : 0 < min a₁ a₂ := lt_min ha₁ ha₂
  have hderiv : ∀ s ∈ uIcc a₁ a₂,
      HasDerivAt (fun x ↦ 4 * Real.sqrt (β / (2 * ρ)) * Real.sqrt (Real.sqrt (x / a₀)))
        (Real.sqrt ((1 / ρ) * bfIntegratedPressureDeriv β a₀ s) / s) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hmin (mem_uIcc.mp hs |>.elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))
    have hdiv_pos : 0 < s / a₀ := div_pos hs_pos ha₀
    have hs1_pos : 0 < Real.sqrt (s / a₀) := Real.sqrt_pos.mpr hdiv_pos
    set q := Real.sqrt (Real.sqrt (s / a₀))
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hs1_pos
    have hq2 : q ^ 2 = Real.sqrt (s / a₀) := Real.sq_sqrt hs1_pos.le
    have hs_eq : s = a₀ * q ^ 4 := by
      have h4 : (q ^ 2) ^ 2 = s / a₀ := by rw [hq2, Real.sq_sqrt hdiv_pos.le]
      rw [eq_div_iff ha₀.ne'] at h4
      linarith [show (q ^ 2) ^ 2 = q ^ 4 by ring]
    have hd1 := ((hasDerivAt_id' s).div_const a₀).sqrt hdiv_pos.ne'
    refine ((hd1.sqrt hs1_pos.ne').const_mul (4 * Real.sqrt (β / (2 * ρ)))).congr_deriv ?_
    have hP' : (1 / ρ) * bfIntegratedPressureDeriv β a₀ s = (β / (2 * ρ)) * q ^ 2 := by
      rw [bfIntegratedPressureDeriv_def, show β * Real.sqrt s / (2 * Real.sqrt a₀) =
        (β / 2) * (Real.sqrt s / Real.sqrt a₀) by ring, ← Real.sqrt_div hs_pos.le a₀, ← hq2]
      ring
    rw [hP', Real.sqrt_mul (by positivity), Real.sqrt_sq hq_pos.le]
    change 4 * Real.sqrt (β / (2 * ρ)) * ((1 / a₀ / (2 * Real.sqrt (s / a₀))) / (2 * q)) =
      (Real.sqrt (β / (2 * ρ)) * q) / s
    rw [← hq2, hs_eq]
    field_simp [ha₀.ne', hq_pos.ne']; ring
  have hcont : ContinuousOn
      (fun s ↦ Real.sqrt ((1 / ρ) * bfIntegratedPressureDeriv β a₀ s) / s) (uIcc a₁ a₂) := by
    have hc : Continuous (fun s ↦ Real.sqrt ((1 / ρ) * bfIntegratedPressureDeriv β a₀ s)) := by
      simp only [bfIntegratedPressureDeriv_def]; fun_prop
    exact hc.continuousOn.div continuousOn_id fun s hs ↦
      (lt_of_lt_of_le hmin (mem_uIcc.mp hs |>.elim
        (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring

private lemma bf_shockJumpFactor_eq (β ρ a₀ : ℝ) {a₁ a₂ : ℝ} (hρ : ρ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    shockJumpFactor (fun s ↦ (1 / ρ) * bfIntegratedPressure β a₀ s) a₁ a₂ =
      ((a₂ - a₁) / (a₂ * a₁)) *
        ((bfIntegratedPressure β a₀ a₂ - bfIntegratedPressure β a₀ a₁) / ρ) := by
  rw [shockJumpFactor_def]; field_simp [hρ, ha₁, ha₂]

/-- Exact bridge: `bfPsiL` coincides on `(0, ∞)` with `ConservationLaw.backWaveCurve` for
barotropic arterial pressure `P(s) = (1 / ρ) π(s)`. -/
theorem bfPsiL_eq_backWaveCurve {β ρ a₀ aL a : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (haL : 0 < aL) (ha : 0 < a) (vL : ℝ) :
    bfPsiL β ρ a₀ aL vL a =
      backWaveCurve (fun s ↦ (1 / ρ) * bfIntegratedPressure β a₀ s)
        (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) aL vL a := by
  rw [bfPsiL_def, backWaveCurve_def]
  split_ifs with hle
  · rw [bf_rarefactionIntegral_eq hβ hρ ha₀ haL ha]
  · rw [backShockVelocity_def, bf_shockJumpFactor_eq β ρ a₀ hρ.ne' haL.ne' ha.ne']

/-- Exact bridge: `bfPsiR` coincides on `(0, ∞)` with `ConservationLaw.frontWaveCurve` for
barotropic arterial pressure `P(s) = (1 / ρ) π(s)`. -/
theorem bfPsiR_eq_frontWaveCurve {β ρ a₀ aR a : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (haR : 0 < aR) (ha : 0 < a) (vR : ℝ) :
    bfPsiR β ρ a₀ aR vR a =
      frontWaveCurve (fun s ↦ (1 / ρ) * bfIntegratedPressure β a₀ s)
        (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) aR vR a := by
  rw [bfPsiR_def, frontWaveCurve_def]
  split_ifs with hle
  · rw [bf_rarefactionIntegral_eq hβ hρ ha₀ ha haR]; ring
  · rw [frontShockVelocity_def, shockJumpFactor_symm,
      bf_shockJumpFactor_eq β ρ a₀ hρ.ne' haR.ne' ha.ne']

private lemma strictMonoOn_bfP {β ρ a₀ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀) :
    StrictMonoOn (fun s : ℝ ↦ (1 / ρ) * bfIntegratedPressure β a₀ s) (Ioi 0) := by
  intro x hx y _ hxy
  simp only [bfIntegratedPressure_def]
  have hsq : Real.sqrt (x ^ 3 / a₀) < Real.sqrt (y ^ 3 / a₀) :=
    Real.sqrt_lt_sqrt (div_nonneg (pow_nonneg (mem_Ioi.mp hx).le 3) ha₀.le)
      (div_lt_div_of_pos_right (pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by decide)) ha₀)
  have hpos : 0 < (1 / ρ) * ((1 / 3 : ℝ) * β) := by positivity
  nlinarith

private lemma tendsto_bfP_atTop {β ρ a₀ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀) :
    Tendsto (fun s : ℝ ↦ (1 / ρ) * bfIntegratedPressure β a₀ s) atTop atTop := by
  have hc : 0 < β / (3 * ρ) := by positivity
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-(β / (3 * ρ) * a₀)) (tendsto_id.const_mul_atTop hc))
  filter_upwards [eventually_ge_atTop a₀] with s hs
  dsimp only [id]
  have hs_nn : 0 ≤ s := ha₀.le.trans hs
  have hcube : s ^ 2 ≤ s ^ 3 / a₀ := by rw [le_div_iff₀ ha₀]; nlinarith [sq_nonneg s]
  have hsq : s ≤ Real.sqrt (s ^ 3 / a₀) :=
    (Real.sqrt_sq hs_nn).symm.trans_le (Real.sqrt_le_sqrt hcube)
  simp only [bfIntegratedPressure_def]
  have heq : (1 / ρ) * (1 / 3 * β * (Real.sqrt (s ^ 3 / a₀) - a₀)) =
      (β / (3 * ρ)) * (Real.sqrt (s ^ 3 / a₀) - a₀) := by ring
  rw [heq]; nlinarith

/-- `bfPsiL β ρ a₀ aL vL` is strictly decreasing on `[0, ∞)` for `0 < β, 0 < ρ, 0 < a₀, 0 < aL`. -/
theorem strictAntiOn_bfPsiL {β ρ a₀ aL : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (haL : 0 < aL) (vL : ℝ) :
    StrictAntiOn (bfPsiL β ρ a₀ aL vL) (Ici 0) := by
  have hcP' : ContinuousOn (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) (Ioi 0) := by
    simp only [bfIntegratedPressureDeriv_def]; fun_prop
  have hpP' : ∀ s > 0, 0 < (1 / ρ) * bfIntegratedPressureDeriv β a₀ s := fun s hs ↦ by
    rw [bfIntegratedPressureDeriv_def]; positivity
  refine strictAntiOn_Ici_zero_of_Ioi ((strictAntiOn_backWaveCurve (strictMonoOn_bfP hβ hρ ha₀)
    hcP' hpP' haL).congr (fun s hs ↦ (bfPsiL_eq_backWaveCurve hβ hρ ha₀ haL hs vL).symm))
    haL fun s hs hsaL ↦ ?_
  rw [bfPsiL_zero_area β ρ a₀ haL.le vL]
  simp only [bfPsiL_def, hsaL, ↓reduceIte]
  have h1 : 0 < Real.sqrt (Real.sqrt (s / a₀)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hs ha₀))
  have h2 : 0 < Real.sqrt (β / (2 * ρ)) := Real.sqrt_pos.mpr (by positivity)
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) h2) h1]

/-- `bfPsiR β ρ a₀ aR vR` is strictly increasing on `[0, ∞)` for `0 < β, 0 < ρ, 0 < a₀, 0 < aR`. -/
theorem strictMonoOn_bfPsiR {β ρ a₀ aR : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (haR : 0 < aR) (vR : ℝ) :
    StrictMonoOn (bfPsiR β ρ a₀ aR vR) (Ici 0) := by
  have hcP' : ContinuousOn (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) (Ioi 0) := by
    simp only [bfIntegratedPressureDeriv_def]; fun_prop
  have hpP' : ∀ s > 0, 0 < (1 / ρ) * bfIntegratedPressureDeriv β a₀ s := fun s hs ↦ by
    rw [bfIntegratedPressureDeriv_def]; positivity
  refine strictMonoOn_Ici_zero_of_Ioi ((strictMonoOn_frontWaveCurve (strictMonoOn_bfP hβ hρ ha₀)
    hcP' hpP' haR).congr (fun s hs ↦ (bfPsiR_eq_frontWaveCurve hβ hρ ha₀ haR hs vR).symm))
    haR fun s hs hsaR ↦ ?_
  rw [bfPsiR_zero_area β ρ a₀ haR.le vR]
  simp only [bfPsiR_def, hsaR, ↓reduceIte]
  have h1 : 0 < Real.sqrt (Real.sqrt (s / a₀)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hs ha₀))
  have h2 : 0 < Real.sqrt (β / (2 * ρ)) := Real.sqrt_pos.mpr (by positivity)
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) h2) h1]

/-- `bfPsiL β ρ a₀ aL vL` is continuous on `[0, ∞)` for `0 < β, 0 < ρ, 0 < a₀, 0 < aL`. -/
theorem continuousOn_bfPsiL {β ρ a₀ aL : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (haL : 0 < aL) (vL : ℝ) :
    ContinuousOn (bfPsiL β ρ a₀ aL vL) (Ici 0) := by
  have hcP : ContinuousOn (fun s ↦ (1 / ρ) * bfIntegratedPressure β a₀ s) (Ioi 0) := by
    simp only [bfIntegratedPressure_def]; fun_prop
  have hcP' : ContinuousOn (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) (Ioi 0) := by
    simp only [bfIntegratedPressureDeriv_def]; fun_prop
  exact continuousOn_Ici_zero_of_Ioi_of_le
    ((continuousOn_backWaveCurve hcP hcP' haL).congr
      (fun s hs ↦ bfPsiL_eq_backWaveCurve hβ hρ ha₀ haL hs vL))
    (g := fun s ↦ vL - 4 * Real.sqrt (β / (2 * ρ)) *
      (Real.sqrt (Real.sqrt (s / a₀)) - Real.sqrt (Real.sqrt (aL / a₀))))
    (by fun_prop) haL (fun s hs ↦ by simp only [bfPsiL_def, hs, ↓reduceIte])

/-- `bfPsiR β ρ a₀ aR vR` is continuous on `[0, ∞)` for `0 < β, 0 < ρ, 0 < a₀, 0 < aR`. -/
theorem continuousOn_bfPsiR {β ρ a₀ aR : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (haR : 0 < aR) (vR : ℝ) :
    ContinuousOn (bfPsiR β ρ a₀ aR vR) (Ici 0) := by
  have hcP : ContinuousOn (fun s ↦ (1 / ρ) * bfIntegratedPressure β a₀ s) (Ioi 0) := by
    simp only [bfIntegratedPressure_def]; fun_prop
  have hcP' : ContinuousOn (fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s) (Ioi 0) := by
    simp only [bfIntegratedPressureDeriv_def]; fun_prop
  exact continuousOn_Ici_zero_of_Ioi_of_le
    ((continuousOn_frontWaveCurve hcP hcP' haR).congr
      (fun s hs ↦ bfPsiR_eq_frontWaveCurve hβ hρ ha₀ haR hs vR))
    (g := fun s ↦ vR + 4 * Real.sqrt (β / (2 * ρ)) *
      (Real.sqrt (Real.sqrt (s / a₀)) - Real.sqrt (Real.sqrt (aR / a₀))))
    (by fun_prop) haR (fun s hs ↦ by simp only [bfPsiR_def, hs, ↓reduceIte])

/-- High-area limit `lim_{a → +∞} Ψ_ℓ(a) = -∞`. -/
theorem tendsto_bfPsiL_atTop_atBot {β ρ a₀ aL : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (haL : 0 < aL) (vL : ℝ) :
    Tendsto (bfPsiL β ρ a₀ aL vL) atTop atBot := by
  refine (tendsto_backWaveCurve_atTop_atBot
    (P' := fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s)
    (tendsto_bfP_atTop hβ hρ ha₀) haL (uₗ := vL)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (bfPsiL_eq_backWaveCurve hβ hρ ha₀ haL ha vL).symm

/-- High-area limit `lim_{a → +∞} Ψ_r(a) = +∞`. -/
theorem tendsto_bfPsiR_atTop_atTop {β ρ a₀ aR : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (haR : 0 < aR) (vR : ℝ) :
    Tendsto (bfPsiR β ρ a₀ aR vR) atTop atTop := by
  refine (tendsto_frontWaveCurve_atTop_atTop
    (P' := fun s ↦ (1 / ρ) * bfIntegratedPressureDeriv β a₀ s)
    (tendsto_bfP_atTop hβ hρ ha₀) haR (uᵣ := vR)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (bfPsiR_eq_frontWaveCurve hβ hρ ha₀ haR ha vR).symm

/-- Sharp arterial Riemann solvability on `[0, ∞)`: a unique `a^* ≥ 0` with `Ψ_ℓ(a^*) = Ψ_r(a^*)`
exists iff `Ψ_r(0) ≤ Ψ_ℓ(0)`. -/
theorem existsUnique_bfRiemann_nonneg_iff {β ρ a₀ aL aR : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (haL : 0 < aL) (haR : 0 < aR) (vL vR : ℝ) :
    (∃! a : ℝ, 0 ≤ a ∧ bfPsiL β ρ a₀ aL vL a = bfPsiR β ρ a₀ aR vR a) ↔
      bfPsiR β ρ a₀ aR vR 0 ≤ bfPsiL β ρ a₀ aL vL 0 :=
  existsUnique_inter_Ici_zero_iff (continuousOn_bfPsiL hβ hρ ha₀ haL vL)
    (continuousOn_bfPsiR hβ hρ ha₀ haR vR) (strictAntiOn_bfPsiL hβ hρ ha₀ haL vL)
    (strictMonoOn_bfPsiR hβ hρ ha₀ haR vR) (tendsto_bfPsiL_atTop_atBot hβ hρ ha₀ haL vL)
    (tendsto_bfPsiR_atTop_atTop hβ hρ ha₀ haR vR)

/-- Sharp non-collapsed arterial Riemann solvability on `(0, ∞)`: a unique `a^* > 0` with
`Ψ_ℓ(a^*) = Ψ_r(a^*)` exists iff `Ψ_r(0) < Ψ_ℓ(0)`. -/
theorem existsUnique_bfRiemann_pos_iff {β ρ a₀ aL aR : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (haL : 0 < aL) (haR : 0 < aR) (vL vR : ℝ) :
    (∃! a : ℝ, 0 < a ∧ bfPsiL β ρ a₀ aL vL a = bfPsiR β ρ a₀ aR vR a) ↔
      bfPsiR β ρ a₀ aR vR 0 < bfPsiL β ρ a₀ aL vL 0 :=
  existsUnique_inter_Ioi_zero_iff (continuousOn_bfPsiL hβ hρ ha₀ haL vL)
    (continuousOn_bfPsiR hβ hρ ha₀ haR vR) (strictAntiOn_bfPsiL hβ hρ ha₀ haL vL)
    (strictMonoOn_bfPsiR hβ hρ ha₀ haR vR) (tendsto_bfPsiL_atTop_atBot hβ hρ ha₀ haL vL)
    (tendsto_bfPsiR_atTop_atTop hβ hρ ha₀ haR vR)

/-- Rankine–Hugoniot jump satisfaction along the arterial 1-shock branch (`a_ℓ < a`). -/
theorem bfPsiL_shock_rankineHugoniot {β ρ a₀ aL a : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (haL : 0 < aL) (ha : aL < a) (vL : ℝ) :
    let P := fun s : ℝ ↦ (1 / ρ) * bfIntegratedPressure β a₀ s
    let σ := backShockSpeed P aL vL a
    let v := bfPsiL β ρ a₀ aL vL a
    σ • (![a, a * v] - ![aL, aL * vL]) =
      bfFlux 1 β ρ a₀ ![a, a * v] - bfFlux 1 β ρ a₀ ![aL, aL * vL] := by
  intro P σ v
  have ha_pos : 0 < a := haL.trans ha
  have hv_eq : v = backShockVelocity P aL vL a := by
    dsimp only [v]; rw [bfPsiL_eq_backWaveCurve hβ hρ ha₀ haL ha_pos vL, backWaveCurve_of_gt _ _ ha]
  obtain ⟨hRH0, _, hRH1⟩ := (isCargoLeRouxRH_iff P σ aL 0 vL a 0
    (backShockVelocity P aL vL a)).mp
    (isCargoLeRouxRH_backShock haL ha (strictMonoOn_bfP hβ hρ ha₀ haL ha_pos ha).le)
  rw [hv_eq]
  ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bfFlux_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bfFlux_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    have h1 : (a * backShockVelocity P aL vL a) ^ 2 / a = a * backShockVelocity P aL vL a ^ 2 := by
      field_simp [ha_pos.ne']
    have h2 : (aL * vL) ^ 2 / aL = aL * vL ^ 2 := by field_simp [haL.ne']
    rw [h1, h2]; dsimp only [P] at hRH1; linarith

/-- Rankine–Hugoniot jump satisfaction along the arterial 2-shock branch (`a_r < a`). -/
theorem bfPsiR_shock_rankineHugoniot {β ρ a₀ aR a : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (haR : 0 < aR) (ha : aR < a) (vR : ℝ) :
    let P := fun s : ℝ ↦ (1 / ρ) * bfIntegratedPressure β a₀ s
    let σ := frontShockSpeed P aR vR a
    let v := bfPsiR β ρ a₀ aR vR a
    σ • (![aR, aR * vR] - ![a, a * v]) =
      bfFlux 1 β ρ a₀ ![aR, aR * vR] - bfFlux 1 β ρ a₀ ![a, a * v] := by
  intro P σ v
  have ha_pos : 0 < a := haR.trans ha
  have hv_eq : v = frontShockVelocity P aR vR a := by
    dsimp only [v]
    rw [bfPsiR_eq_frontWaveCurve hβ hρ ha₀ haR ha_pos vR, frontWaveCurve_of_gt _ _ ha]
  obtain ⟨hRH0, _, hRH1⟩ := (isCargoLeRouxRH_iff P σ a 0 (frontShockVelocity P aR vR a)
    aR 0 vR).mp (isCargoLeRouxRH_frontShock haR ha (strictMonoOn_bfP hβ hρ ha₀ haR ha_pos ha).le)
  rw [hv_eq]
  ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bfFlux_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bfFlux_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    have h1 : (aR * vR) ^ 2 / aR = aR * vR ^ 2 := by field_simp [haR.ne']
    have h2 : (a * frontShockVelocity P aR vR a) ^ 2 / a =
        a * frontShockVelocity P aR vR a ^ 2 := by field_simp [ha_pos.ne']
    rw [h1, h2]; dsimp only [P] at hRH1; linarith

/-- Counterexample showing that writing `π(a) + π(a_ℓ)` instead of `π(a) - π(a_ℓ)` in the
arterial shock radicand yields a strictly negative radicand for `0 < a_ℓ < a < a₀`. -/
theorem counterexample_bfPsiL_plus_neg_radicand :
    let β : ℝ := 3
    let ρ : ℝ := 1
    let a₀ : ℝ := 4
    let aL : ℝ := 1
    let a : ℝ := 2
    0 < β ∧ 0 < ρ ∧ 0 < a₀ ∧ 0 < aL ∧ aL < a ∧
      ((a - aL) / (a * aL)) * ((bfIntegratedPressure β a₀ a + bfIntegratedPressure β a₀ aL) / ρ)
        < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [bfIntegratedPressure_def]
  have hsq1 : Real.sqrt ((1 : ℝ) ^ 3 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) ^ 3 / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt ((2 : ℝ) ^ 3 / 4) < 2 := by
    rw [show (2 : ℝ) ^ 3 / 4 = 2 by norm_num, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hsq1]; linarith

/-- Counterexample showing that even when `π(a_ℓ) > 0` and `π(a) > 0` (`β = 3, ρ = 1, a₀ = 1,
a_ℓ = 4 < a = 9`), the `+` formula `π(a) + π(a_ℓ)` violates the Rankine–Hugoniot jump relation
for every candidate shock speed `s ∈ ℝ`. -/
theorem counterexample_bfPsiL_plus_not_rankineHugoniot :
    let β : ℝ := 3
    let ρ : ℝ := 1
    let a₀ : ℝ := 1
    let aL : ℝ := 4
    let a : ℝ := 9
    let vPaper : ℝ :=
      -Real.sqrt (((a - aL) / (a * aL)) *
        ((bfIntegratedPressure β a₀ a + bfIntegratedPressure β a₀ aL) / ρ))
    0 < β ∧ 0 < ρ ∧ 0 < a₀ ∧ 0 < aL ∧ aL < a ∧
      0 < bfIntegratedPressure β a₀ aL ∧ 0 < bfIntegratedPressure β a₀ a ∧
      ¬ ∃ s : ℝ, s • (![a, a * vPaper] - ![aL, 0]) =
        bfFlux 1 β ρ a₀ ![a, a * vPaper] - bfFlux 1 β ρ a₀ ![aL, 0] := by
  have hpi4 : bfIntegratedPressure 3 1 4 = 7 := by
    rw [bfIntegratedPressure_def, show (4 : ℝ) ^ 3 / 1 = (8 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hpi9 : bfIntegratedPressure 3 1 9 = 26 := by
    rw [bfIntegratedPressure_def, show (9 : ℝ) ^ 3 / 1 = (27 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, ?_⟩
  rintro ⟨s, hs⟩
  set vPaper : ℝ :=
    -Real.sqrt (((9 - 4 : ℝ) / (9 * 4)) *
      ((bfIntegratedPressure 3 1 9 + bfIntegratedPressure 3 1 4) / 1))
  have hv_sq : vPaper ^ 2 = 55 / 12 := by
    dsimp only [vPaper]
    rw [neg_sq, hpi9, hpi4, show ((9 - 4 : ℝ) / (9 * 4)) * ((26 + 7) / 1) = 55 / 12 by norm_num,
      Real.sq_sqrt (by norm_num)]
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bfFlux_zero, bfFlux_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hpi4, hpi9] at h0 h1
  have hs_eq : s = (9 / 5 : ℝ) * vPaper := by linarith
  rw [hs_eq] at h1
  nlinarith [hv_sq]

end BloodFlowRiemann

end Papers.arxiv_2512_02989
