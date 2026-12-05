module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_07656.AbsorptionData

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Richards Imbibition Model, Classical Solutions, and Ambient Moisture

Formalization under standard Lean axioms of the regularity of the cubic Hermite absorption
potential, the one-dimensional Richards equation, initial/boundary conditions, classical solution
families, and ambient moisture evaluation from Section 3 of
Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario Pezzella,
*Data-Informed Mathematical Characterization of Absorption Properties in Artificial and Natural
Porous Materials* (`arXiv:2506.07656v1`).

## Main declarations

- **Calculus and regularity of the cubic Hermite absorption function**:
  `Papers.arxiv_2506_07656.hasDerivAt_cubicAbsorption`,
  `Papers.arxiv_2506_07656.deriv_cubicAbsorption`,
  `Papers.arxiv_2506_07656.contDiff_cubicAbsorption`,
  `Papers.arxiv_2506_07656.monotone_cubicAbsorption`,
  `Papers.arxiv_2506_07656.strictMonoOn_cubicAbsorption`,
  `Papers.arxiv_2506_07656.abs_cubicAbsorption_sub_le`,
  `Papers.arxiv_2506_07656.continuous_cubicAbsorption_uncurry`.
- **Richards PDE, observable fluid mass, boundary conditions, and classical solutions**:
  `Papers.arxiv_2506_07656.totalAbsorbedFluid`,
  `Papers.arxiv_2506_07656.totalAbsorbedFluid_nonneg`,
  `Papers.arxiv_2506_07656.totalAbsorbedFluid_le_capacity`,
  `Papers.arxiv_2506_07656.hasDerivAt_cubicAbsorption_comp_fluidSaturation`,
  `Papers.arxiv_2506_07656.richards_secondDeriv_eq_divForm`,
  `Papers.arxiv_2506_07656.IsRichardsSolution`,
  `Papers.arxiv_2506_07656.imbibitionInitialProfile`,
  `Papers.arxiv_2506_07656.imbibitionInitialProfile_eq_indicator_sum`,
  `Papers.arxiv_2506_07656.IsDirichletBoundary`,
  `Papers.arxiv_2506_07656.IsRobinBoundary`,
  `Papers.arxiv_2506_07656.integral_timeDeriv_eq_boundary_flux`,
  `Papers.arxiv_2506_07656.robin_top_capillary_flux`,
  `Papers.arxiv_2506_07656.isRichardsSolution_const`,
  `Papers.arxiv_2506_07656.isRichardsSolution_subresidual`,
  `Papers.arxiv_2506_07656.steadyMobileProfile`,
  `Papers.arxiv_2506_07656.isRichardsSolution_steadyMobileProfile`.
- **Ambient moisture content and saturated vapor density polynomial**:
  `Papers.arxiv_2506_07656.ambientMoistureBar`,
  `Papers.arxiv_2506_07656.printedSvdMoisturePoly`,
  `Papers.arxiv_2506_07656.rescaledSvdMoisturePoly`,
  `Papers.arxiv_2506_07656.printedSvdMoisturePoly_eq`,
  `Papers.arxiv_2506_07656.printedSvdMoisturePoly_ne_ambientMoistureBar`,
  `Papers.arxiv_2506_07656.printedSvdMoisturePoly_gt_porosity_upper`,
  `Papers.arxiv_2506_07656.ambientMoistureBar_mem_Ioo`,
  `Papers.arxiv_2506_07656.rescaledSvdMoisturePoly_mem_Ioo`.

## Source correspondence

- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 3
  (`\label{sec: Mathematical_Model}`, lines 219--269): differentiability and regularity of
  `cubicAbsorption`, total absorbed fluid, Richards'
  equation, initial profile, ambient
  moisture content, Dirichlet boundary condition, and Robin
  boundary condition.

## Formalization Notes

- In `arXiv:2506.07656v1`, Section 3, the text writes
  `\bar\theta = \alpha_T (\alpha_0 + \alpha_1 T + \alpha_2 T^2 + \alpha_3 T^3) \cdot \mathrm{UR}`
  `= 2.33 \cdot 10^{-5}` at `T = 27` and `\mathrm{UR} = 80/100` while listing the cubic
  coefficients without their decade scaling factors as `\alpha_2 = 8.18` and `\alpha_3 = 3.12`.
  Evaluating that literal polynomial (`Papers.arxiv_2506_07656.printedSvdMoisturePoly`) gives
  `53910272 / 1000000000 = 0.053910272`, differing from `2.33 \cdot 10^{-5}`
  (`Papers.arxiv_2506_07656.ambientMoistureBar`) by three orders of magnitude and exceeding the
  upper porosity bounds of wackestone (`0.25%`) and Carrara marble (`4.00%`); restoring the
  standard saturated-vapor-density scaling `8.18 \cdot 10^{-3}` and `3.12 \cdot 10^{-4}`
  (`Papers.arxiv_2506_07656.rescaledSvdMoisturePoly`) recovers the `2 \cdot 10^{-5}` regime, and
  boundary/initial data use the stated constant `ambientMoistureBar = 2.33 \cdot 10^{-5}`.
-/

public section

namespace Papers.arxiv_2506_07656

/-! ### 1. Calculus and Regularity of the Cubic Hermite Absorption Potential -/

private lemma hasDerivAt_cubicAbsorption_poly (sR sS diffRate s : ℝ) :
    HasDerivAt
      (fun x ↦ (2 * diffRate / 3) * ((sR - x) ^ 2 * (-sR + 3 * sS - 2 * x) / (sR - sS) ^ 2))
      (-(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2) s := by
  have h1 : HasDerivAt (fun x ↦ sR - x) (-1) s := (hasDerivAt_id' s).const_sub sR
  have h3 : HasDerivAt (fun x ↦ -sR + 3 * sS - 2 * x) (-(2 * 1)) s :=
    ((hasDerivAt_id' s).const_mul 2).const_sub (-sR + 3 * sS)
  have h4 := (((h1.fun_pow 2).fun_mul h3).div_const ((sR - sS) ^ 2)).const_mul (2 * diffRate / 3)
  have hd : -(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2 =
      2 * diffRate / 3 *
        ((↑2 * (sR - s) ^ (2 - 1) * -1 * (-sR + 3 * sS - 2 * s) + (sR - s) ^ 2 * -(2 * 1)) /
          (sR - sS) ^ 2) := by norm_num; ring
  rw [hd]; exact h4

/-- For `sR < sS` and `0 ≤ diffRate`, `cubicAbsorption sR sS diffRate` has derivative
`absorptionDeriv sR sS diffRate s` at every `s : ℝ`. -/
theorem hasDerivAt_cubicAbsorption {sR sS diffRate : ℝ}
    (hlt : sR < sS) (hD : 0 ≤ diffRate) (s : ℝ) :
    HasDerivAt (cubicAbsorption sR sS diffRate) (absorptionDeriv sR sS diffRate s) s := by
  rcases lt_trichotomy s sR with hltR | rfl | hgtR
  · rw [absorptionDeriv_of_le_left hltR.le hD]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hltR] with x hx using cubicAbsorption_of_le_left hx.le
  · rw [absorptionDeriv_of_le_left le_rfl hD, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := s)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const s (Set.Iic s) (0 : ℝ)).congr
        (fun x hx ↦ cubicAbsorption_of_le_left hx) (cubicAbsorption_of_le_left le_rfl)
    · have hp : HasDerivWithinAt
          (fun x ↦ (2 * diffRate / 3) * ((s - x) ^ 2 * (-s + 3 * sS - 2 * x) / (s - sS) ^ 2))
          0 (Set.Ici s) s := by
        simpa using (hasDerivAt_cubicAbsorption_poly s sS diffRate s).hasDerivWithinAt
      refine hp.congr_of_eventuallyEq ?_ (by simp [cubicAbsorption_of_le_left le_rfl])
      filter_upwards [Icc_mem_nhdsGE hlt] with x hx using cubicAbsorption_of_mem_Icc hlt hx
  · rcases lt_trichotomy s sS with hltS | rfl | hgtS
    · rw [absorptionDeriv_of_mem_Icc ⟨hgtR.le, hltS.le⟩ hlt hD]
      refine (hasDerivAt_cubicAbsorption_poly sR sS diffRate s).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hgtR hltS] with x hx using cubicAbsorption_of_mem_Icc hlt hx
    · rw [absorptionDeriv_of_le_right le_rfl hD, ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := s)]
      refine HasDerivWithinAt.union ?_ ?_
      · have hp : HasDerivWithinAt
            (fun x ↦ (2 * diffRate / 3) * ((sR - x) ^ 2 * (-sR + 3 * s - 2 * x) / (sR - s) ^ 2))
            0 (Set.Iic s) s := by
          simpa using (hasDerivAt_cubicAbsorption_poly sR s diffRate s).hasDerivWithinAt
        refine hp.congr_of_eventuallyEq ?_ (cubicAbsorption_of_mem_Icc hlt ⟨hlt.le, le_rfl⟩)
        filter_upwards [Icc_mem_nhdsLE hlt] with x hx using cubicAbsorption_of_mem_Icc hlt hx
      · exact (hasDerivWithinAt_const s (Set.Ici s) ((2 * diffRate / 3) * (s - sR))).congr
          (fun x hx ↦ cubicAbsorption_of_le_right hlt hx) (cubicAbsorption_of_le_right hlt le_rfl)
    · rw [absorptionDeriv_of_le_right hgtS.le hD]
      refine (hasDerivAt_const s ((2 * diffRate / 3) * (sS - sR))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgtS] with x hx using cubicAbsorption_of_le_right hlt hx.le

/-- For `sR < sS` and `0 ≤ diffRate`, `deriv (cubicAbsorption sR sS diffRate)` equals
`absorptionDeriv sR sS diffRate`. -/
theorem deriv_cubicAbsorption {sR sS diffRate : ℝ} (hlt : sR < sS) (hD : 0 ≤ diffRate) :
    deriv (cubicAbsorption sR sS diffRate) = absorptionDeriv sR sS diffRate :=
  funext fun s ↦ (hasDerivAt_cubicAbsorption hlt hD s).deriv

/-- For `sR < sS` and `0 ≤ diffRate`, `cubicAbsorption sR sS diffRate` is `C¹` on `ℝ`. -/
theorem contDiff_cubicAbsorption {sR sS diffRate : ℝ} (hlt : sR < sS) (hD : 0 ≤ diffRate) :
    ContDiff ℝ 1 (cubicAbsorption sR sS diffRate) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_cubicAbsorption hlt hD s).differentiableAt,
    ?_⟩
  rw [deriv_cubicAbsorption hlt hD]; exact continuous_absorptionDeriv sR sS diffRate

/-- For `0 ≤ diffRate` and arbitrary `sR, sS : ℝ`, `cubicAbsorption sR sS diffRate` is monotone. -/
theorem monotone_cubicAbsorption {sR sS diffRate : ℝ} (hD : 0 ≤ diffRate) :
    Monotone (cubicAbsorption sR sS diffRate) := by
  rcases le_or_gt sS sR with hle | hlt
  · intro _ _ _; rw [cubicAbsorption_def, cubicAbsorption_def]; simp [hle]
  · refine monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_cubicAbsorption hlt hD s).differentiableAt)
      (fun s ↦ ?_)
    rw [deriv_cubicAbsorption hlt hD]; exact absorptionDeriv_nonneg sR sS diffRate s

/-- For `sR < sS` and `0 < diffRate`, `cubicAbsorption sR sS diffRate` is strictly increasing on
`[sR, sS]`. -/
theorem strictMonoOn_cubicAbsorption {sR sS diffRate : ℝ} (hlt : sR < sS) (hD : 0 < diffRate) :
    StrictMonoOn (cubicAbsorption sR sS diffRate) (Set.Icc sR sS) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc sR sS)
    (contDiff_cubicAbsorption hlt hD.le).continuous.continuousOn ?_
  rw [interior_Icc, deriv_cubicAbsorption hlt hD.le]
  intro s hs
  have hne : absorptionDeriv sR sS diffRate s ≠ 0 := by
    rwa [← Function.mem_support, support_absorptionDeriv hlt hD]
  exact lt_of_le_of_ne (absorptionDeriv_nonneg sR sS diffRate s) hne.symm

/-- Global Lipschitz bound `|B(s₁) - B(s₂)| ≤ diffRate * |s₁ - s₂|` for all `sR, sS : ℝ`. -/
theorem abs_cubicAbsorption_sub_le {sR sS diffRate s₁ s₂ : ℝ} (hD : 0 ≤ diffRate) :
    |cubicAbsorption sR sS diffRate s₁ - cubicAbsorption sR sS diffRate s₂| ≤
      diffRate * |s₁ - s₂| := by
  rcases le_or_gt sS sR with hle | hlt
  · rw [cubicAbsorption_def, cubicAbsorption_def]
    simp only [hle, true_or, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg hD (abs_nonneg _)
  · have hbound : ∀ x ∈ (Set.univ : Set ℝ),
        ‖deriv (cubicAbsorption sR sS diffRate) x‖ ≤ diffRate := by
      intro x _
      rw [deriv_cubicAbsorption hlt hD, Real.norm_eq_abs,
        abs_of_nonneg (absorptionDeriv_nonneg sR sS diffRate x)]
      exact absorptionDeriv_le hD
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (s := Set.univ) (fun x _ ↦ (hasDerivAt_cubicAbsorption hlt hD x).differentiableAt)
      hbound convex_univ (Set.mem_univ s₂) (Set.mem_univ s₁)

private noncomputable def hermiteClamp (u : ℝ) : ℝ :=
  (min (max u 0) 1) ^ 2 * (3 - 2 * min (max u 0) 1)

private lemma continuous_hermiteClamp : Continuous hermiteClamp := by
  have hc : Continuous (fun u : ℝ ↦ min (max u 0) 1) :=
    (continuous_id.max continuous_const).min continuous_const
  exact (hc.pow 2).mul (continuous_const.sub (continuous_const.mul hc))

private lemma hermiteClamp_mem_Icc (u : ℝ) : hermiteClamp u ∈ Set.Icc 0 1 := by
  set c := min (max u 0) 1
  have hc0 : 0 ≤ c := le_min (le_max_right u 0) zero_le_one
  have hc1 : c ≤ 1 := min_le_right (max u 0) 1
  refine ⟨mul_nonneg (sq_nonneg c) (by linarith), ?_⟩
  have hid : 1 - c ^ 2 * (3 - 2 * c) = (1 - c) ^ 2 * (1 + 2 * c) := by ring
  have hnonneg : 0 ≤ (1 - c) ^ 2 * (1 + 2 * c) := mul_nonneg (sq_nonneg (1 - c)) (by linarith)
  change c ^ 2 * (3 - 2 * c) ≤ 1; linarith

private lemma cubicAbsorption_eq_hermiteClamp (sR sS diffRate s : ℝ) :
    cubicAbsorption sR sS diffRate s =
      (2 * diffRate / 3) * max (sS - sR) 0 * hermiteClamp ((s - sR) / (sS - sR)) := by
  rcases le_or_gt sS sR with hle | hlt
  · rw [max_eq_right (sub_nonpos.mpr hle), cubicAbsorption_def]; simp [hle]
  · have hpos : 0 < sS - sR := sub_pos.mpr hlt
    rw [max_eq_left hpos.le]
    rcases le_or_gt s sR with hsR | hsR
    · rw [cubicAbsorption_of_le_left hsR]
      have hu : (s - sR) / (sS - sR) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsR) hpos.le
      simp [hermiteClamp, max_eq_right hu]
    · rcases lt_or_ge s sS with hsS | hsS
      · rw [cubicAbsorption_of_mem_Icc hlt ⟨hsR.le, hsS.le⟩]
        have hu0 : 0 ≤ (s - sR) / (sS - sR) := div_nonneg (sub_nonneg.mpr hsR.le) hpos.le
        have hu1 : (s - sR) / (sS - sR) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simp only [hermiteClamp, max_eq_left hu0, min_eq_left hu1]
        have hne1 : sS - sR ≠ 0 := hpos.ne'
        have hne2 : sR - sS ≠ 0 := sub_ne_zero.mpr hlt.ne
        field_simp [hne1, hne2]; ring
      · rw [cubicAbsorption_of_le_right hlt hsS]
        have hu1 : 1 ≤ (s - sR) / (sS - sR) := (one_le_div hpos).mpr (by linarith)
        simp only [hermiteClamp, max_eq_left (zero_le_one.trans hu1), min_eq_right hu1]; ring

/-- Joint continuity of `cubicAbsorption` in `(sR, sS, diffRate, s)` across all of `ℝ⁴`. -/
theorem continuous_cubicAbsorption_uncurry :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ cubicAbsorption q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rw [continuous_iff_continuousAt]; intro q₀
  have hfun : (fun q : ℝ × ℝ × ℝ × ℝ ↦ cubicAbsorption q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ (2 * q.2.2.1 / 3) * max (q.2.1 - q.1) 0 *
        hermiteClamp ((q.2.2.2 - q.1) / (q.2.1 - q.1)) :=
    funext fun q ↦ cubicAbsorption_eq_hermiteClamp q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [hfun]
  have hc1 : Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ 2 * q.2.2.1 / 3) :=
    (continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).div_const 3
  have hc2 : Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ max (q.2.1 - q.1) 0) :=
    ((continuous_fst.comp continuous_snd).sub continuous_fst).max continuous_const
  rcases lt_or_ge q₀.1 q₀.2.1 with hlt | hge
  · have hquot : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ (q.2.2.2 - q.1) / (q.2.1 - q.1)) q₀ :=
      (((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_fst).continuousAt).div
        (((continuous_fst.comp continuous_snd).sub continuous_fst).continuousAt)
        (sub_ne_zero.mpr hlt.ne')
    exact (hc1.continuousAt.mul hc2.continuousAt).mul
      (continuous_hermiteClamp.continuousAt.comp hquot)
  · have hval : (2 * q₀.2.2.1 / 3) * max (q₀.2.1 - q₀.1) 0 *
        hermiteClamp ((q₀.2.2.2 - q₀.1) / (q₀.2.1 - q₀.1)) = 0 := by
      simp [max_eq_right (sub_nonpos.mpr hge)]
    rw [ContinuousAt, hval, tendsto_zero_iff_norm_tendsto_zero]
    have hmaj_cont : Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦
        |2 * q.2.2.1 / 3| * max (q.2.1 - q.1) 0) := hc1.abs.mul hc2
    have hmaj_zero : |2 * q₀.2.2.1 / 3| * max (q₀.2.1 - q₀.1) 0 = 0 := by
      simp [max_eq_right (sub_nonpos.mpr hge)]
    refine squeeze_zero (g := fun q : ℝ × ℝ × ℝ × ℝ ↦ |2 * q.2.2.1 / 3| * max (q.2.1 - q.1) 0)
      (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (le_max_right (q.2.1 - q.1) (0 : ℝ))]
      have hh := hermiteClamp_mem_Icc ((q.2.2.2 - q.1) / (q.2.1 - q.1))
      rw [abs_of_nonneg hh.1]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (le_max_right _ 0)) hh.2
    · simpa [hmaj_zero] using (hmaj_cont.continuousAt (x := q₀)).tendsto

/-! ### 2. Richards PDE, Observable Fluid Mass, Initial/Boundary Data, and Solutions -/

/-- Total mass per unit cross-sectional area of fluid absorbed across `[0, height]` at time `t`. -/
noncomputable def totalAbsorbedFluid (rhoL height : ℝ) (theta : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  rhoL * ∫ z in 0..height, theta z t

theorem totalAbsorbedFluid_def (rhoL height : ℝ) (theta : ℝ → ℝ → ℝ) (t : ℝ) :
    totalAbsorbedFluid rhoL height theta t = rhoL * ∫ z in 0..height, theta z t := by
  unfold totalAbsorbedFluid; rfl

@[simp, grind =]
theorem totalAbsorbedFluid_zero_height (rhoL : ℝ) (theta : ℝ → ℝ → ℝ) (t : ℝ) :
    totalAbsorbedFluid rhoL 0 theta t = 0 := by simp [totalAbsorbedFluid_def]

/-- Total absorbed fluid is nonnegative when `0 ≤ rhoL`, `0 ≤ height`, and `0 ≤ theta z t` on
`[0, height]`. -/
theorem totalAbsorbedFluid_nonneg {rhoL height t : ℝ} {theta : ℝ → ℝ → ℝ}
    (hrho : 0 ≤ rhoL) (hH : 0 ≤ height) (htheta : ∀ z ∈ Set.Icc 0 height, 0 ≤ theta z t) :
    0 ≤ totalAbsorbedFluid rhoL height theta t :=
  mul_nonneg hrho (intervalIntegral.integral_nonneg hH htheta)

/-- Total absorbed fluid is bounded above by the pore-volume capacity `rhoL * height * n0`. -/
theorem totalAbsorbedFluid_le_capacity {rhoL height n0 t : ℝ} {theta : ℝ → ℝ → ℝ}
    (hrho : 0 ≤ rhoL) (hH : 0 ≤ height)
    (hInt : IntervalIntegrable (fun z ↦ theta z t) MeasureTheory.volume 0 height)
    (htheta : ∀ z ∈ Set.Icc 0 height, theta z t ≤ n0) :
    totalAbsorbedFluid rhoL height theta t ≤ rhoL * height * n0 := by
  rw [totalAbsorbedFluid_def]
  have hle : (∫ z in 0..height, theta z t) ≤ ∫ _ in 0..height, n0 :=
    intervalIntegral.integral_mono_on hH hInt intervalIntegrable_const htheta
  have hconst : (∫ _ in 0..height, n0) = height * n0 := by simp [smul_eq_mul]
  rw [hconst] at hle
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hle hrho

/-- Spatial chain rule for `y ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (u y))`. -/
theorem hasDerivAt_cubicAbsorption_comp_fluidSaturation
    {n0 sR sS diffRate z d : ℝ} {u : ℝ → ℝ}
    (hlt : sR < sS) (hD : 0 ≤ diffRate) (hu : HasDerivAt u d z) :
    HasDerivAt (fun y ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (u y)))
      ((1 / n0) * absorptionDeriv sR sS diffRate (fluidSaturation n0 (u z)) * d) z := by
  have hs : HasDerivAt (fun y ↦ fluidSaturation n0 (u y)) (d / n0) z := by
    simp_rw [fluidSaturation_def]; exact hu.div_const n0
  have hc := (hasDerivAt_cubicAbsorption hlt hD (fluidSaturation n0 (u z))).comp z hs
  have heq : (1 / n0) * absorptionDeriv sR sS diffRate (fluidSaturation n0 (u z)) * d =
      absorptionDeriv sR sS diffRate (fluidSaturation n0 (u z)) * (d / n0) := by ring
  rw [heq]; exact hc

/-- Equivalence of the second-derivative and divergence forms of Richards' spatial operator. -/
theorem richards_secondDeriv_eq_divForm
    {n0 sR sS diffRate z t : ℝ} {theta : ℝ → ℝ → ℝ}
    (hlt : sR < sS) (hD : 0 ≤ diffRate)
    (hDiff : ∀ᶠ y in nhds z, DifferentiableAt ℝ (fun w ↦ theta w t) y) :
    deriv (fun y ↦ deriv (fun w ↦
        cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) y) z =
      deriv (fun y ↦ (1 / n0) *
        absorptionDeriv sR sS diffRate (fluidSaturation n0 (theta y t)) *
          deriv (fun w ↦ theta w t) y) z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hDiff] with y hy
  exact (hasDerivAt_cubicAbsorption_comp_fluidSaturation hlt hD hy.hasDerivAt).deriv

/-- Classical solution predicate for the one-dimensional Richards equation
`∂_t theta(z, t) = ∂_z^2 B(s(theta(z, t)))` on `[0, height] × [0, endTime]`. -/
def IsRichardsSolution (n0 sR sS diffRate height endTime : ℝ) (theta : ℝ → ℝ → ℝ) : Prop :=
  ∀ z ∈ Set.Icc 0 height, ∀ t ∈ Set.Icc 0 endTime,
    theta z t ∈ Set.Icc 0 n0 ∧
      DifferentiableAt ℝ (fun tau ↦ theta z tau) t ∧
      DifferentiableAt ℝ (fun y ↦ theta y t) z ∧
      DifferentiableAt ℝ (fun y ↦
        deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) y) z ∧
      deriv (fun tau ↦ theta z tau) t =
        deriv (fun y ↦
          deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) y) z

theorem isRichardsSolution_def (n0 sR sS diffRate height endTime : ℝ) (theta : ℝ → ℝ → ℝ) :
    IsRichardsSolution n0 sR sS diffRate height endTime theta ↔
      ∀ z ∈ Set.Icc 0 height, ∀ t ∈ Set.Icc 0 endTime,
        theta z t ∈ Set.Icc 0 n0 ∧
          DifferentiableAt ℝ (fun tau ↦ theta z tau) t ∧
          DifferentiableAt ℝ (fun y ↦ theta y t) z ∧
          DifferentiableAt ℝ (fun y ↦
            deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) y) z ∧
          deriv (fun tau ↦ theta z tau) t =
            deriv (fun y ↦
              deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) y)
              z := Iff.rfl

/-- Initial moisture profile for imbibition: `n0` at `z = 0` and `thetaBar` for `z ≠ 0`. -/
noncomputable def imbibitionInitialProfile (n0 thetaBar z : ℝ) : ℝ :=
  if z = 0 then n0 else thetaBar

theorem imbibitionInitialProfile_def (n0 thetaBar z : ℝ) :
    imbibitionInitialProfile n0 thetaBar z = if z = 0 then n0 else thetaBar := by
  unfold imbibitionInitialProfile; rfl

@[simp, grind =] theorem imbibitionInitialProfile_zero (n0 thetaBar : ℝ) :
    imbibitionInitialProfile n0 thetaBar 0 = n0 := by
  unfold imbibitionInitialProfile; exact ite_eq_left rfl

@[simp, grind =] theorem imbibitionInitialProfile_of_ne_zero {n0 thetaBar z : ℝ} (hz : z ≠ 0) :
    imbibitionInitialProfile n0 thetaBar z = thetaBar := by
  unfold imbibitionInitialProfile; exact ite_eq_right hz

/-- On `[0, height]`, `imbibitionInitialProfile` agrees with
`n0 * 1_{0}(z) + thetaBar * 1_{(0, height]}(z)`. -/
theorem imbibitionInitialProfile_eq_indicator_sum
    {n0 thetaBar height z : ℝ} (hz : z ∈ Set.Icc 0 height) :
    imbibitionInitialProfile n0 thetaBar z =
      n0 * Set.indicator {0} 1 z + thetaBar * Set.indicator (Set.Ioc 0 height) 1 z := by
  by_cases h0 : z = 0
  · subst h0; simp
  · have hpos : z ∈ Set.Ioc 0 height := ⟨lt_of_le_of_ne hz.1 (Ne.symm h0), hz.2⟩
    simp [h0, hpos]

/-- Dirichlet boundary conditions `theta(0, t) = n0` and `theta(height, t) = thetaBar` on
`[0, endTime]`. -/
def IsDirichletBoundary (n0 thetaBar height endTime : ℝ) (theta : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 endTime, theta 0 t = n0 ∧ theta height t = thetaBar

@[simp, grind =]
theorem isDirichletBoundary_iff (n0 thetaBar height endTime : ℝ) (theta : ℝ → ℝ → ℝ) :
    IsDirichletBoundary n0 thetaBar height endTime theta ↔
      ∀ t ∈ Set.Icc 0 endTime, theta 0 t = n0 ∧ theta height t = thetaBar := Iff.rfl

/-- Robin boundary conditions `theta(0, t) = n0` and
`∂_z theta(height, t) = kw * (thetaBar - theta(height, t))` on `[0, endTime]`. -/
def IsRobinBoundary (n0 thetaBar kw height endTime : ℝ) (theta : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 endTime,
    theta 0 t = n0 ∧
      DifferentiableAt ℝ (fun z ↦ theta z t) height ∧
      deriv (fun z ↦ theta z t) height = kw * (thetaBar - theta height t)

@[simp, grind =]
theorem isRobinBoundary_iff (n0 thetaBar kw height endTime : ℝ) (theta : ℝ → ℝ → ℝ) :
    IsRobinBoundary n0 thetaBar kw height endTime theta ↔
      ∀ t ∈ Set.Icc 0 endTime,
        theta 0 t = n0 ∧
          DifferentiableAt ℝ (fun z ↦ theta z t) height ∧
          deriv (fun z ↦ theta z t) height = kw * (thetaBar - theta height t) := Iff.rfl

/-- Integrating a classical Richards solution across `[0, height]` yields the net boundary
capillary flux balance. -/
theorem integral_timeDeriv_eq_boundary_flux
    {n0 sR sS diffRate height endTime t : ℝ} {theta : ℝ → ℝ → ℝ}
    (hSol : IsRichardsSolution n0 sR sS diffRate height endTime theta)
    (hH : 0 ≤ height) (ht : t ∈ Set.Icc 0 endTime)
    (hInt : IntervalIntegrable (fun z ↦ deriv (fun tau ↦ theta z tau) t)
      MeasureTheory.volume 0 height) :
    (∫ z in 0..height, deriv (fun tau ↦ theta z tau) t) =
      deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) height -
        deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hInt
  rw [Set.uIcc_of_le hH]
  intro z hz
  obtain ⟨_, _, _, hqDiff, hpde⟩ := hSol z hz t ht
  rw [hpde]; exact hqDiff.hasDerivAt

/-- Under Robin boundary conditions, the top capillary flux equals
`(1 / n0) * B'(theta(height, t) / n0) * (kw * (thetaBar - theta(height, t)))` and the smooth
saturated bottom boundary `z = 0` carries zero capillary flux when `sS ≤ 1`. -/
theorem robin_top_capillary_flux
    {n0 sR sS diffRate thetaBar kw height endTime t : ℝ} {theta : ℝ → ℝ → ℝ}
    (hRBC : IsRobinBoundary n0 thetaBar kw height endTime theta)
    (hlt : sR < sS) (hsS : sS ≤ 1) (hD : 0 ≤ diffRate) (hn0 : n0 ≠ 0)
    (ht : t ∈ Set.Icc 0 endTime) (hDiff0 : DifferentiableAt ℝ (fun z ↦ theta z t) 0) :
    deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) height =
        (1 / n0) * absorptionDeriv sR sS diffRate (fluidSaturation n0 (theta height t)) *
          (kw * (thetaBar - theta height t)) ∧
      deriv (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta w t))) 0 = 0 := by
  obtain ⟨h0, hDiffH, hDerivH⟩ := hRBC t ht
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_cubicAbsorption_comp_fluidSaturation hlt hD hDiffH.hasDerivAt).deriv, hDerivH]
  · rw [(hasDerivAt_cubicAbsorption_comp_fluidSaturation hlt hD hDiff0.hasDerivAt).deriv,
      h0, fluidSaturation_self hn0, absorptionDeriv_of_le_right hsS hD]; ring

/-- Classical solution family (a): every constant moisture state `c ∈ [0, n0]` solves Richards'
equation classically on `[0, height] × [0, endTime]`. -/
theorem isRichardsSolution_const {n0 sR sS diffRate height endTime c : ℝ}
    (hc : c ∈ Set.Icc 0 n0) :
    IsRichardsSolution n0 sR sS diffRate height endTime (fun _ _ ↦ c) := by
  intro z _ t _
  have hd : (fun y ↦ deriv (fun _ : ℝ ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 c)) y) =
      fun _ ↦ 0 := funext fun y ↦ deriv_const (𝕜 := ℝ) y _
  refine ⟨hc, differentiableAt_const c, differentiableAt_const c, ?_, ?_⟩
  · rw [hd]; exact differentiableAt_const 0
  · rw [hd, deriv_const (𝕜 := ℝ), deriv_const (𝕜 := ℝ)]

/-- Classical solution family (b): every spatially differentiable sub-residual profile
`theta0(z) ∈ [0, n0 * sR]` (`0 < n0`, `sR < sS ≤ 1`) has `B ≡ 0` (zero hydraulic flow) and solves
Richards' equation classically. -/
theorem isRichardsSolution_subresidual {n0 sR sS diffRate height endTime : ℝ}
    {theta0 : ℝ → ℝ} (hn0 : 0 < n0) (hlt : sR < sS) (hsS : sS ≤ 1)
    (hDiff : Differentiable ℝ theta0) (hSub : ∀ z, theta0 z ∈ Set.Icc 0 (n0 * sR)) :
    (∀ z, cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta0 z)) = 0) ∧
      IsRichardsSolution n0 sR sS diffRate height endTime (fun z _ ↦ theta0 z) := by
  have hB0 : ∀ z, cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta0 z)) = 0 := fun z ↦ by
    refine cubicAbsorption_of_le_left ?_
    rw [fluidSaturation_def, div_le_iff₀ hn0]; linarith [(hSub z).2]
  refine ⟨hB0, fun z _ t _ ↦ ?_⟩
  have hmem : theta0 z ∈ Set.Icc 0 n0 :=
    ⟨(hSub z).1, (hSub z).2.trans (mul_le_of_le_one_right hn0.le (hlt.le.trans hsS))⟩
  have hfn : (fun w ↦ cubicAbsorption sR sS diffRate (fluidSaturation n0 (theta0 w))) =
      fun _ ↦ 0 := funext hB0
  have hd : (fun y ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) y) = fun _ ↦ 0 :=
    funext fun y ↦ deriv_const (𝕜 := ℝ) y (0 : ℝ)
  refine ⟨hmem, differentiableAt_const _, hDiff z, ?_, ?_⟩
  · rw [hfn, hd]; exact differentiableAt_const 0
  · rw [hfn, hd, deriv_const (𝕜 := ℝ), deriv_const (𝕜 := ℝ)]

private lemma exists_cubicAbsorption_eq {sR sS diffRate y : ℝ}
    (hlt : sR < sS) (hD : 0 < diffRate)
    (hy : y ∈ Set.Ioo 0 ((2 * diffRate / 3) * (sS - sR))) :
    ∃ s ∈ Set.Icc sR sS, cubicAbsorption sR sS diffRate s = y := by
  have hivt := intermediate_value_Icc hlt.le
    (contDiff_cubicAbsorption hlt hD.le).continuous.continuousOn
  rw [cubicAbsorption_of_le_left le_rfl, cubicAbsorption_of_le_right hlt le_rfl] at hivt
  exact hivt ⟨hy.1.le, hy.2.le⟩

private noncomputable def invCubicAbsorption (sR sS diffRate y : ℝ) : ℝ :=
  if h : sR < sS ∧ 0 < diffRate ∧ y ∈ Set.Ioo 0 ((2 * diffRate / 3) * (sS - sR)) then
    (exists_cubicAbsorption_eq h.1 h.2.1 h.2.2).choose
  else sR

private lemma invCubicAbsorption_spec {sR sS diffRate y : ℝ}
    (hlt : sR < sS) (hD : 0 < diffRate)
    (hy : y ∈ Set.Ioo 0 ((2 * diffRate / 3) * (sS - sR))) :
    invCubicAbsorption sR sS diffRate y ∈ Set.Ioo sR sS ∧
      cubicAbsorption sR sS diffRate (invCubicAbsorption sR sS diffRate y) = y := by
  have hspec : invCubicAbsorption sR sS diffRate y ∈ Set.Icc sR sS ∧
      cubicAbsorption sR sS diffRate (invCubicAbsorption sR sS diffRate y) = y := by
    unfold invCubicAbsorption; split_ifs with h
    · exact (exists_cubicAbsorption_eq h.1 h.2.1 h.2.2).choose_spec
    · exact False.elim (h ⟨hlt, hD, hy⟩)
  refine ⟨⟨lt_of_le_of_ne hspec.1.1 (fun hEq ↦ ?_),
    lt_of_le_of_ne hspec.1.2 (fun hEq ↦ ?_)⟩, hspec.2⟩
  · rw [← hEq, cubicAbsorption_of_le_left le_rfl] at hspec; exact hy.1.ne hspec.2
  · rw [hEq, cubicAbsorption_of_le_right hlt le_rfl] at hspec; exact hy.2.ne hspec.2.symm

private lemma invCubicAbsorption_comp_self {sR sS diffRate s : ℝ}
    (hlt : sR < sS) (hD : 0 < diffRate) (hs : s ∈ Set.Ioo sR sS) :
    invCubicAbsorption sR sS diffRate (cubicAbsorption sR sS diffRate s) = s := by
  have hmono := strictMonoOn_cubicAbsorption hlt hD
  have h0 := hmono ⟨le_rfl, hlt.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
  have h1 := hmono ⟨hs.1.le, hs.2.le⟩ ⟨hlt.le, le_rfl⟩ hs.2
  rw [cubicAbsorption_of_le_left le_rfl] at h0
  rw [cubicAbsorption_of_le_right hlt le_rfl] at h1
  obtain ⟨hm, heq⟩ := invCubicAbsorption_spec hlt hD ⟨h0, h1⟩
  exact hmono.injOn ⟨hm.1.le, hm.2.le⟩ ⟨hs.1.le, hs.2.le⟩ heq

private lemma continuousAt_invCubicAbsorption {sR sS diffRate y : ℝ}
    (hlt : sR < sS) (hD : 0 < diffRate)
    (hy : y ∈ Set.Ioo 0 ((2 * diffRate / 3) * (sS - sR))) :
    ContinuousAt (invCubicAbsorption sR sS diffRate) y := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨hs₀, heq₀⟩ := invCubicAbsorption_spec hlt hD hy
  let s₀ := invCubicAbsorption sR sS diffRate y
  let r := min (ε / 2) (min ((s₀ - sR) / 2) ((sS - s₀) / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
  have hrL : r ≤ (s₀ - sR) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrU : r ≤ (sS - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrε : r ≤ ε / 2 := min_le_left _ _
  have hsL : s₀ - r ∈ Set.Ioo sR sS := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hsU : s₀ + r ∈ Set.Ioo sR sS := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hmonoB := strictMonoOn_cubicAbsorption hlt hD
  have hyL : cubicAbsorption sR sS diffRate (s₀ - r) < y := by
    rw [← heq₀]; exact hmonoB ⟨hsL.1.le, hsL.2.le⟩ ⟨hs₀.1.le, hs₀.2.le⟩ (by linarith)
  have hyU : y < cubicAbsorption sR sS diffRate (s₀ + r) := by
    rw [← heq₀]; exact hmonoB ⟨hs₀.1.le, hs₀.2.le⟩ ⟨hsU.1.le, hsU.2.le⟩ (by linarith)
  have hbL : 0 < cubicAbsorption sR sS diffRate (s₀ - r) := by
    simpa [cubicAbsorption_of_le_left le_rfl] using
      hmonoB ⟨le_rfl, hlt.le⟩ ⟨hsL.1.le, hsL.2.le⟩ hsL.1
  have hbU : cubicAbsorption sR sS diffRate (s₀ + r) < (2 * diffRate / 3) * (sS - sR) := by
    simpa [cubicAbsorption_of_le_right hlt le_rfl] using
      hmonoB ⟨hsU.1.le, hsU.2.le⟩ ⟨hlt.le, le_rfl⟩ hsU.2
  refine ⟨min (y - cubicAbsorption sR sS diffRate (s₀ - r))
    (cubicAbsorption sR sS diffRate (s₀ + r) - y), lt_min (sub_pos.mpr hyL) (sub_pos.mpr hyU), ?_⟩
  intro w hw
  rw [Real.dist_eq] at hw ⊢
  have hwL : cubicAbsorption sR sS diffRate (s₀ - r) < w := by
    linarith [(abs_lt.mp hw).1, min_le_left (y - cubicAbsorption sR sS diffRate (s₀ - r))
      (cubicAbsorption sR sS diffRate (s₀ + r) - y)]
  have hwU : w < cubicAbsorption sR sS diffRate (s₀ + r) := by
    linarith [(abs_lt.mp hw).2, min_le_right (y - cubicAbsorption sR sS diffRate (s₀ - r))
      (cubicAbsorption sR sS diffRate (s₀ + r) - y)]
  obtain ⟨hw_mem, hw_eq⟩ := invCubicAbsorption_spec hlt hD ⟨hbL.trans hwL, hwU.trans hbU⟩
  have hgt : s₀ - r < invCubicAbsorption sR sS diffRate w := by
    by_contra hle; exact not_le_of_gt hwL (hw_eq ▸ hmonoB.monotoneOn
      ⟨hw_mem.1.le, hw_mem.2.le⟩ ⟨hsL.1.le, hsL.2.le⟩ (not_lt.mp hle))
  have hlt' : invCubicAbsorption sR sS diffRate w < s₀ + r := by
    by_contra hge; exact not_le_of_gt hwU (hw_eq ▸ hmonoB.monotoneOn
      ⟨hsU.1.le, hsU.2.le⟩ ⟨hw_mem.1.le, hw_mem.2.le⟩ (not_lt.mp hge))
  exact abs_lt.mpr ⟨by dsimp [s₀] at hgt ⊢; linarith, by dsimp [s₀] at hlt' ⊢; linarith⟩

private lemma hasDerivAt_invCubicAbsorption {sR sS diffRate y : ℝ}
    (hlt : sR < sS) (hD : 0 < diffRate)
    (hy : y ∈ Set.Ioo 0 ((2 * diffRate / 3) * (sS - sR))) :
    HasDerivAt (invCubicAbsorption sR sS diffRate)
      (absorptionDeriv sR sS diffRate (invCubicAbsorption sR sS diffRate y))⁻¹ y := by
  have hs₀ := (invCubicAbsorption_spec hlt hD hy).1
  have hne : absorptionDeriv sR sS diffRate (invCubicAbsorption sR sS diffRate y) ≠ 0 := by
    rwa [← Function.mem_support, support_absorptionDeriv hlt hD]
  refine HasDerivAt.of_local_left_inverse (continuousAt_invCubicAbsorption hlt hD hy)
    (hasDerivAt_cubicAbsorption hlt hD.le _) hne ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with w hw using (invCubicAbsorption_spec hlt hD hw).2

/-- Explicit non-constant steady mobile moisture profile across `[0, height]`, constructed by
inverting `cubicAbsorption` along the affine potential between `(3 * sR + sS) / 4` and
`(sR + 3 * sS) / 4`. -/
noncomputable def steadyMobileProfile (n0 sR sS diffRate height z : ℝ) : ℝ :=
  n0 * invCubicAbsorption sR sS diffRate
    (cubicAbsorption sR sS diffRate ((3 * sR + sS) / 4) +
      ((cubicAbsorption sR sS diffRate ((sR + 3 * sS) / 4) -
          cubicAbsorption sR sS diffRate ((3 * sR + sS) / 4)) / height) * z)

/-- Classical solution family (c): for `0 < n0`, `0 ≤ sR < sS ≤ 1`, `0 < diffRate`, and
`0 < height`, `steadyMobileProfile` is a non-constant stationary classical solution of Richards'
equation with constant strictly positive capillary volumetric flux across `[0, height]`. -/
theorem isRichardsSolution_steadyMobileProfile
    {n0 sR sS diffRate height endTime : ℝ}
    (hn0 : 0 < n0) (hsR : 0 ≤ sR) (hlt : sR < sS) (hsS : sS ≤ 1)
    (hD : 0 < diffRate) (hH : 0 < height) :
    IsRichardsSolution n0 sR sS diffRate height endTime
        (fun z _ ↦ steadyMobileProfile n0 sR sS diffRate height z) ∧
      steadyMobileProfile n0 sR sS diffRate height 0 <
        steadyMobileProfile n0 sR sS diffRate height height ∧
      ∃ flux > 0, ∀ z ∈ Set.Icc 0 height,
        deriv (fun w ↦ cubicAbsorption sR sS diffRate
          (fluidSaturation n0 (steadyMobileProfile n0 sR sS diffRate height w))) z = flux := by
  let s₁ := (3 * sR + sS) / 4
  let s₂ := (sR + 3 * sS) / 4
  let b₁ := cubicAbsorption sR sS diffRate s₁
  let b₂ := cubicAbsorption sR sS diffRate s₂
  let bMax := (2 * diffRate / 3) * (sS - sR)
  let phi : ℝ → ℝ := fun z ↦ b₁ + ((b₂ - b₁) / height) * z
  have hs₁ : s₁ ∈ Set.Ioo sR sS := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
  have hs₂ : s₂ ∈ Set.Ioo sR sS := ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
  have hmono := strictMonoOn_cubicAbsorption hlt hD
  have hb₁_pos : 0 < b₁ := by
    simpa [cubicAbsorption_of_le_left le_rfl] using
      hmono ⟨le_rfl, hlt.le⟩ ⟨hs₁.1.le, hs₁.2.le⟩ hs₁.1
  have hb₁₂ : b₁ < b₂ :=
    hmono ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₂.1.le, hs₂.2.le⟩ (by dsimp [s₁, s₂]; linarith)
  have hb₂_lt : b₂ < bMax := by
    simpa [cubicAbsorption_of_le_right hlt le_rfl] using
      hmono ⟨hs₂.1.le, hs₂.2.le⟩ ⟨hlt.le, le_rfl⟩ hs₂.2
  have hU_open : IsOpen {w : ℝ | phi w ∈ Set.Ioo 0 bMax} :=
    isOpen_Ioo.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hIcc_sub : Set.Icc 0 height ⊆ {w : ℝ | phi w ∈ Set.Ioo 0 bMax} := fun z hz ↦ by
    have hslope : 0 ≤ (b₂ - b₁) / height := div_nonneg (sub_nonneg.mpr hb₁₂.le) hH.le
    have hmul := mul_le_mul_of_nonneg_left hz.2 hslope
    rw [div_mul_cancel₀ _ hH.ne'] at hmul
    exact ⟨hb₁_pos.trans_le (by dsimp only [phi]; linarith [mul_nonneg hslope hz.1]),
      lt_of_le_of_lt (by dsimp only [phi]; linarith) hb₂_lt⟩
  have hphi_deriv : ∀ y : ℝ, HasDerivAt phi ((b₂ - b₁) / height) y := fun y ↦ by
    simpa [phi] using ((hasDerivAt_id y).const_mul ((b₂ - b₁) / height)).const_add b₁
  have hderiv_U : ∀ y ∈ {w : ℝ | phi w ∈ Set.Ioo 0 bMax},
      deriv (fun w ↦ cubicAbsorption sR sS diffRate
        (fluidSaturation n0 (steadyMobileProfile n0 sR sS diffRate height w))) y =
        (b₂ - b₁) / height := fun y hy ↦ by
    refine ((hphi_deriv y).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hU_open.mem_nhds hy] with w hw
    have hsat : fluidSaturation n0 (steadyMobileProfile n0 sR sS diffRate height w) =
        invCubicAbsorption sR sS diffRate (phi w) := by
      rw [fluidSaturation_def]
      exact mul_div_cancel_left₀ (invCubicAbsorption sR sS diffRate (phi w)) hn0.ne'
    rw [hsat]; exact (invCubicAbsorption_spec hlt hD hw).2
  refine ⟨fun z hz t _ ↦ ?_, ?_, ⟨(b₂ - b₁) / height, div_pos (sub_pos.mpr hb₁₂) hH,
    fun z hz ↦ hderiv_U z (hIcc_sub hz)⟩⟩
  · have hzU : phi z ∈ Set.Ioo 0 bMax := hIcc_sub hz
    have hinv := (invCubicAbsorption_spec hlt hD hzU).1
    have hmem : steadyMobileProfile n0 sR sS diffRate height z ∈ Set.Icc 0 n0 :=
      ⟨mul_nonneg hn0.le (hsR.trans hinv.1.le),
        mul_le_of_le_one_right hn0.le (hinv.2.le.trans hsS)⟩
    have hu_diff : DifferentiableAt ℝ (steadyMobileProfile n0 sR sS diffRate height) z :=
      ((hasDerivAt_invCubicAbsorption hlt hD hzU).differentiableAt.comp z
        (hphi_deriv z).differentiableAt).const_mul n0
    have hq_d : HasDerivAt (fun y ↦ deriv (fun w ↦ cubicAbsorption sR sS diffRate
        (fluidSaturation n0 (steadyMobileProfile n0 sR sS diffRate height w))) y) 0 z := by
      refine (hasDerivAt_const z ((b₂ - b₁) / height)).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hzU] with y hy using hderiv_U y hy
    exact ⟨hmem, differentiableAt_const _, hu_diff, hq_d.differentiableAt,
      by rw [deriv_const (𝕜 := ℝ), hq_d.deriv]⟩
  · have h0 : steadyMobileProfile n0 sR sS diffRate height 0 = n0 * s₁ := by
      change n0 * invCubicAbsorption sR sS diffRate (b₁ + ((b₂ - b₁) / height) * 0) = n0 * s₁
      rw [mul_zero, add_zero, invCubicAbsorption_comp_self hlt hD hs₁]
    have h1 : steadyMobileProfile n0 sR sS diffRate height height = n0 * s₂ := by
      change n0 * invCubicAbsorption sR sS diffRate (b₁ + ((b₂ - b₁) / height) * height) = n0 * s₂
      rw [div_mul_cancel₀ _ hH.ne', add_sub_cancel, invCubicAbsorption_comp_self hlt hD hs₂]
    rw [h0, h1]; exact mul_lt_mul_of_pos_left (by dsimp [s₁, s₂]; linarith) hn0

/-! ### 3. Ambient Moisture Content and Saturated Vapor Density Polynomial -/

/-- Ambient moisture fraction `2.33 * 10 ^ (-5)` reported for the laboratory imbibition tests. -/
noncomputable def ambientMoistureBar : ℝ := 2.33 * (10 : ℝ) ^ (-5 : ℤ)

/-- Literal evaluation of the printed saturated-vapor-density polynomial with unscaled quadratic
and cubic coefficients. -/
noncomputable def printedSvdMoisturePoly : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) * (5.02 + 0.32 * 27 + 8.18 * (27 : ℝ) ^ 2 + 3.12 * (27 : ℝ) ^ 3) *
    (80 / 100)

/-- Evaluation of the rescaled saturated-vapor-density polynomial with decade factors `10 ^ (-3)`
and `10 ^ (-4)` on the quadratic and cubic temperature terms. -/
noncomputable def rescaledSvdMoisturePoly : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) *
    (5.02 + 0.32 * 27 + 8.18 * (10 : ℝ) ^ (-3 : ℤ) * (27 : ℝ) ^ 2 +
      3.12 * (10 : ℝ) ^ (-4 : ℤ) * (27 : ℝ) ^ 3) * (80 / 100)

theorem ambientMoistureBar_def : ambientMoistureBar = 2.33 * (10 : ℝ) ^ (-5 : ℤ) := by
  unfold ambientMoistureBar; rfl

theorem printedSvdMoisturePoly_def :
    printedSvdMoisturePoly =
      (10 : ℝ) ^ (-6 : ℤ) * (5.02 + 0.32 * 27 + 8.18 * (27 : ℝ) ^ 2 + 3.12 * (27 : ℝ) ^ 3) *
        (80 / 100) := by
  unfold printedSvdMoisturePoly; rfl

theorem rescaledSvdMoisturePoly_def :
    rescaledSvdMoisturePoly =
      (10 : ℝ) ^ (-6 : ℤ) *
        (5.02 + 0.32 * 27 + 8.18 * (10 : ℝ) ^ (-3 : ℤ) * (27 : ℝ) ^ 2 +
          3.12 * (10 : ℝ) ^ (-4 : ℤ) * (27 : ℝ) ^ 3) * (80 / 100) := by
  unfold rescaledSvdMoisturePoly; rfl

/-- Exact rational evaluation `53910272 / 1000000000` of `printedSvdMoisturePoly`. -/
theorem printedSvdMoisturePoly_eq : printedSvdMoisturePoly = 53910272 / 1000000000 := by
  unfold printedSvdMoisturePoly; norm_num

/-- The unscaled polynomial `printedSvdMoisturePoly` does not equal `ambientMoistureBar`. -/
theorem printedSvdMoisturePoly_ne_ambientMoistureBar :
    printedSvdMoisturePoly ≠ ambientMoistureBar := by
  unfold printedSvdMoisturePoly ambientMoistureBar; norm_num

/-- The unscaled polynomial `printedSvdMoisturePoly` exceeds the upper porosity bounds of
Carrara marble (`4 / 100`) and wackestone (`25 / 10000`). -/
theorem printedSvdMoisturePoly_gt_porosity_upper :
    4 / 100 < printedSvdMoisturePoly ∧ 25 / 10000 < printedSvdMoisturePoly := by
  rw [printedSvdMoisturePoly_eq]; norm_num

/-- The ambient moisture constant `ambientMoistureBar` lies strictly in `(0, 5 / 10000)`. -/
theorem ambientMoistureBar_mem_Ioo : ambientMoistureBar ∈ Set.Ioo 0 (5 / 10000) := by
  unfold ambientMoistureBar; simp only [Set.mem_Ioo]; norm_num

/-- Restoring the `10 ^ (-3)` and `10 ^ (-4)` decade factors places `rescaledSvdMoisturePoly`
inside `(2 * 10 ^ (-5), 3 * 10 ^ (-5))` and strictly below `5 / 10000`. -/
theorem rescaledSvdMoisturePoly_mem_Ioo :
    rescaledSvdMoisturePoly ∈ Set.Ioo (2 * (10 : ℝ) ^ (-5 : ℤ)) (3 * (10 : ℝ) ^ (-5 : ℤ)) ∧
      rescaledSvdMoisturePoly ∈ Set.Ioo 0 (5 / 10000) := by
  unfold rescaledSvdMoisturePoly; simp only [Set.mem_Ioo]; norm_num

end Papers.arxiv_2506_07656
