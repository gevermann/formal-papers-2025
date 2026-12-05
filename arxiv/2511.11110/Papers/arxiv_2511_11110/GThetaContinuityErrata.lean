module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.GThetaContinuityField

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample for `N ≥ 2` Path Continuity of `𝓜_Θ⁻¹ G` in `𝓖_{Θ,0}`

Building on the explicit two-parameter probability space `(SpikeOmega, spikeProbMeasure)` and
`C¹`-path stationary-increment driving field `spikeNoise : (Fin 2 → ℝ) → SpikeOmega → ℝ` with
parameter `Θ = (1, 1)` constructed in `Papers.arxiv_2511_11110.GThetaContinuityField`, this
module proves under standard Lean axioms that `spikeNoise` satisfies
`MemGThetaZero (fun _ ↦ 1) spikeNoise spikeProbMeasure` (`Definition 2.26` of `versio6.tex`),
while its improper exponential Riemann-Stieltjes integral `𝓜_Θ⁻¹ spikeNoise` blows up almost
surely on every compact interval `[0, 2]` along the `t₁ = 0` boundary axis. Consequently:

1. `MemGThetaZero Θ G P` (even with `C¹` sample paths for `G`) does not imply
   `HasContImproperExpRSIntegral Θ G P` in dimension `N ≥ 2`
   (`not_hasContImproperExpRSIntegral_of_memGThetaZero`);
2. `mThetaInv Θ spikeNoise spikeProbMeasure` fails `HasAEContinuousPosPaths`
   (`not_hasAEContinuousPosPaths_mThetaInv_of_memGThetaZero`);
3. No stationary solution exists to `SatisfiesLangevin Θ X spikeNoise spikeProbMeasure`, refuting
   an unqualified `N ≥ 2` version of `Theorem 4.6`
   (`not_exists_stationary_satisfiesLangevin_of_memGThetaZero`);
4. `spikeNoise` is not `GThetaZeroEquiv` to `mTheta Θ Y` for any path-continuous self-similar field
   `Y` (nor for `mTheta Θ (lampertiTransform Θ X)`), refuting unqualified surjectivity in
   `Theorem 4.3` and `Corollary 4.4` for `N ≥ 2`
   (`not_exists_mTheta_gThetaZeroEquiv_of_memGThetaZero`,
   `not_exists_stationary_mTheta_gThetaZeroEquiv_of_memGThetaZero`).

## Main declarations

See `Papers.arxiv_2511_11110.GThetaContinuityField` for `SpikeOmega`, `spikeProbMeasure`,
`spikeNoise`, `spikeNoise_contDiff`, and `expRSApprox_spikeNoise_eq`.

* `Papers.arxiv_2511_11110.spikeNoise_memGThetaZero`: membership of `spikeNoise` in `𝓖_{Θ,0}` for
  `Θ = (1, 1)`.
* `Papers.arxiv_2511_11110.not_hasContImproperExpRSIntegral_of_memGThetaZero`,
  `Papers.arxiv_2511_11110.not_hasAEContinuousPosPaths_mThetaInv_of_memGThetaZero`,
  `Papers.arxiv_2511_11110.not_exists_stationary_satisfiesLangevin_of_memGThetaZero`,
  `Papers.arxiv_2511_11110.not_exists_mTheta_gThetaZeroEquiv_of_memGThetaZero`,
  `Papers.arxiv_2511_11110.not_exists_stationary_mTheta_gThetaZeroEquiv_of_memGThetaZero`, and
  `Papers.arxiv_2511_11110.exists_memGThetaZero_counterexamples_dimTwo`: formal refutations of
  the unqualified `N ≥ 2` continuity, existence, and surjectivity statements.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

public section

namespace Papers.arxiv_2511_11110

section GThetaContinuityErrata

local instance instFactOnePosErrata : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Expectation bound for `spikeDensity` and `IsImproperExpRSIntegral` -/

private theorem lintegral_spikeDensity_le_two (u₁ u₂ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (spikeDensity ω u₁ u₂) ∂spikeProbMeasure ≤ 2 := by
  have hmH : Measurable fun ω : SpikeOmega ↦ ENNReal.ofReal (spikeDensity ω u₁ u₂) :=
    ENNReal.measurable_ofReal.comp (measurable_spikeDensity_uncurry.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  rw [spikeProbMeasure_def, lintegral_prod _ hmH.aemeasurable]
  have hinner : ∀ ω₀ : SpikeOmega₀,
      ∫⁻ ω₁ : SpikeOmega₁, ENNReal.ofReal (spikeDensity (ω₀, ω₁) u₁ u₂) ∂spikeMeasure₁ ≤ 2 := by
    intro ω₀
    let j₀ := spikeActiveJ ω₀ u₁; let k₀ := spikeActiveK ω₀ u₂
    let a₂ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 ω₀.2 : ℝ)
    let gPair : ℝ × ℝ → ℝ≥0∞ := fun vw ↦ ENNReal.ofReal (spikeScaleVal vw.2 *
      spikeBump (spikeScaleVal vw.2 ^ 3 * (u₂ - (k₀ + a₂ + max 0 (min 1 vw.1) / 4))))
    have hgPair_meas : Measurable gPair := by
      have hv : Measurable fun vw : ℝ × ℝ ↦ max 0 (min 1 vw.1) :=
        (continuous_const.max (continuous_const.min continuous_id)).measurable.comp measurable_fst
      have hM : Measurable fun vw : ℝ × ℝ ↦ spikeScaleVal vw.2 :=
        measurable_spikeScaleVal.comp measurable_snd
      exact ENNReal.measurable_ofReal.comp <| hM.mul <| continuous_spikeBump.measurable.comp <|
        (hM.pow_const 3).mul (measurable_const.sub (measurable_const.add (hv.div_const 4)))
    have hpt : ∀ ω₁ : SpikeOmega₁,
        ENNReal.ofReal (spikeDensity (ω₀, ω₁) u₁ u₂) ≤ gPair (ω₁ (j₀, k₀)) := by
      intro ω₁; refine ENNReal.ofReal_le_ofReal ?_; rw [spikeDensity_eq_bump_active]
      change spikeBumpProd (ω₀, ω₁) j₀ k₀ u₁ u₂ ≤ _
      rw [spikeBumpProd_eq, spikeBumpFactor₂_apply, spikeScale_def, spikeWCoord_def,
        spikeVCoord_def, spikeAlpha₂_def, mul_assoc]
      dsimp only
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (spikeBump_nonneg _) (spikeBump_le_one _))
        (by linarith [one_le_spikeScaleVal (ω₁ (j₀, k₀)).2])
    calc
      ∫⁻ ω₁ : SpikeOmega₁, ENNReal.ofReal (spikeDensity (ω₀, ω₁) u₁ u₂) ∂spikeMeasure₁ ≤
          ∫⁻ ω₁ : SpikeOmega₁, gPair (ω₁ (j₀, k₀)) ∂spikeMeasure₁ := lintegral_mono hpt
      _ = ∫⁻ vw : ℝ × ℝ, gPair vw ∂spikeCoordPairMeasure := by
          rw [← lintegral_map hgPair_meas (measurable_pi_apply (j₀, k₀)),
            spikeMeasure₁_map_eval]
      _ = ∫⁻ w in Set.Ico (0 : ℝ) 1, ∫⁻ v in Set.Ico (0 : ℝ) 1, gPair (v, w) := by
          rw [spikeCoordPairMeasure_def]; exact lintegral_prod_symm _ hgPair_meas.aemeasurable
      _ ≤ ∫⁻ _w in Set.Ico (0 : ℝ) 1, (2 : ℝ≥0∞) := by
          refine lintegral_mono fun w ↦ ?_
          let m : ℝ := spikeScaleVal w; have hm1 : 1 ≤ m := one_le_spikeScaleVal w
          have hm_pos : 0 < m := by linarith
          let c : ℝ := u₂ - (k₀ + a₂)
          let I : Set ℝ := Set.Icc (4 * c - m⁻¹ ^ 3) (4 * c + m⁻¹ ^ 3)
          have hsub : ∀ v ∈ Set.Ico (0 : ℝ) 1,
              gPair (v, w) ≤ I.indicator (fun _ ↦ ENNReal.ofReal m) v := by
            intro v hv; dsimp only [gPair]
            rw [show max 0 (min 1 v) = v by rw [min_eq_right hv.2.le, max_eq_right hv.1]]
            by_cases hvI : v ∈ I
            · rw [Set.indicator_of_mem hvI]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_of_le_one_right hm_pos.le (spikeBump_le_one _))
            · rw [Set.indicator_of_notMem hvI]
              have hge : 1 / 4 ≤ |m ^ 3 * (c - v / 4)| := by
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hvI
                have hm3_pos : 0 < m ^ 3 := pow_pos hm_pos 3
                have h4v : 1 / m ^ 3 < |4 * c - v| := by
                  rw [one_div, ← inv_pow]; rcases hvI with hlt | hgt
                  · exact (by linarith : m⁻¹ ^ 3 < 4 * c - v).trans_le (le_abs_self _)
                  · exact (by linarith : m⁻¹ ^ 3 < -(4 * c - v)).trans_le (neg_le_abs _)
                rw [show m ^ 3 * (c - v / 4) = (m ^ 3 / 4) * (4 * c - v) by ring, abs_mul,
                  abs_of_pos (by positivity : 0 < m ^ 3 / 4)]
                have hmul := mul_lt_mul_of_pos_left h4v (by positivity : 0 < m ^ 3 / 4)
                have hsimp : (m ^ 3 / 4) * (1 / m ^ 3) = 1 / 4 := by field_simp [hm3_pos.ne']
                linarith
              have harg : spikeScaleVal w ^ 3 * (u₂ - (↑k₀ + a₂ + v / 4)) =
                  m ^ 3 * (c - v / 4) := by
                dsimp only [m, c]; ring
              rw [harg, spikeBump_eq_zero_of_le hge, mul_zero, ENNReal.ofReal_zero]
          calc
            ∫⁻ v in Set.Ico (0 : ℝ) 1, gPair (v, w) ≤
                ∫⁻ v in Set.Ico (0 : ℝ) 1, I.indicator (fun _ ↦ ENNReal.ofReal m) v :=
              lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ico hsub)
            _ ≤ ∫⁻ v : ℝ, I.indicator (fun _ ↦ ENNReal.ofReal m) v :=
              lintegral_mono' Measure.restrict_le_self le_rfl
            _ = ENNReal.ofReal m * volume I := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, mul_comm]
            _ = ENNReal.ofReal (2 * m⁻¹ ^ 2) := by
              rw [Real.volume_Icc,
                show 4 * c + m⁻¹ ^ 3 - (4 * c - m⁻¹ ^ 3) = 2 * m⁻¹ ^ 3 by ring,
                ← ENNReal.ofReal_mul hm_pos.le]; congr 1; field_simp [hm_pos.ne']
            _ ≤ 2 := by
              rw [show (2 : ℝ≥0∞) =
                ENNReal.ofReal 2 by norm_num]; refine ENNReal.ofReal_le_ofReal ?_
              have hinv1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
              have hinv2 : m⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hm_pos.le]
              linarith
      _ = 2 := by simp
  calc
    ∫⁻ ω₀ : SpikeOmega₀, ∫⁻ ω₁ : SpikeOmega₁, ENNReal.ofReal (spikeDensity (ω₀, ω₁) u₁ u₂)
        ∂spikeMeasure₁ ∂spikeMeasure₀ ≤ ∫⁻ _ω₀ : SpikeOmega₀, (2 : ℝ≥0∞) ∂spikeMeasure₀ :=
      lintegral_mono hinner
    _ = 2 := by simp

private theorem lintegral_Iic_exp_le (c : ℝ) :
    ∫⁻ x in Set.Iic c, ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Real.exp c) := by
  have h1 : ∀ n : ℕ, ∫⁻ x in Set.Icc (c - n) c, ENNReal.ofReal (Real.exp x) ≤
      ENNReal.ofReal (Real.exp c) := fun n ↦ by
    have hint : IntegrableOn Real.exp (Set.Icc (c - n) c) volume :=
      Real.continuous_exp.continuousOn.integrableOn_Icc
    have hboch := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ (Real.exp_pos x).le) hint.aestronglyMeasurable
    have heq_int : ∫ x in Set.Icc (c - n) c, Real.exp x = Real.exp c - Real.exp (c - n) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
          Real.continuous_exp.continuousOn.intervalIntegrable]
    have hfin : ∫⁻ x in Set.Icc (c - n) c, ENNReal.ofReal (Real.exp x) ≠ ⊤ := by
      have htop : ∫⁻ _x in Set.Icc (c - n) c, ENNReal.ofReal (Real.exp c) ≠ ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top htop (setLIntegral_mono' measurableSet_Icc fun x hx ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx.2))
    rw [heq_int] at hboch; rw [← ENNReal.ofReal_toReal hfin, ← hboch]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (c - n)])
  have hsup : ∀ x : ℝ, (Set.Iic c).indicator (fun y ↦ ENNReal.ofReal (Real.exp y)) x =
      ⨆ n : ℕ, (Set.Icc (c - n) c).indicator (fun y ↦ ENNReal.ofReal (Real.exp y)) x := fun x ↦ by
    by_cases hx : x ≤ c
    · obtain ⟨n, hn⟩ := exists_nat_ge (c - x)
      have hmem : x ∈ Set.Icc (c - n) c := ⟨by linarith, hx⟩
      rw [Set.indicator_of_mem hx]
      refine le_antisymm (le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])) (iSup_le fun m ↦ ?_)
      by_cases hm : x ∈ Set.Icc (c - m) c
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    · rw [Set.indicator_of_notMem hx, eq_comm, ENNReal.iSup_eq_zero]
      exact fun m ↦ Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (c - m) c ↦ hx hm.2) _
  have hmono : Monotone fun n : ℕ ↦
      (Set.Icc (c - n) c).indicator (fun x ↦ ENNReal.ofReal (Real.exp x)) := fun m n hmn x ↦ by
    by_cases hm : x ∈ Set.Icc (c - m) c
    · have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      have hn : x ∈ Set.Icc (c - n) c := ⟨by linarith [hm.1], hm.2⟩
      simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hn, le_rfl]
    · simp only [Set.indicator_of_notMem hm]; exact bot_le
  have hsup_eq : ((Set.Iic c).indicator fun y ↦ ENNReal.ofReal (Real.exp y)) =
      ⨆ n : ℕ, (Set.Icc (c - n) c).indicator (fun y ↦ ENNReal.ofReal (Real.exp y)) := by
    ext x; simp only [iSup_apply]; exact hsup x
  rw [← lintegral_indicator measurableSet_Iic, hsup_eq]
  simp_rw [iSup_apply]
  rw [lintegral_iSup (f := fun (n : ℕ) (x : ℝ) ↦
      (Set.Icc (c - n) c).indicator (fun y ↦ ENNReal.ofReal (Real.exp y)) x)
    (fun n ↦ (ENNReal.measurable_ofReal.comp Real.measurable_exp).indicator measurableSet_Icc)
    hmono]
  exact iSup_le fun n ↦ by rw [lintegral_indicator measurableSet_Icc]; exact h1 n

private noncomputable def limTerm₁ (t : Fin 2 → ℝ) (ω : SpikeOmega) : ℝ≥0∞ :=
  ∫⁻ u₁ in Set.Iic (t 0), ENNReal.ofReal (Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1))

private noncomputable def limTerm₃ (t : Fin 2 → ℝ) (ω : SpikeOmega) : ℝ≥0∞ :=
  ∫⁻ p in Set.Iic (t 0) ×ˢ Set.Iic (t 1),
    ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2)

private noncomputable def spikeImproperLimit (y : PosOrthant 2) (ω : SpikeOmega) : ℝ :=
  (limTerm₁ (logPos y) ω).toReal - (limTerm₃ (logPos y) ω).toReal

private theorem measurable_setLIntegral_H₁ (A : Set ℝ) (b₁ : ℝ) :
    Measurable fun ω : SpikeOmega ↦
      ∫⁻ u₁ in A, ENNReal.ofReal (Real.exp (u₁ + b₁) * spikeDensity ω u₁ b₁) :=
  (ENNReal.measurable_ofReal.comp <|
    ((Real.continuous_exp.comp (continuous_id.add continuous_const)).measurable.comp
      measurable_snd).mul <| measurable_spikeDensity_uncurry.comp <|
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)).lintegral_prod_right'

private theorem measurable_setLIntegral_H₃ (S : Set (ℝ × ℝ)) :
    Measurable fun ω : SpikeOmega ↦ ∫⁻ p in S, ENNReal.ofReal (Real.exp (p.1 +
      p.2) * spikeDensity ω p.1 p.2) :=
  (ENNReal.measurable_ofReal.comp <|
    ((Real.continuous_exp.comp (continuous_fst.add continuous_snd)).measurable.comp
      measurable_snd).mul measurable_spikeDensity_uncurry).lintegral_prod_right'

private theorem lintegral_limTerm₁_set_le (A : Set ℝ) (hA : MeasurableSet A) (b₁ : ℝ) :
    ∫⁻ ω, (∫⁻ u₁ in A, ENNReal.ofReal (Real.exp (u₁ + b₁) * spikeDensity ω u₁ b₁))
        ∂spikeProbMeasure ≤
      2 * ENNReal.ofReal (Real.exp b₁) * ∫⁻ u₁ in A, ENNReal.ofReal (Real.exp u₁) := by
  have hm : Measurable fun p : SpikeOmega × ℝ ↦ ENNReal.ofReal (Real.exp (p.2 +
    b₁) * spikeDensity p.1 p.2 b₁) :=
    ENNReal.measurable_ofReal.comp <| ((Real.continuous_exp.comp (continuous_id.add
      continuous_const)).measurable.comp measurable_snd).mul <|
        measurable_spikeDensity_uncurry.comp <|
          measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    ∫⁻ u₁ in A, ∫⁻ ω, ENNReal.ofReal (Real.exp (u₁ + b₁) * spikeDensity ω u₁ b₁)
          ∂spikeProbMeasure =
        ∫⁻ u₁ in A, ENNReal.ofReal (Real.exp (u₁ + b₁)) *
          ∫⁻ ω, ENNReal.ofReal (spikeDensity ω u₁ b₁) ∂spikeProbMeasure := by
      refine setLIntegral_congr_fun hA fun u₁ _ ↦ ?_
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp <| measurable_spikeDensity_uncurry.comp <|
          measurable_id.prodMk (measurable_const.prodMk measurable_const))
    _ ≤ ∫⁻ u₁ in A, ENNReal.ofReal (Real.exp (u₁ + b₁)) * 2 :=
      setLIntegral_mono' hA fun u₁ _ ↦ mul_le_mul' le_rfl (lintegral_spikeDensity_le_two u₁ b₁)
    _ = 2 * ENNReal.ofReal (Real.exp b₁) * ∫⁻ u₁ in A, ENNReal.ofReal (Real.exp u₁) := by
      simp_rw [show ∀ u₁, ENNReal.ofReal (Real.exp (u₁ + b₁)) * 2 =
          (2 * ENNReal.ofReal (Real.exp b₁)) * ENNReal.ofReal (Real.exp u₁) from fun u₁ ↦ by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring]
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp Real.measurable_exp)

private theorem lintegral_limTerm₃_set_le (A B : Set ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ ω, (∫⁻ p in A ×ˢ B, ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2))
        ∂spikeProbMeasure ≤
      2 * (∫⁻ u₁ in A, ENNReal.ofReal (Real.exp u₁)) *
        (∫⁻ u₂ in B, ENNReal.ofReal (Real.exp u₂)) := by
  have hm : Measurable fun q : SpikeOmega × (ℝ × ℝ) ↦
      ENNReal.ofReal (Real.exp (q.2.1 + q.2.2) * spikeDensity q.1 q.2.1 q.2.2) :=
    ENNReal.measurable_ofReal.comp <| ((Real.continuous_exp.comp
      (continuous_fst.add continuous_snd)).measurable.comp measurable_snd).mul
        measurable_spikeDensity_uncurry
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    ∫⁻ p in A ×ˢ B, ∫⁻ ω, ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2)
          ∂spikeProbMeasure =
        ∫⁻ p in A ×ˢ B, ENNReal.ofReal (Real.exp (p.1 + p.2)) *
          ∫⁻ ω, ENNReal.ofReal (spikeDensity ω p.1 p.2) ∂spikeProbMeasure := by
      refine setLIntegral_congr_fun (hA.prod hB) fun p _ ↦ ?_
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp <| measurable_spikeDensity_uncurry.comp <|
          measurable_id.prodMk (measurable_const.prodMk measurable_const))
    _ ≤ ∫⁻ p in A ×ˢ B, ENNReal.ofReal (Real.exp (p.1 + p.2)) * 2 :=
      setLIntegral_mono' (hA.prod hB) fun p _ ↦
        mul_le_mul' le_rfl (lintegral_spikeDensity_le_two p.1 p.2)
    _ = 2 * ∫⁻ p in A ×ˢ B, ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp p.2) := by
      simp_rw [show ∀ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (p.1 + p.2)) * 2 =
          2 * (ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp p.2)) from fun p ↦ by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring]
      exact lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd)))
    _ = 2 * (∫⁻ u₁ in A, ENNReal.ofReal (Real.exp u₁)) *
          (∫⁻ u₂ in B, ENNReal.ofReal (Real.exp u₂)) := by
      have hm_prod : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp p.2) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd))
      rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hm_prod.aemeasurable]
      have hmul : ∀ u₁ : ℝ, ∫⁻ u₂ in B, ENNReal.ofReal (Real.exp u₁) *
            ENNReal.ofReal (Real.exp u₂) =
          ENNReal.ofReal (Real.exp u₁) * ∫⁻ u₂ in B, ENNReal.ofReal (Real.exp u₂) := fun u₁ ↦
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp Real.measurable_exp)
      dsimp only
      simp_rw [hmul]
      have hmul₁ : ∫⁻ x in A, ENNReal.ofReal (Real.exp x) *
            ∫⁻ u₂ in B, ENNReal.ofReal (Real.exp u₂) =
          (∫⁻ x in A, ENNReal.ofReal (Real.exp x)) *
            ∫⁻ u₂ in B, ENNReal.ofReal (Real.exp u₂) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp Real.measurable_exp)
      rw [hmul₁, mul_assoc]

private theorem lintegral_limTerm₁_Iic_le (a b : ℝ) :
    ∫⁻ ω, (∫⁻ u₁ in Set.Iic a, ENNReal.ofReal (Real.exp (u₁ + b) * spikeDensity ω u₁ b))
        ∂spikeProbMeasure ≤
      2 * ENNReal.ofReal (Real.exp (a + b)) := by
  refine (lintegral_limTerm₁_set_le (Set.Iic a) measurableSet_Iic b).trans ?_
  calc
    2 * ENNReal.ofReal (Real.exp b) * ∫⁻ u₁ in Set.Iic a, ENNReal.ofReal (Real.exp u₁) ≤
        2 * ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp a) :=
      mul_le_mul' le_rfl (lintegral_Iic_exp_le a)
    _ = 2 * ENNReal.ofReal (Real.exp (a + b)) := by
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm b a]

private theorem lintegral_limTerm₃_Iic_le (a b : ℝ) :
    ∫⁻ ω, (∫⁻ p in Set.Iic a ×ˢ Set.Iic b,
          ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2))
        ∂spikeProbMeasure ≤ 2 * ENNReal.ofReal (Real.exp (a + b)) := by
  refine (lintegral_limTerm₃_set_le (Set.Iic a) (Set.Iic b)
    measurableSet_Iic measurableSet_Iic).trans ?_
  calc
    2 * (∫⁻ u₁ in Set.Iic a, ENNReal.ofReal (Real.exp u₁)) *
        (∫⁻ u₂ in Set.Iic b, ENNReal.ofReal (Real.exp u₂)) ≤
        2 * ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) :=
      mul_le_mul' (mul_le_mul' le_rfl (lintegral_Iic_exp_le a)) (lintegral_Iic_exp_le b)
    _ = 2 * ENNReal.ofReal (Real.exp (a + b)) := by
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

private theorem ae_limTerm₁_lt_top (t : Fin 2 → ℝ) :
    ∀ᵐ ω ∂spikeProbMeasure, limTerm₁ t ω < ⊤ :=
  ae_lt_top (measurable_setLIntegral_H₁ _ _) ((lintegral_limTerm₁_Iic_le (t 0) (t 1)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)).ne

private theorem ae_limTerm₃_lt_top (t : Fin 2 → ℝ) :
    ∀ᵐ ω ∂spikeProbMeasure, limTerm₃ t ω < ⊤ :=
  ae_lt_top (measurable_setLIntegral_H₃ _) ((lintegral_limTerm₃_Iic_le (t 0) (t 1)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)).ne

private theorem tendsto_ofReal_exp_neg_atTop (c : ℝ) :
    Tendsto (fun s : ℝ ↦ 2 * ENNReal.ofReal (Real.exp (-s + c))) atTop (nhds 0) := by
  have hexp : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s + c))) atTop (nhds 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds))
  simpa using ENNReal.Tendsto.const_mul hexp (Or.inr (by norm_num))

private theorem tendsto_measure_norm_le_zero {A : ℝ → SpikeOmega → ℝ} {Z : SpikeOmega → ℝ}
    {R : ℝ → SpikeOmega → ℝ≥0∞} {B : ℝ → ℝ≥0∞}
    (hae : ∀ᶠ s in atTop, (fun ω ↦ ‖A s ω - Z ω‖) ≤ᵐ[spikeProbMeasure] fun ω ↦ (R s ω).toReal)
    (hmR : ∀ᶠ s in atTop, Measurable (R s))
    (hint : ∀ᶠ s in atTop, ∫⁻ ω, R s ω ∂spikeProbMeasure ≤ B s)
    (hB : Tendsto B atTop (nhds 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s ↦ spikeProbMeasure {ω | δ ≤ ‖A s ω - Z ω‖}) atTop (nhds 0) := by
  have hbd : ∀ᶠ s in atTop,
      spikeProbMeasure {ω | δ ≤ ‖A s ω - Z ω‖} ≤ B s / ENNReal.ofReal δ := by
    filter_upwards [hae, hmR, hint] with s hs_ae hs_m hs_int
    have hmeas_le : spikeProbMeasure {ω | δ ≤ ‖A s ω - Z ω‖} ≤
        spikeProbMeasure {ω | ENNReal.ofReal δ ≤ R s ω} := by
      refine measure_mono_ae ?_; filter_upwards [hs_ae] with ω hω hnorm
      by_cases htop : R s ω = ⊤
      · rw [htop]; exact le_top
      · rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal (hnorm.trans hω)
    have hmarkov : spikeProbMeasure {ω | ENNReal.ofReal δ ≤ R s ω} ≤
        (∫⁻ ω, R s ω ∂spikeProbMeasure) / ENNReal.ofReal δ :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδ).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by
          rw [mul_comm]; exact mul_meas_ge_le_lintegral₀ (μ :=
            spikeProbMeasure) hs_m.aemeasurable _)
    exact hmeas_le.trans (hmarkov.trans (ENNReal.div_le_div_right hs_int _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.div_const hB (Or.inr (ENNReal.ofReal_pos.mpr hδ).ne'))
    (Eventually.of_forall fun _ ↦ bot_le) hbd

private theorem isImproperExpRSIntegral_spikeImproperLimit :
    IsImproperExpRSIntegral (fun _ : Fin 2 ↦ (1 : ℝ)) spikeNoise spikeImproperLimit
      spikeProbMeasure := by
  rw [isImproperExpRSIntegral_def]
  refine ⟨fun y ↦ ((measurable_setLIntegral_H₁ _ _).ennreal_toReal.sub
      (measurable_setLIntegral_H₃ _).ennreal_toReal).aemeasurable, fun t ↦ ?_⟩
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  let T₁ : ℝ → SpikeOmega → ℝ :=
    fun s ω ↦ ∫ u₁ in (-s)..t 0, Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1)
  let T₂ : ℝ → SpikeOmega → ℝ :=
    fun s ω ↦ ∫ u₁ in (-s)..t 0, Real.exp (u₁ - s) * spikeDensity ω u₁ (-s)
  let T₃ : ℝ → SpikeOmega → ℝ := fun s ω ↦
    ∫ u₁ in (-s)..t 0, ∫ u₂ in (-s)..t 1, Real.exp (u₁ + u₂) * spikeDensity ω u₁ u₂
  let R₁ : ℝ → SpikeOmega → ℝ≥0∞ := fun s ω ↦
    ∫⁻ u₁ in Set.Iic (-s), ENNReal.ofReal (Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1))
  let R₃ : ℝ → SpikeOmega → ℝ≥0∞ := fun s ω ↦
    (∫⁻ p in Set.Iic (-s) ×ˢ Set.Iic (t 1),
      ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2)) +
      (∫⁻ p in Set.Iic (t 0) ×ˢ Set.Iic (-s),
        ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2))
  have hε3 : 0 < ε / 3 := by positivity
  have h1_ae : ∀ᶠ s in atTop, (fun ω ↦ ‖T₁ s ω - (limTerm₁ t ω).toReal‖) ≤ᵐ[spikeProbMeasure]
      fun ω ↦ (R₁ s ω).toReal := by
    filter_upwards [eventually_ge_atTop (-t 0)] with s hs
    have hs0 : -s ≤ t 0 := by linarith
    filter_upwards [ae_limTerm₁_lt_top t] with ω hfin
    have hsplit : Set.Iic (t 0) = Set.Iic (-s) ∪ Set.Ioc (-s) (t 0) := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hx ↦ (le_or_gt x (-s)).elim Or.inl fun h ↦ Or.inr ⟨h, hx⟩,
        fun h ↦ h.elim (fun h ↦ h.trans hs0) (fun h ↦ h.2)⟩
    have hlim_sum : limTerm₁ t ω = R₁ s ω +
        ∫⁻ u₁ in Set.Ioc (-s) (t 0),
          ENNReal.ofReal (Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1)) := by
      dsimp only [limTerm₁, R₁]
      rw [hsplit, lintegral_union measurableSet_Ioc
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1)]
    have hT₁_eq : T₁ s ω = (∫⁻ u₁ in Set.Ioc (-s) (t 0),
        ENNReal.ofReal (Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1))).toReal := by
      dsimp only [T₁]; rw [intervalIntegral.integral_of_le hs0]
      exact integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun u₁ ↦
          mul_nonneg (Real.exp_pos _).le (spikeDensity_nonneg ω u₁ (t 1)))
        ((Real.continuous_exp.comp (continuous_id.add continuous_const)).mul
          ((continuous_spikeDensity ω).comp
            (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    rw [hlim_sum, ENNReal.toReal_add
        (ne_top_of_le_ne_top hfin.ne (by rw [hlim_sum]; exact le_self_add))
        (ne_top_of_le_ne_top hfin.ne (by rw [hlim_sum]; exact le_add_self)), ← hT₁_eq,
      Real.norm_eq_abs, show T₁ s ω - ((R₁ s ω).toReal + T₁ s ω) = -(R₁ s ω).toReal by ring,
      abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1_tend := tendsto_measure_norm_le_zero h1_ae
    (Eventually.of_forall fun _ ↦ measurable_setLIntegral_H₁ _ _)
    (Eventually.of_forall fun s ↦ lintegral_limTerm₁_Iic_le (-s) (t 1))
    (tendsto_ofReal_exp_neg_atTop (t 1)) hε3
  let I₂ : ℝ → SpikeOmega → ℝ≥0∞ := fun s ω ↦
    ∫⁻ u₁ in Set.Ioc (-s) (t 0), ENNReal.ofReal (Real.exp (u₁ - s) * spikeDensity ω u₁ (-s))
  have h2_ae : ∀ᶠ s in atTop, (fun ω ↦ ‖T₂ s ω - 0‖) ≤ᵐ[spikeProbMeasure]
      fun ω ↦ (I₂ s ω).toReal := by
    filter_upwards [eventually_ge_atTop (-t 0)] with s hs
    have hs0 : -s ≤ t 0 := by linarith
    refine Eventually.of_forall fun ω ↦ ?_
    have hT₂ : T₂ s ω = (I₂ s ω).toReal := by
      dsimp only [T₂, I₂]; rw [intervalIntegral.integral_of_le hs0]
      exact integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun u₁ ↦
          mul_nonneg (Real.exp_pos _).le (spikeDensity_nonneg ω u₁ (-s)))
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
          ((continuous_spikeDensity ω).comp
            (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    change ‖T₂ s ω - 0‖ ≤ (I₂ s ω).toReal
    rw [sub_zero, hT₂, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have h2_int : ∀ᶠ s in atTop,
      ∫⁻ ω, I₂ s ω ∂spikeProbMeasure ≤ 2 * ENNReal.ofReal (Real.exp (-s + t 0)) := by
    refine Eventually.of_forall fun s ↦ ?_
    have hle1 : ∫⁻ ω, I₂ s ω ∂spikeProbMeasure ≤ 2 * ENNReal.ofReal (Real.exp (-s)) *
        ∫⁻ u₁ in Set.Ioc (-s) (t 0), ENNReal.ofReal (Real.exp u₁) := by
      simpa [I₂, sub_eq_add_neg] using
        lintegral_limTerm₁_set_le (Set.Ioc (-s) (t 0)) measurableSet_Ioc (-s)
    calc
      ∫⁻ ω, I₂ s ω ∂spikeProbMeasure ≤ 2 * ENNReal.ofReal (Real.exp (-s)) *
          ∫⁻ u₁ in Set.Ioc (-s) (t 0), ENNReal.ofReal (Real.exp u₁) := hle1
      _ ≤ 2 * ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (Real.exp (t 0)) :=
        mul_le_mul' le_rfl ((MeasureTheory.lintegral_mono_set Set.Ioc_subset_Iic_self).trans
          (lintegral_Iic_exp_le (t 0)))
      _ = 2 * ENNReal.ofReal (Real.exp (-s + t 0)) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h2_tend : Tendsto (fun s ↦ spikeProbMeasure {ω | ε / 3 ≤ ‖T₂ s ω‖}) atTop (nhds 0) := by
    simpa using tendsto_measure_norm_le_zero h2_ae
      (Eventually.of_forall fun s ↦ measurable_setLIntegral_H₁ _ _)
      h2_int (tendsto_ofReal_exp_neg_atTop (t 0)) hε3
  have h3_ae : ∀ᶠ s in atTop, (fun ω ↦ ‖T₃ s ω - (limTerm₃ t ω).toReal‖) ≤ᵐ[spikeProbMeasure]
      fun ω ↦ (R₃ s ω).toReal := by
    filter_upwards [(eventually_ge_atTop (-t 0)).and (eventually_ge_atTop (-t 1))] with s ⟨hs0',
      hs1'⟩
    have hs0 : -s ≤ t 0 := by linarith
    have hs1 : -s ≤ t 1 := by linarith
    filter_upwards [ae_limTerm₃_lt_top t] with ω hfin
    let B : Set (ℝ × ℝ) := Set.Iic (t 0) ×ˢ Set.Iic (t 1)
    let S : Set (ℝ × ℝ) := Set.Ioc (-s) (t 0) ×ˢ Set.Ioc (-s) (t 1)
    have hB_eq : B = S ∪ (B \ S) :=
      (Set.union_sdiff_cancel (Set.prod_mono Set.Ioc_subset_Iic_self Set.Ioc_subset_Iic_self)).symm
    let f : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2)
    have hlim_sum : limTerm₃ t ω = (∫⁻ p in S, f p) + ∫⁻ p in B \ S, f p := by
      change ∫⁻ p in B, f p = _
      conv_lhs => rw [hB_eq, lintegral_union ((measurableSet_Iic.prod measurableSet_Iic).diff
        (measurableSet_Ioc.prod measurableSet_Ioc)) disjoint_sdiff_self_right]
    have hdiff_sub : B \ S ⊆ (Set.Iic (-s) ×ˢ Set.Iic (t 1)) ∪ (Set.Iic (t 0) ×ˢ Set.Iic (-s)) := by
      intro p ⟨hpB, hpS⟩
      simp only [B, S, Set.mem_prod, Set.mem_Iic, Set.mem_Ioc, not_and_or, not_lt] at hpB hpS
      rcases hpS with (h1 | h1) | (h2 | h2)
      · exact Or.inl ⟨h1, hpB.2⟩
      · exact absurd hpB.1 h1
      · exact Or.inr ⟨hpB.1, h2⟩
      · exact absurd hpB.2 h2
    have hT₃_eq : T₃ s ω = (∫⁻ p in S, f p).toReal := by
      dsimp only [T₃]
      rw [intervalIntegral.integral_of_le hs0, setIntegral_congr_fun measurableSet_Ioc
        fun u₁ _ ↦ intervalIntegral.integral_of_le hs1]
      have hcont_F : Continuous fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2 :=
        (Real.continuous_exp.comp (continuous_fst.add continuous_snd)).mul
          (continuous_spikeDensity ω)
      have hint_S : IntegrableOn
          (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2) * spikeDensity ω p.1 p.2) S :=
        (hcont_F.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [Measure.volume_eq_prod] at hint_S
      rw [← MeasureTheory.setIntegral_prod _ hint_S, ← Measure.volume_eq_prod]
      exact integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun p ↦
          mul_nonneg (Real.exp_pos _).le (spikeDensity_nonneg ω p.1 p.2))
        hcont_F.aestronglyMeasurable
    have hR₃_ne : R₃ s ω < ⊤ := (add_le_add
      (MeasureTheory.lintegral_mono_set (Set.prod_mono (Set.Iic_subset_Iic.mpr hs0) Subset.rfl))
      (MeasureTheory.lintegral_mono_set (Set.prod_mono Subset.rfl
        (Set.Iic_subset_Iic.mpr hs1)))).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩)
    rw [hlim_sum, ENNReal.toReal_add
        (ne_top_of_le_ne_top hfin.ne (by rw [hlim_sum]; exact le_self_add))
        (ne_top_of_le_ne_top hfin.ne (by rw [hlim_sum]; exact le_add_self)), ← hT₃_eq,
      Real.norm_eq_abs, show T₃ s ω - (T₃ s ω + (∫⁻ p in B \ S, f p).toReal) =
        -(∫⁻ p in B \ S, f p).toReal by ring, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hR₃_ne.ne
      ((MeasureTheory.lintegral_mono_set hdiff_sub).trans (lintegral_union_le f _ _))
  let B₃ : ℝ → ℝ≥0∞ := fun s ↦
    2 * ENNReal.ofReal (Real.exp (-s + t 1)) + 2 * ENNReal.ofReal (Real.exp (-s + t 0))
  have h3_int : ∀ᶠ s in atTop, ∫⁻ ω, R₃ s ω ∂spikeProbMeasure ≤ B₃ s := by
    refine Eventually.of_forall fun s ↦ ?_; dsimp only [R₃, B₃]
    rw [lintegral_add_left (measurable_setLIntegral_H₃ _)]
    exact add_le_add (lintegral_limTerm₃_Iic_le (-s) (t 1))
      (by simpa [add_comm (t 0) (-s)] using lintegral_limTerm₃_Iic_le (t 0) (-s))
  have hB₃ : Tendsto B₃ atTop (nhds 0) := by
    simpa [B₃] using (tendsto_ofReal_exp_neg_atTop (t 1)).add (tendsto_ofReal_exp_neg_atTop (t 0))
  have h3_tend := tendsto_measure_norm_le_zero h3_ae
    (Eventually.of_forall fun _ ↦ (measurable_setLIntegral_H₃ _).add (measurable_setLIntegral_H₃ _))
    h3_int hB₃ hε3
  have hsum_tend : Tendsto (fun s : ℝ ↦
      spikeProbMeasure {ω | ε / 3 ≤ ‖T₁ s ω - (limTerm₁ t ω).toReal‖} +
      spikeProbMeasure {ω | ε / 3 ≤ ‖T₂ s ω‖} +
      spikeProbMeasure {ω | ε / 3 ≤ ‖T₃ s ω - (limTerm₃ t ω).toReal‖}) atTop (nhds 0) := by
    simpa using (h1_tend.add h2_tend).add h3_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [(eventually_ge_atTop (-t 0)).and (eventually_ge_atTop (-t 1))] with s ⟨hs0', hs1'⟩
  have hsub : {ω : SpikeOmega | ε ≤ ‖expRSApprox (fun _ ↦ 1) spikeNoise s t ω -
      spikeImproperLimit (expPos t) ω‖} ⊆
      {ω | ε / 3 ≤ ‖T₁ s ω - (limTerm₁ t ω).toReal‖} ∪ {ω | ε / 3 ≤ ‖T₂ s ω‖} ∪
      {ω | ε / 3 ≤ ‖T₃ s ω - (limTerm₃ t ω).toReal‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, spikeImproperLimit, logPos_expPos,
      expRSApprox_spikeNoise_eq (by linarith : -s ≤ t 0) (by linarith : -s ≤ t 1) ω] at hω ⊢
    change ε ≤ ‖(T₁ s ω - T₂ s ω - T₃ s ω) - ((limTerm₁ t ω).toReal - (limTerm₃ t ω).toReal)‖
      at hω
    have h1 := abs_add_le (T₁ s ω - (limTerm₁ t ω).toReal) (-T₂ s ω)
    have h2 := abs_add_le ((T₁ s ω - (limTerm₁ t ω).toReal) + -T₂ s ω)
      ((limTerm₃ t ω).toReal - T₃ s ω)
    have hEq : (T₁ s ω - (limTerm₁ t ω).toReal) + -T₂ s ω + ((limTerm₃ t ω).toReal - T₃ s ω) =
        (T₁ s ω - T₂ s ω - T₃ s ω) - ((limTerm₁ t ω).toReal - (limTerm₃ t ω).toReal) := by ring
    rw [abs_neg] at h1; rw [abs_sub_comm (limTerm₃ t ω).toReal (T₃ s ω), hEq] at h2
    by_contra! hlt
    simp only [Real.norm_eq_abs] at hω hlt
    linarith [hlt.1.1, hlt.1.2, hlt.2]
  calc
    spikeProbMeasure {ω : SpikeOmega | ε ≤ ‖expRSApprox (fun _ ↦ 1) spikeNoise s t ω -
        spikeImproperLimit (expPos t) ω‖} ≤
        spikeProbMeasure ({ω | ε / 3 ≤ ‖T₁ s ω - (limTerm₁ t ω).toReal‖} ∪
          {ω | ε / 3 ≤ ‖T₂ s ω‖} ∪ {ω | ε / 3 ≤ ‖T₃ s ω - (limTerm₃ t ω).toReal‖}) :=
      measure_mono hsub
    _ ≤ spikeProbMeasure ({ω | ε / 3 ≤ ‖T₁ s ω - (limTerm₁ t ω).toReal‖} ∪
          {ω | ε / 3 ≤ ‖T₂ s ω‖}) +
        spikeProbMeasure {ω | ε / 3 ≤ ‖T₃ s ω - (limTerm₃ t ω).toReal‖} := measure_union_le _ _
    _ ≤ _ := add_le_add_left (measure_union_le _ _) _

/-- `spikeNoise` belongs to `𝓖_{Θ,0}` for `Θ = (1, 1)` under `spikeProbMeasure`. -/
theorem spikeNoise_memGThetaZero :
    MemGThetaZero (fun _ : Fin 2 ↦ (1 : ℝ)) spikeNoise spikeProbMeasure := by
  rw [memGThetaZero_def, memGTheta_def]
  exact ⟨⟨spikeNoise_hasStationaryIncrements, spikeNoise_hasAEContinuousPaths,
    ⟨spikeImproperLimit, isImproperExpRSIntegral_spikeImproperLimit⟩⟩,
    fun t ht ↦ Eventually.of_forall (spikeNoise_coordSum_zero t ht)⟩

/-! ### Almost-sure explosion and refutations in dimension `N = 2` -/

private def spikeEvent (n : ℕ) : Set SpikeOmega :=
  {ω | 0 < spikeWCoord ω (-n) 0 ∧ spikeWCoord ω (-n) 0 ≤ 1 / (2 * (n : ℝ))}

private theorem spikeProbMeasure_iInter_compl_spikeEvent (m K : ℕ) (hm : 2 ≤ m) :
    spikeProbMeasure (⋂ n ∈ Finset.Ico m K, (spikeEvent n)ᶜ) ≤
      ENNReal.ofReal (Real.exp (-∑ n ∈ Finset.Ico m K, 1 / (2 * (n : ℝ)))) := by
  let s : Finset (ℤ × ℤ) := (Finset.Ico m K).image (fun n : ℕ ↦ (-(n : ℤ), (0 : ℤ)))
  let T : (ℤ × ℤ) → Set (ℝ × ℝ) := fun p ↦
    if p.2 = 0 ∧ p.1 ≤ -2 then
      {vw : ℝ × ℝ | ¬ (0 < vw.2 ∧ vw.2 ≤ 1 / (2 * ((-p.1 : ℤ) : ℝ)))}
    else Set.univ
  have hT_meas : ∀ p : ℤ × ℤ, MeasurableSet (T p) := fun p ↦ by
    dsimp only [T]; split_ifs
    · exact (measurable_snd measurableSet_Ioc).compl
    · exact MeasurableSet.univ
  have hpre : ⋂ n ∈ Finset.Ico m K, (spikeEvent n)ᶜ =
      Prod.snd ⁻¹' ((s : Set (ℤ × ℤ)).pi T) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_compl_iff, spikeEvent, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index, and_imp, s]
    refine ⟨fun h p n hn hnp ↦ ?_, fun h n hn ↦ ?_⟩
    · subst hnp; have hn2 : (-(n : ℤ)) ≤ -2 := by linarith [hm, (Finset.mem_Ico.mp hn).1]
      dsimp only [T]; rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨rfl, hn2⟩)]
      simpa [spikeWCoord_def] using h n hn
    · have hn2 : (-(n : ℤ)) ≤ -2 := by linarith [hm, (Finset.mem_Ico.mp hn).1]
      have hp := h (-(n : ℤ), 0) n hn rfl; dsimp only [T] at hp
      rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨rfl, hn2⟩)] at hp
      simpa [spikeWCoord_def] using hp
  have hmeas_pi : spikeProbMeasure (Prod.snd ⁻¹' ((s : Set (ℤ × ℤ)).pi T)) =
      spikeMeasure₁ ((s : Set (ℤ × ℤ)).pi T) := by
    rw [← Measure.map_apply measurable_snd (.pi s.countable_toSet fun p _ ↦ hT_meas p),
      spikeProbMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hpre, hmeas_pi, spikeMeasure₁_pi fun p _ ↦ hT_meas p]
  have hinj : Function.Injective (fun n : ℕ ↦ (-(n : ℤ), (0 : ℤ))) := fun a b hab ↦ by
    simp only [Prod.mk.injEq, and_true, neg_inj, Nat.cast_inj] at hab; exact hab
  rw [Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
  have hterm : ∀ n ∈ Finset.Ico m K,
      spikeCoordPairMeasure (T (-(n : ℤ), (0 : ℤ))) =
        ENNReal.ofReal (1 - 1 / (2 * (n : ℝ))) := by
    intro n hn; have hn2 : 2 ≤ n := hm.trans (Finset.mem_Ico.mp hn).1
    have hT_eq : T (-(n : ℤ), (0 : ℤ)) = Set.univ ×ˢ (Set.Ioc (0 : ℝ) (1 / (2 * (n : ℝ))))ᶜ := by
      ext vw; dsimp only [T]
      rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨rfl, by omega⟩)]; simp [Set.mem_Ioc]
    have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
    rw [hT_eq, spikeCoordPairMeasure_def, Measure.prod_prod, measure_univ, one_mul,
      prob_compl_eq_one_sub measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
    have hsub : Set.Ioc (0 : ℝ) (1 / (2 * (n : ℝ))) ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) (1 / (2 * (n : ℝ))) := by
      refine Set.inter_eq_left.mpr fun x hx ↦ ⟨hx.1.le, hx.2.trans_lt ?_⟩
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      rw [one_div_lt (by positivity) zero_lt_one]; linarith
    rw [hsub, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (by positivity)]
  rw [Finset.prod_congr rfl hterm]
  have hnn : ∀ n ∈ Finset.Ico m K, 0 ≤ 1 - 1 / (2 * (n : ℝ)) := fun n hn ↦ by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hm.trans (Finset.mem_Ico.mp hn).1)
    have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  rw [← ENNReal.ofReal_prod_of_nonneg hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ∏ n ∈ Finset.Ico m K, (1 - 1 / (2 * (n : ℝ))) ≤
        ∏ n ∈ Finset.Ico m K, Real.exp (-(1 / (2 * (n : ℝ)))) :=
      Finset.prod_le_prod₀ hnn fun n _ ↦ by linarith [Real.add_one_le_exp (-(1 / (2 * (n : ℝ))))]
    _ = Real.exp (-∑ n ∈ Finset.Ico m K, 1 / (2 * (n : ℝ))) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]

private theorem log_le_sum_Ico_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ ∑ n ∈ Finset.Ico 1 k, (n : ℝ)⁻¹ := by
  have hl := log_add_one_le_harmonic (k - 1)
  have hcast : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.sub_add_cancel hk]
  rw [hcast] at hl
  have hharm : (harmonic (k - 1) : ℝ) = ∑ n ∈ Finset.Ico 1 k, (n : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, show Finset.Icc 1 (k - 1) = Finset.Ico 1 k from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    simp
  linarith

private theorem ae_frequently_spikeEvent :
    ∀ᵐ ω ∂spikeProbMeasure, ∀ m : ℕ, ∃ n ≥ m, ω ∈ spikeEvent n := by
  have hnull_m : ∀ m : ℕ, 2 ≤ m → spikeProbMeasure (⋂ n ≥ m, (spikeEvent n)ᶜ) = 0 := by
    intro m hm
    let C : ℝ := ∑ n ∈ Finset.Ico 1 m, (n : ℝ)⁻¹
    have hsum_tend : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Ico m K, 1 / (2 * (n : ℝ)))
        atTop atTop := by
      have hge : ∀ K : ℕ, m ≤ K →
          (1 / 2 : ℝ) * (Real.log (K : ℝ) - C) ≤ ∑ n ∈ Finset.Ico m K, 1 / (2 * (n : ℝ)) := by
        intro K hK
        rcases eq_or_lt_of_le hK with rfl | hmK
        · simp only [Finset.Ico_self, Finset.sum_empty]
          linarith [log_le_sum_Ico_inv (by omega : 1 ≤ m)]
        · have hlog := log_le_sum_Ico_inv (by omega : 1 ≤ K)
          have hsplit : ∑ n ∈ Finset.Ico 1 K, (n : ℝ)⁻¹ =
              C + ∑ n ∈ Finset.Ico m K, (n : ℝ)⁻¹ :=
            (Finset.sum_Ico_consecutive (fun n ↦ (n : ℝ)⁻¹) (by omega : 1 ≤ m) hK).symm
          have h2 : ∑ n ∈ Finset.Ico m K, 1 / (2 * (n : ℝ)) =
              (1 / 2 : ℝ) * ∑ n ∈ Finset.Ico m K, (n : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
          rw [h2]; linarith
      have hlog_tend : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) * (Real.log (K : ℝ) - C)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro b
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
          ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
            (2 * b + C))
        refine ⟨K₀, fun K hK ↦ ?_⟩
        have hlogK : 2 * b + C ≤ Real.log (K : ℝ) := hK₀ K hK
        linarith
      exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨m, hge⟩) hlog_tend
    have hexp_tend : Tendsto (fun K : ℕ ↦
        ENNReal.ofReal (Real.exp (-∑ n ∈ Finset.Ico m K, 1 / (2 * (n : ℝ))))) atTop (nhds 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_tend))
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hexp_tend ?_) bot_le
    filter_upwards with K
    have hsub : ⋂ n ≥ m, (spikeEvent n)ᶜ ⊆ ⋂ n ∈ Finset.Ico m K, (spikeEvent n)ᶜ := by
      intro ω hω; simp only [Set.mem_iInter] at hω ⊢
      exact fun n hn ↦ hω n (Finset.mem_Ico.mp hn).1
    exact (measure_mono hsub).trans (spikeProbMeasure_iInter_compl_spikeEvent m K hm)
  have hunion : spikeProbMeasure (⋃ m : ℕ, ⋃ (_ : 2 ≤ m), ⋂ n ≥ m, (spikeEvent n)ᶜ) = 0 :=
    measure_iUnion_null fun m ↦ measure_iUnion_null fun hm ↦ hnull_m m hm
  have hae : ∀ᵐ ω ∂spikeProbMeasure,
      ω ∉ ⋃ m : ℕ, ⋃ (_ : 2 ≤ m), ⋂ n ≥ m, (spikeEvent n)ᶜ := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hunion
  filter_upwards [hae] with ω hω m
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, not_exists] at hω
  by_contra! hno
  exact hω (max m 2) (le_max_right m 2) fun n hn ↦ hno n ((le_max_left m 2).trans hn)

private noncomputable def spikeLowerConst : ℝ := Real.exp (-1 / 8) * (81 / 1024)

private theorem spikeLowerConst_pos : 0 < spikeLowerConst := by
  dsimp only [spikeLowerConst]; positivity

private theorem spikeImproperLimit_ge_of_spikeEvent {n : ℕ} (hn : 2 ≤ n) {ω : SpikeOmega}
    (hω : ω ∈ spikeEvent n) {q : ℚ}
    (hq1 : spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4 ≤ (q : ℝ))
    (hq2 : (q : ℝ) ≤ spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4 + 1 / (8 * spikeScale ω (-n) 0 ^ 3))
    (hfin1 : limTerm₁ ![0, (q : ℝ)] ω < ⊤) (hfin3 : limTerm₃ ![0, (2 : ℝ)] ω < ⊤) :
    (q : ℝ) ∈ Set.Icc (0 : ℝ) 2 ∧
      spikeLowerConst * Real.exp n - (limTerm₃ ![0, (2 : ℝ)] ω).toReal ≤
        spikeImproperLimit (expPos ![0, (q : ℝ)]) ω := by
  have hα2 := spikeAlpha₂_mem_Ico ω; have hv := spikeVCoord_mem_Icc ω (-n) 0
  have hM_pos : 0 < spikeScale ω (-n) 0 := by linarith [one_le_spikeScale ω (-n) 0]
  have hM3 : 1 ≤ spikeScale ω (-n) 0 ^ 3 := one_le_pow₀ (one_le_spikeScale ω (-n) 0)
  have hq0 : 0 ≤ (q : ℝ) := by linarith [hα2.1, hv.1]
  have hq_le2 : (q : ℝ) ≤ 2 := by
    have hdiv : 1 / (8 * spikeScale ω (-n) 0 ^ 3) ≤ 1 / 8 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    linarith [hα2.2, hv.2]
  refine ⟨⟨hq0, hq_le2⟩, ?_⟩
  let a : ℝ := -n + spikeAlpha₁ ω - 1 / 8; let b : ℝ := -n + spikeAlpha₁ ω + 1 / 8
  have hα1 := spikeAlpha₁_mem_Ico ω
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hIcc_sub : Set.Icc a b ⊆ Set.Iic 0 :=
    fun _ hu₁ ↦ hu₁.2.trans (by dsimp only [b]; linarith [hα1.2])
  have hM_exp : Real.exp (2 * (n : ℝ)) ≤ spikeScale ω (-n) 0 :=
    exp_le_spikeScale (by omega) hω.1 hω.2
  have hφ2 : (9 / 16 : ℝ) ≤ spikeBumpFactor₂ ω (-n) 0 (q : ℝ) := by
    rw [spikeBumpFactor₂_apply]
    refine spikeBump_ge_of_abs_le (abs_le.mpr ?_)
    have hdiff_nn : 0 ≤ (q : ℝ) - ((0 : ℤ) + spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4) := by
      simp only [Int.cast_zero, zero_add]; linarith
    have hdiff_le : (q : ℝ) - ((0 : ℤ) + spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4) ≤
        1 / (8 * spikeScale ω (-n) 0 ^ 3) := by
      simp only [Int.cast_zero, zero_add]; linarith
    have hprod_le : spikeScale ω (-n) 0 ^ 3 *
        ((q : ℝ) - ((0 : ℤ) + spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4)) ≤ 1 / 8 := by
      have hm_le := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ spikeScale ω (-n) 0 ^ 3)
      have hsimp : spikeScale ω (-n) 0 ^ 3 * (1 / (8 * spikeScale ω (-n) 0 ^ 3)) = 1 / 8 := by
        field_simp [hM_pos.ne']
      linarith
    have hprod_nn : 0 ≤ spikeScale ω (-n) 0 ^ 3 *
        ((q : ℝ) - ((0 : ℤ) + spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4)) :=
      mul_nonneg (by positivity) hdiff_nn
    exact ⟨by linarith, by linarith⟩
  have hcpos := spikeLowerConst_pos
  have hpt : ∀ u₁ ∈ Set.Icc a b, ENNReal.ofReal (4 * spikeLowerConst * Real.exp n) ≤
      ENNReal.ofReal (Real.exp (u₁ + (q : ℝ)) * spikeDensity ω u₁ (q : ℝ)) := by
    intro u₁ hu₁; refine ENNReal.ofReal_le_ofReal ?_
    have hφ1 : (9 / 16 : ℝ) ≤ spikeBump (u₁ - ((-n : ℤ) + spikeAlpha₁ ω)) :=
      spikeBump_ge_of_abs_le <| by
        rw [abs_le]; push_cast; dsimp only [a, b] at hu₁; constructor <;> linarith [hu₁.1, hu₁.2]
    have hexp_u : Real.exp (-1 / 8) * Real.exp (-n) ≤ Real.exp (u₁ + (q : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp only [a] at hu₁; linarith [hu₁.1, hα1.1])
    have hbump_ge : Real.exp (2 * (n : ℝ)) * (81 / 256) ≤
        spikeBumpProd ω (-n) 0 u₁ (q : ℝ) := by
      rw [spikeBumpProd_eq]
      have h1 : Real.exp (2 * (n : ℝ)) * (9 / 16) ≤
          spikeScale ω (-n) 0 * spikeBump (u₁ - ((-n : ℤ) + spikeAlpha₁ ω)) :=
        mul_le_mul hM_exp hφ1 (by norm_num) hM_pos.le
      linarith [mul_le_mul h1 hφ2 (by norm_num) (mul_nonneg hM_pos.le (spikeBump_nonneg _))]
    have hmul := mul_le_mul hexp_u
      (hbump_ge.trans (spikeBumpProd_le_spikeDensity ω (-n) 0 u₁ (q : ℝ)))
      (by positivity) (Real.exp_pos _).le
    have hid : (Real.exp (-1 / 8) * Real.exp (-n)) * (Real.exp (2 * (n : ℝ)) * (81 / 256)) =
        4 * spikeLowerConst * Real.exp n := by
      have hexp_n : Real.exp (-n) * Real.exp (2 * (n : ℝ)) = Real.exp n := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [spikeLowerConst]; linear_combination (81 / 256 * Real.exp (-1 / 8)) * hexp_n
    linarith
  have hlow1 : ENNReal.ofReal (spikeLowerConst * Real.exp n) ≤ limTerm₁ ![0, (q : ℝ)] ω := by
    have hmono := (setLIntegral_mono' (μ := volume) measurableSet_Icc hpt).trans
      (MeasureTheory.lintegral_mono_set hIcc_sub)
    have hval : ∫⁻ _u₁ in Set.Icc a b, ENNReal.ofReal (4 * spikeLowerConst * Real.exp n) =
        ENNReal.ofReal (spikeLowerConst * Real.exp n) := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [a, b]; ring
    rwa [hval] at hmono
  have h1_toReal : spikeLowerConst * Real.exp n ≤ (limTerm₁ ![0, (q : ℝ)] ω).toReal := by
    have h := ENNReal.toReal_mono hfin1.ne hlow1; rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have h3_toReal : (limTerm₃ ![0, (q : ℝ)] ω).toReal ≤ (limTerm₃ ![0, (2 : ℝ)] ω).toReal :=
    ENNReal.toReal_mono hfin3.ne (MeasureTheory.lintegral_mono_set
      (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr hq_le2)))
  dsimp only [spikeImproperLimit]; simp only [logPos_expPos]; linarith

/-- In dimension `N = 2`, `MemGThetaZero Θ G P` (even with `C¹` sample paths for `G`) does NOT
imply `HasContImproperExpRSIntegral Θ G P`: no continuous-path modification agrees with
`spikeImproperLimit` along the `t₁ = 0` boundary axis. -/
theorem not_hasContImproperExpRSIntegral_of_memGThetaZero :
    ¬ HasContImproperExpRSIntegral (fun _ : Fin 2 ↦ (1 : ℝ)) spikeNoise spikeProbMeasure := by
  rw [hasContImproperExpRSIntegral_def]
  rintro ⟨Y, hY, hYcont⟩
  rw [hasAEContinuousPosPaths_def] at hYcont
  have hrat_eq : ∀ q : ℚ, Y (expPos ![0, (q : ℝ)]) =ᵐ[spikeProbMeasure]
      spikeImproperLimit (expPos ![0, (q : ℝ)]) := fun q ↦
    hY.ae_eq isImproperExpRSIntegral_spikeImproperLimit (expPos ![0, (q : ℝ)])
  have hrat_fin : ∀ q : ℚ, ∀ᵐ ω ∂spikeProbMeasure,
      limTerm₁ ![0, (q : ℝ)] ω < ⊤ ∧ limTerm₃ ![0, (q : ℝ)] ω < ⊤ := fun q ↦
    (ae_limTerm₁_lt_top ![0, (q : ℝ)]).and (ae_limTerm₃_lt_top ![0, (q : ℝ)])
  have hae_all : ∀ᵐ ω ∂spikeProbMeasure,
      Continuous (fun y : PosOrthant 2 ↦ Y y ω) ∧
      (∀ q : ℚ, Y (expPos ![0, (q : ℝ)]) ω = spikeImproperLimit (expPos ![0, (q : ℝ)]) ω) ∧
      (∀ q : ℚ, limTerm₁ ![0, (q : ℝ)] ω < ⊤ ∧ limTerm₃ ![0, (q : ℝ)] ω < ⊤) ∧
      limTerm₃ ![0, (2 : ℝ)] ω < ⊤ ∧ (∀ m : ℕ, ∃ n ≥ m, ω ∈ spikeEvent n) :=
    hYcont.2.and <| (MeasureTheory.ae_all_iff.mpr hrat_eq).and <|
      (MeasureTheory.ae_all_iff.mpr hrat_fin).and <|
      (ae_limTerm₃_lt_top ![0, (2 : ℝ)]).and ae_frequently_spikeEvent
  obtain ⟨ω, hcontY, heqY, hfinq, hfin2, hfreq⟩ := hae_all.exists
  have hpath : Continuous fun r : ℝ ↦ Y (expPos ![0, r]) ω := hcontY.comp (continuous_expPos.comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id]))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).bddAbove_image hpath.continuousOn
  have htend : Tendsto (fun m : ℕ ↦
      spikeLowerConst * Real.exp m - (limTerm₃ ![0, (2 : ℝ)] ω).toReal) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      spikeLowerConst_pos).atTop_add tendsto_const_nhds
  obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually_gt_atTop B)
  obtain ⟨n, hnm, hωn⟩ := hfreq (max m 2)
  have hM_pos : 0 < spikeScale ω (-n) 0 := by linarith [one_le_spikeScale ω (-n) 0]
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by
    linarith [show (0 : ℝ) < 1 / (8 * spikeScale ω (-n) 0 ^ 3) by positivity] :
    spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4 <
      spikeAlpha₂ ω + spikeVCoord ω (-n) 0 / 4 + 1 / (8 * spikeScale ω (-n) 0 ^ 3))
  obtain ⟨hq_icc, hlb⟩ := spikeImproperLimit_ge_of_spikeEvent ((le_max_right m 2).trans hnm) hωn
    hq1.le hq2.le (hfinq q).1 hfin2
  have hleB : Y (expPos ![0, (q : ℝ)]) ω ≤ B := hB ⟨(q : ℝ), hq_icc, rfl⟩
  have hmB : B < spikeLowerConst * Real.exp (↑(max m 2) : ℝ) -
      (limTerm₃ ![0, (2 : ℝ)] ω).toReal := hm (max m 2) (le_max_left m 2)
  have hexp_mono : Real.exp (↑(max m 2) : ℝ) ≤ Real.exp n :=
    Real.exp_le_exp.mpr (Nat.cast_le.mpr hnm)
  rw [heqY q] at hleB
  linarith [mul_le_mul_of_nonneg_left hexp_mono spikeLowerConst_pos.le]

/-- Consequently, the canonical representative `mThetaInv Θ spikeNoise spikeProbMeasure` does not
have almost-surely continuous sample paths on `(0, ∞)²`. -/
theorem not_hasAEContinuousPosPaths_mThetaInv_of_memGThetaZero :
    ¬ HasAEContinuousPosPaths
      (mThetaInv (fun _ : Fin 2 ↦ (1 : ℝ)) spikeNoise spikeProbMeasure) spikeProbMeasure := by
  intro hcont; apply not_hasContImproperExpRSIntegral_of_memGThetaZero
  rw [hasContImproperExpRSIntegral_def]
  exact ⟨mThetaInv (fun _ : Fin 2 ↦ (1 : ℝ)) spikeNoise spikeProbMeasure,
    mThetaInv_isImproperExpRSIntegral spikeNoise_memGThetaZero.memGTheta, hcont⟩

/-- Refutation of unqualified `Theorem 4.6` in dimension `N ≥ 2`: `spikeNoise ∈ 𝓖_{Θ,0}` has `C¹`
sample paths yet admits no stationary solution `X` to `SatisfiesLangevin Θ X spikeNoise P`. -/
theorem not_exists_stationary_satisfiesLangevin_of_memGThetaZero :
    ¬ ∃ X : (Fin 2 → ℝ) → SpikeOmega → ℝ, IsStationaryField X spikeProbMeasure ∧
        SatisfiesLangevin (fun _ : Fin 2 ↦ (1 : ℝ)) X spikeNoise spikeProbMeasure := by
  rintro ⟨X, hX_stat, hX_sol⟩
  have hΘ : IsPosParam (fun _ : Fin 2 ↦ (1 : ℝ)) := isPosParam_iff.mpr fun _ ↦ zero_lt_one
  have hX_cont : HasAEContinuousPaths X spikeProbMeasure := by
    rw [satisfiesLangevin_def] at hX_sol; exact hX_sol.1
  apply not_hasContImproperExpRSIntegral_of_memGThetaZero; rw [hasContImproperExpRSIntegral_def]
  exact ⟨lampertiTransform (fun _ : Fin 2 ↦ (1 : ℝ)) X,
    hX_sol.lampertiTransform_isImproperExpRSIntegral hΘ hX_stat, hX_cont.lampertiTransform _⟩

/-- Refutation of unqualified surjectivity in `Theorem 4.3` in dimension `N ≥ 2`: `spikeNoise` is
not equivalent modulo `GThetaZeroEquiv` to `mTheta Θ Y` for any path-continuous `Θ`-self-similar
field `Y`. -/
theorem not_exists_mTheta_gThetaZeroEquiv_of_memGThetaZero :
    ¬ ∃ Y : PosOrthant 2 → SpikeOmega → ℝ,
      IsSelfSimilarField (fun _ : Fin 2 ↦ (1 : ℝ)) Y spikeProbMeasure ∧
        HasAEContinuousPosPaths Y spikeProbMeasure ∧
        GThetaZeroEquiv spikeNoise (mTheta (fun _ : Fin 2 ↦ (1 : ℝ)) Y) spikeProbMeasure := by
  rintro ⟨Y, hY_ss, hY_cont, heq⟩
  have hΘ : IsPosParam (fun _ : Fin 2 ↦ (1 : ℝ)) := isPosParam_iff.mpr fun _ ↦ zero_lt_one
  exact not_hasContImproperExpRSIntegral_of_memGThetaZero
    ((mTheta_hasContImproperExpRSIntegral hΘ hY_ss hY_cont).of_gThetaZeroEquiv
      (mTheta_hasAEContinuousPaths _ hY_cont) heq.symm)

/-- Refutation of unqualified surjectivity in `Corollary 4.4` in dimension `N ≥ 2`: `spikeNoise`
is not `GThetaZeroEquiv` to `mTheta Θ (lampertiTransform Θ X)` for any path-continuous stationary
field `X`. -/
theorem not_exists_stationary_mTheta_gThetaZeroEquiv_of_memGThetaZero :
    ¬ ∃ X : (Fin 2 → ℝ) → SpikeOmega → ℝ,
      IsStationaryField X spikeProbMeasure ∧ HasAEContinuousPaths X spikeProbMeasure ∧
        GThetaZeroEquiv spikeNoise
          (mTheta (fun _ : Fin 2 ↦ (1 : ℝ)) (lampertiTransform (fun _ : Fin 2 ↦ (1 : ℝ)) X))
          spikeProbMeasure := by
  rintro ⟨X, hX_stat, hX_cont, heq⟩
  exact not_exists_mTheta_gThetaZeroEquiv_of_memGThetaZero
    ⟨lampertiTransform (fun _ : Fin 2 ↦ (1 : ℝ)) X,
      hX_stat.lampertiTransform _, hX_cont.lampertiTransform _, heq⟩

/-- Existential summary witness in dimension `N = 2` with `Θ = (1, 1)` exhibiting a probability
space `(Ω, P)` and a `C¹`-path field `G ∈ 𝓖_{Θ,0}` simultaneously violating path continuity of
`𝓜_Θ⁻¹ G`, existence of a stationary Langevin solution, and membership in the `GThetaZeroEquiv`
image of `𝓜_Θ` and `𝓜_Θ ∘ 𝓛_Θ`. -/
theorem exists_memGThetaZero_counterexamples_dimTwo :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ G : (Fin 2 → ℝ) → Ω → ℝ, (∀ ω, ContDiff ℝ 1 (fun t : Fin 2 → ℝ ↦ G t ω)) ∧
        MemGThetaZero (fun _ : Fin 2 ↦ (1 : ℝ)) G P ∧
        ¬ HasContImproperExpRSIntegral (fun _ : Fin 2 ↦ (1 : ℝ)) G P ∧
        ¬ HasAEContinuousPosPaths (mThetaInv (fun _ : Fin 2 ↦ (1 : ℝ)) G P) P ∧
        (¬ ∃ X : (Fin 2 → ℝ) → Ω → ℝ,
          IsStationaryField X P ∧ SatisfiesLangevin (fun _ : Fin 2 ↦ (1 : ℝ)) X G P) ∧
        (¬ ∃ Y : PosOrthant 2 → Ω → ℝ, IsSelfSimilarField (fun _ : Fin 2 ↦ (1 : ℝ)) Y P ∧
            HasAEContinuousPosPaths Y P ∧
            GThetaZeroEquiv G (mTheta (fun _ : Fin 2 ↦ (1 : ℝ)) Y) P) ∧
        (¬ ∃ X : (Fin 2 → ℝ) → Ω → ℝ,
          IsStationaryField X P ∧ HasAEContinuousPaths X P ∧
            GThetaZeroEquiv G
              (mTheta (fun _ : Fin 2 ↦ (1 : ℝ))
                (lampertiTransform (fun _ : Fin 2 ↦ (1 : ℝ)) X)) P) :=
  ⟨SpikeOmega, inferInstance, spikeProbMeasure, instIsProbabilityMeasure_spikeProbMeasure,
    spikeNoise, spikeNoise_contDiff, spikeNoise_memGThetaZero,
    not_hasContImproperExpRSIntegral_of_memGThetaZero,
    not_hasAEContinuousPosPaths_mThetaInv_of_memGThetaZero,
    not_exists_stationary_satisfiesLangevin_of_memGThetaZero,
    not_exists_mTheta_gThetaZeroEquiv_of_memGThetaZero,
    not_exists_stationary_mTheta_gThetaZeroEquiv_of_memGThetaZero⟩

end GThetaContinuityErrata

end Papers.arxiv_2511_11110

end
