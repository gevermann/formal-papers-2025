module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.OnlineDPP
public import Papers.arxiv_2510_17551.ValueRegularity
public import Papers.arxiv_2510_17551.CappedValueDPP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bicriteria Continuity, Risk Repair Regularity, and Compact-Box Discretisation Constants

Continuation of Appendix A.3 (`rem:cap-repair`, `main.tex:2556–2561`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `capRiskC1`, `capRiskC2`, `capRisk_consts_nonneg`: explicit depth and tissue-pressure risk
  perturbation coefficients derived from `lem:flow` and `lem:ell` (`rem:cap-repair`).
* `exists_upward_bicriteria_onlineControl`, `exists_regime_bicriteria_onlineControl`,
  `cappedOnlineValue_bicriteria_le_ge_zExit`, `cappedOnlineValue_bicriteria_le_lt_zExit`:
  trajectory comparison and bicriteria continuity of `W(z, P, r)` without risk repair
  (`rem:cap-repair`).
* `HasLocalRiskRepair`, `cappedOnlineValue_lipschitz_of_riskRepair`: local risk repair error-bound
  condition and joint Lipschitz regularity of `(W(z, P, r)).toReal` within each kinematic regime
  (`rem:cap-repair`).
* `boxAprioriStopConst`, `boxAprioriDwellConst`, `boxApriori_constants_nonneg`: explicit compact-box
  discretisation sensitivity constants controlled by `L_ℓ`, `L_Ψ`, `C_∞`, `ℓ̄`, and `T_hor`
  (`main.tex:2561`).

## Source correspondence

* `main.tex`: Appendix A.3, lines 2556–2561 (`rem:cap-repair`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

private lemma rr_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-! ## Bicriteria Continuity and Risk Repair Regularity (`rem:cap-repair`, `main.tex:2561`) -/

/-- Depth risk-perturbation coefficient `C_{R,1}` derived from `lem:flow` and `lem:ell`
(`rem:cap-repair`). -/
noncomputable def capRiskC1 (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) (tHor : ℝ) : ℝ :=
  lEll m 1 pBd Lphi * (1 + cInfty m) * tHor +
    ellBarOnBox m 1 pBd / m.zDotMax +
    Lpsi * (cInfty m + fMax m pBd / m.zDotMax)

/-- Tissue-pressure risk-perturbation coefficient `C_{R,2} = L_ℓ(1) / k_min + L_Ψ`
(`rem:cap-repair`). -/
noncomputable def capRiskC2 (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) : ℝ :=
  lEll m 1 pBd Lphi / kMin m + Lpsi

/-- Definitional equality for `capRiskC1`. -/
theorem capRiskC1_def (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) (tHor : ℝ) :
    capRiskC1 m pBd Lpsi Lphi tHor =
      lEll m 1 pBd Lphi * (1 + cInfty m) * tHor +
        ellBarOnBox m 1 pBd / m.zDotMax +
        Lpsi * (cInfty m + fMax m pBd / m.zDotMax) := by rfl

/-- Definitional equality for `capRiskC2`. -/
theorem capRiskC2_def (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) :
    capRiskC2 m pBd Lpsi Lphi = lEll m 1 pBd Lphi / kMin m + Lpsi := by rfl

/-- Nonnegativity of `capRiskC1` and `capRiskC2`. -/
theorem capRisk_consts_nonneg (m : DecompressionModel G) [Finite G] [NeZero m.n]
    {pBd Lpsi tHor : ℝ} (hLpsi : 0 ≤ Lpsi) (htHor : 0 ≤ tHor)
    {Lphi : Fin m.n → ℝ} (hLphi : ∀ i, 0 ≤ Lphi i) :
    0 ≤ capRiskC1 m pBd Lpsi Lphi tHor ∧ 0 ≤ capRiskC2 m pBd Lpsi Lphi := by
  refine ⟨?_, ?_⟩
  · rw [capRiskC1_def]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (lEll_nonneg m zero_le_one pBd hLphi)
      (by linarith [cInfty_nonneg m])) htHor)
      (div_nonneg (ellBarOnBox_nonneg m zero_le_one pBd) m.hzDotMax.le))
      (mul_nonneg hLpsi (add_nonneg (cInfty_nonneg m)
        (div_nonneg (fMax_nonneg m pBd) m.hzDotMax.le)))
  · rw [capRiskC2_def]
    exact add_nonneg (div_nonneg (lEll_nonneg m zero_le_one pBd hLphi) (kMin_pos m).le) hLpsi

private lemma cv_residual_disp_le [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) (pBd : ℝ) {z0 : ℝ}
    {Q : EuclideanSpace ℝ (Fin m.n)} (hQ : Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (c : OnlineControl m z0) :
    ∑ i : Fin m.n, |c.tissueState Q c.horizon i - Q i| ≤ fMax m pBd * c.horizon := by
  have hcoord : ∀ i : Fin m.n, |c.tissueState Q c.horizon i - Q i| ≤
      m.rateConst i * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) * c.horizon := by
    intro i
    rw [OnlineControl.tissueState_apply, rr_tissueCoord_val]
    set k := m.rateConst i
    have hk_pos : 0 < k := m.rateConst_pos i
    have hdiff_eq : (Real.exp (-k * c.horizon) * Q i + k * (∫ s in (0 : ℝ)..c.horizon,
        Real.exp (-k * (c.horizon - s)) * c.drivingInput s)) - Q i =
        k * (∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) * c.drivingInput s) -
          (1 - Real.exp (-k * c.horizon)) * Q i := by ring
    have he_c : Continuous fun s => Real.exp (-k * (c.horizon - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hftc : k * ∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) =
        1 - Real.exp (-k * c.horizon) := by
      rw [← intervalIntegral.integral_const_mul]
      have hd : ∀ s, HasDerivAt (fun x => Real.exp (-k * (c.horizon - x)))
          (k * Real.exp (-k * (c.horizon - s))) s := fun s => by
        have h1 : HasDerivAt (fun x => -k * (c.horizon - x)) k s := by
          convert ((hasDerivAt_const s c.horizon).sub (hasDerivAt_id' s)).const_mul (-k)
            using 1; ring
        simpa [mul_comm] using h1.exp
      simpa [sub_self, Real.exp_zero, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          ((he_c.const_mul k).intervalIntegrable 0 c.horizon)
    have hq_bd : ∀ s ∈ Set.Icc 0 c.horizon,
        |c.drivingInput s| ≤ fIMax m * (m.pSurf + m.gamma * m.zMax) := fun s hs => by
      have hzs := c.hz_range s hs
      rw [OnlineControl.drivingInput_apply, show m.inspiredInert (c.g s) (c.z s) =
          m.inertFrac (c.g s) * (m.ambientPressure (c.z s) - m.w) from rfl,
        abs_of_nonneg (mul_nonneg (m.inertFrac_nonneg _) (m.ambientPressure_sub_w_pos hzs.1).le)]
      have hm2 : m.ambientPressure (c.z s) - m.w ≤ m.pSurf + m.gamma * m.zMax := by
        have := m.ambientPressure_mono hzs.2
        change m.pSurf + m.gamma * c.z s ≤ m.pSurf + m.gamma * m.zMax at this
        change m.pSurf + m.gamma * c.z s - m.w ≤ _; linarith [m.hw_pos]
      exact mul_le_mul (inertFrac_le_fIMax m _) hm2 (m.ambientPressure_sub_w_pos hzs.1).le
        (fIMax_nonneg m)
    have hnorm : |∫ s in (0 : ℝ)..c.horizon,
        Real.exp (-k * (c.horizon - s)) * c.drivingInput s| ≤
        (fIMax m * (m.pSurf + m.gamma * m.zMax)) *
          ∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) := by
      rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le c.hhorizon
        (Eventually.of_forall fun s hs => ?_)
        (he_c.continuousOn.const_mul _).intervalIntegrable
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hq_bd s (Set.Ioc_subset_Icc_self hs)) (Real.exp_pos _).le
    have hint_bd : |k * ∫ s in (0 : ℝ)..c.horizon,
        Real.exp (-k * (c.horizon - s)) * c.drivingInput s| ≤
        (1 - Real.exp (-k * c.horizon)) * (fIMax m * (m.pSurf + m.gamma * m.zMax)) := by
      rw [abs_mul, abs_of_pos hk_pos]
      calc k * |∫ s in (0 : ℝ)..c.horizon,
              Real.exp (-k * (c.horizon - s)) * c.drivingInput s|
          ≤ k * ((fIMax m * (m.pSurf + m.gamma * m.zMax)) *
              ∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s))) :=
            mul_le_mul_of_nonneg_left hnorm hk_pos.le
        _ = (1 - Real.exp (-k * c.horizon)) * (fIMax m * (m.pSurf + m.gamma * m.zMax)) := by
            rw [← hftc]; ring
    have hexp : 0 ≤ 1 - Real.exp (-k * c.horizon) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [c.hhorizon]))
    have hm := ODE.mem_boxCube_iff.mp hQ i
    have hP_bd : |(1 - Real.exp (-k * c.horizon)) * Q i| ≤
        (1 - Real.exp (-k * c.horizon)) * pBarOnBox m pBd := by
      rw [abs_mul, abs_of_nonneg hexp, abs_of_nonneg hm.1]
      exact mul_le_mul_of_nonneg_left hm.2 hexp
    have hone : 1 - Real.exp (-k * c.horizon) ≤ k * c.horizon := by
      linarith [Real.add_one_le_exp (-k * c.horizon)]
    have htot := (abs_sub _ _).trans (add_le_add hint_bd hP_bd)
    rw [hdiff_eq]
    calc |k * (∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) * c.drivingInput s) -
            (1 - Real.exp (-k * c.horizon)) * Q i|
        ≤ (1 - Real.exp (-k * c.horizon)) *
            (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) := by linarith
      _ ≤ (k * c.horizon) * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) :=
          mul_le_mul_of_nonneg_right hone (add_nonneg (pBarOnBox_nonneg m pBd)
            (mul_nonneg (fIMax_nonneg m) (m.ambientPressure_pos m.hzMax).le))
      _ = k * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) * c.horizon := by ring
  rw [fMax_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hcoord i

private lemma cv_running_diff_le [Finite G] (m : DecompressionModel G) [NeZero m.n]
    {pBd tHor : ℝ} {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {T zRes : ℝ} (hT : 0 ≤ T) (hT_hor : T ≤ tHor) (hzRes_nn : 0 ≤ zRes)
    {z₁ z₂ : ℝ → ℝ} (g0 : G) {P₁_path P₂_path : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hz₁_rng : ∀ t ∈ Set.Icc 0 T, z₁ t ∈ Set.Icc 0 m.zMax)
    (hz₂_rng : ∀ t ∈ Set.Icc 0 T, z₂ t ∈ Set.Icc 0 m.zMax)
    (hz_diff : ∀ t ∈ Set.Icc 0 T, |z₁ t - z₂ t| ≤ zRes)
    (hi₁ : IntervalIntegrable (fun t => m.runningPenalty (z₁ t) (P₁_path t)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun t => m.runningPenalty (z₂ t) (P₂_path t)) volume 0 T)
    (hP₁_t : ∀ t ∈ Set.Icc 0 T, P₁_path t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (hP₂_t : ∀ t ∈ Set.Icc 0 T, P₂_path t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (hP_diff : ∀ t ∈ Set.Icc 0 T, ∑ i : Fin m.n, |P₁_path t i - P₂_path t i| ≤
      Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
        cInfty m * (1 - Real.exp (-kMin m * t)) * zRes) :
    (∫ t in (0 : ℝ)..T, m.runningPenalty (z₁ t) (P₁_path t)) -
      (∫ t in (0 : ℝ)..T, m.runningPenalty (z₂ t) (P₂_path t)) ≤
      lEll m 1 pBd Lphi * (1 + cInfty m) * tHor * zRes +
        (lEll m 1 pBd Lphi / kMin m) * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  let g_bnd : ℝ → ℝ := fun t => lEll m 1 pBd Lphi *
    (zRes + (Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
      cInfty m * (1 - Real.exp (-kMin m * t)) * zRes))
  have he_c : Continuous fun t => Real.exp (-kMin m * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hg_int : IntervalIntegrable g_bnd volume 0 T :=
    ((continuous_const.add ((he_c.mul continuous_const).add
      ((continuous_const.sub he_c).const_mul _ |>.mul continuous_const))).const_mul _
      ).intervalIntegrable 0 T
  have hmono := intervalIntegral.integral_mono_on hT (hi₁.sub hi₂) hg_int fun t ht => by
    have hlip := onlineStageCost_lipschitz_box m zero_le_one hLphi_nn hLphi (hz₁_rng t ht)
      (hz₂_rng t ht) (hP₁_t t ht) (hP₂_t t ht) g0
    rw [onlineStageCost_apply, onlineStageCost_apply, one_mul, one_mul,
      show 1 + m.runningPenalty (z₁ t) (P₁_path t) - (1 + m.runningPenalty (z₂ t) (P₂_path t)) =
        m.runningPenalty (z₁ t) (P₁_path t) - m.runningPenalty (z₂ t) (P₂_path t) by ring] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hz_diff t ht) (hP_diff t ht)) (lEll_nonneg m zero_le_one pBd hLphi_nn)))
  have hftc : ∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t) =
      (1 - Real.exp (-kMin m * T)) / kMin m := by
    have hd : ∀ s, HasDerivAt (fun x => -Real.exp (-kMin m * x) / kMin m)
        (Real.exp (-kMin m * s)) s := fun s => by
      have h1 : HasDerivAt (fun x => -kMin m * x) (-kMin m) s := by
        convert (hasDerivAt_id' s).const_mul (-kMin m) using 1; ring
      convert (h1.exp.neg.div_const (kMin m)) using 1
      field_simp [(kMin_pos m).ne']
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (he_c.intervalIntegrable 0 T)
    rw [hev, mul_zero, Real.exp_zero]; ring
  have hexp_le : ∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t) ≤ 1 / kMin m :=
    hftc ▸ div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) (kMin_pos m).le
  have h1m_le : ∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t)) ≤ tHor := by
    have h1 := intervalIntegral.integral_mono_on hT
      ((continuous_const.sub he_c).intervalIntegrable (μ := volume) 0 T) intervalIntegrable_const
      fun t _ => sub_le_self 1 (Real.exp_pos _).le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    exact h1.trans hT_hor
  have ha1 : IntervalIntegrable (fun _ : ℝ => zRes) volume 0 T := intervalIntegrable_const
  have ha2 : IntervalIntegrable (fun t => Real.exp (-kMin m * t) *
      ∑ i : Fin m.n, |P₁ i - P₂ i|) volume 0 T :=
    (he_c.mul continuous_const).intervalIntegrable 0 T
  have ha3 : IntervalIntegrable (fun t => cInfty m * (1 - Real.exp (-kMin m * t)) * zRes)
      volume 0 T :=
    (((continuous_const.sub he_c).const_mul _).mul continuous_const).intervalIntegrable 0 T
  have hg_ev : ∫ t in (0 : ℝ)..T, g_bnd t =
      lEll m 1 pBd Lphi * (zRes * T +
        (∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t)) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
        cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes) := by
    dsimp only [g_bnd]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha1 (ha2.add ha3),
      intervalIntegral.integral_add ha2 ha3, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_mul_const]
    have hc3 : ∫ t in (0 : ℝ)..T, cInfty m * (1 - Real.exp (-kMin m * t)) * zRes =
        cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes := by
      rw [show (fun t => cInfty m * (1 - Real.exp (-kMin m * t)) * zRes) =
        fun t => (cInfty m * zRes) * (1 - Real.exp (-kMin m * t)) from by ext t; ring,
        intervalIntegral.integral_const_mul]; ring
    rw [hc3]; ring_nf
  have hs_nn : 0 ≤ ∑ i : Fin m.n, |P₁ i - P₂ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht1 := mul_le_mul_of_nonneg_left hT_hor hzRes_nn
  have ht2 := mul_le_mul_of_nonneg_right hexp_le hs_nn
  have ht3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m_le (cInfty_nonneg m))
    hzRes_nn
  have hinner : zRes * T +
      (∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t)) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
      cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes ≤
      (1 + cInfty m) * tHor * zRes + (1 / kMin m) * ∑ i : Fin m.n, |P₁ i - P₂ i| := by linarith
  refine hmono.trans ((hg_ev ▸ mul_le_mul_of_nonneg_left hinner
    (lEll_nonneg m zero_le_one pBd hLphi_nn)).trans (le_of_eq ?_))
  ring

private lemma cv_isFeasibleGas_between {m : DecompressionModel G} {g : G} {z₁ z₂ y : ℝ}
    (hy1 : z₁ ≤ y) (hy2 : y ≤ z₂) (h1 : m.IsFeasibleGas z₁ g) (h2 : m.IsFeasibleGas z₂ g) :
    m.IsFeasibleGas y g := by
  have hpp {a b : ℝ} (hab : a ≤ b) : m.ppO2 g a ≤ m.ppO2 g b :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (m.ambientPressure_mono hab) _) (m.hfO2_nonneg g)
  have hend {a b : ℝ} (hab : a ≤ b) : m.endDepth g a ≤ m.endDepth g b := by
    have hnar : 0 ≤ m.narFrac g :=
      add_nonneg (m.hfN2_nonneg g) (mul_nonneg m.heta.1 (m.hfO2_nonneg g))
    change (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure _ - m.w) + m.w - m.pSurf) /
        m.gamma ≤
      (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure _ - m.w) + m.w - m.pSurf) / m.gamma
    have hm := m.ambientPressure_mono hab; have := m.hgamma.le; gcongr
  exact ⟨h1.1.trans (hpp hy1), (hpp hy2).trans h2.2.1, (hend hy2).trans h2.2.2⟩

private def cv_clampExit (zEx dz y : ℝ) : ℝ := min y (max zEx (y - dz))

private lemma cv_clampExit_bounds {zEx dz y : ℝ} (hzEx : 0 ≤ zEx) (hdz : 0 ≤ dz) (hy : 0 ≤ y) :
    max 0 (y - dz) ≤ cv_clampExit zEx dz y ∧ cv_clampExit zEx dz y ≤ y ∧
    |cv_clampExit zEx dz y - y| ≤ dz := by
  dsimp only [cv_clampExit]
  have hlo : max 0 (y - dz) ≤ min y (max zEx (y - dz)) :=
    le_min (max_le hy (by linarith)) (max_le_max_right _ hzEx)
  have hhi : min y (max zEx (y - dz)) ≤ y := min_le_left _ _
  have hsub : y - dz ≤ min y (max zEx (y - dz)) :=
    le_min (by linarith) (le_max_right _ _)
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma cv_clampExit_lip (zEx dz x y : ℝ) :
    |cv_clampExit zEx dz x - cv_clampExit zEx dz y| ≤ |x - y| := by
  dsimp only [cv_clampExit]
  have h1 : |max zEx (x - dz) - max zEx (y - dz)| ≤ |x - y| :=
    (abs_max_sub_max_le_max zEx (x - dz) zEx (y - dz)).trans
      (max_le (by simp) (by rw [show x - dz - (y - dz) = x - y by ring]))
  exact (abs_min_sub_min_le_max x (max zEx (x - dz)) y (max zEx (y - dz))).trans
    (max_le le_rfl h1)

private lemma cv_level_neg_deriv_null {f : ℝ → ℝ} {T L d : ℝ}
    (hf_anti : AntitoneOn f (Set.Icc 0 T)) (hd_neg : d < 0) :
    ∀ᵐ t : ℝ, t ∉ {s ∈ Set.Ioo 0 T | f s = L ∧ HasDerivAt f d s} := by
  let S : Set ℝ := {s ∈ Set.Ioo 0 T | f s = L ∧ HasDerivAt f d s}
  have hlt_false : ∀ {t₁ t₂ : ℝ}, t₁ ∈ S → t₂ ∈ S → t₁ < t₂ → False := fun {t₁ t₂} ht₁ ht₂ hlt =>
    by
      let u : ℕ → ℝ := fun k => t₁ + (t₂ - t₁) / ((k : ℝ) + 2)
      have hu_gt : ∀ k, t₁ < u k := fun k =>
        lt_add_of_pos_right t₁ (div_pos (sub_pos.mpr hlt) (by positivity))
      have hu_lt : ∀ k, u k < t₂ := fun k => by
        dsimp only [u]
        have hdiv : (t₂ - t₁) / ((k : ℝ) + 2) < t₂ - t₁ :=
          div_lt_self (sub_pos.mpr hlt) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hval : ∀ k, f (u k) = f t₁ := fun k => by
        have hm1 : t₁ ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht₁.1
        have hm2 : t₂ ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht₂.1
        have hmu : u k ∈ Set.Icc 0 T := ⟨hm1.1.trans (hu_gt k).le, (hu_lt k).le.trans hm2.2⟩
        linarith [hf_anti hm1 hmu (hu_gt k).le, hf_anti hmu hm2 (hu_lt k).le, ht₁.2.1, ht₂.2.1]
      have hut : Tendsto u atTop (𝓝[≠] t₁) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => (hu_gt k).ne'⟩
        have hdiv0 : Tendsto (fun k : ℕ => (t₂ - t₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa only [add_zero] using tendsto_const_nhds.add hdiv0
      have hsl1 : Tendsto (fun k => slope f t₁ (u k)) atTop (𝓝 d) :=
        (hasDerivAt_iff_tendsto_slope.mp ht₁.2.2).comp hut
      have hsl0 : Tendsto (fun k => slope f t₁ (u k)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun k => by simp [slope_def_field, hval k]
      linarith [tendsto_nhds_unique hsl1 hsl0]
  have hsub : S.Subsingleton := fun t₁ ht₁ t₂ ht₂ => by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim (hlt_false ht₁ ht₂ hlt)
    · rfl
    · exact False.elim (hlt_false ht₂ ht₁ hgt)
  rw [ae_iff]
  exact (hsub.finite.subset fun _ h => not_not.mp h).measure_zero volume

/-- Upward-shift bicriteria trajectory comparison (`rem:cap-repair`): any schedule `c` from
`(z, P)` with `c.horizon ≤ tHor` and feasible shifted gases yields an admissible schedule `cNew`
from `(z', P')` (`z ≤ z'`) with `cNew.horizon = c.horizon + (z' - z) / ż_max` and risk increase
at most `capRiskC1 |z' - z| + capRiskC2 ‖P' - P‖₁`. -/
theorem exists_upward_bicriteria_onlineControl [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor : ℝ} (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) (hz' : z' ∈ Set.Icc 0 m.zMax) (hzz' : z ≤ z')
    {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (c : OnlineControl m z) (hc_hor : c.horizon ≤ tHor)
    (hc_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
      m.IsFeasibleGas (c.z t + (z' - z)) (c.g t)) :
    ∃ cNew : OnlineControl m z',
      cNew.horizon = c.horizon + (z' - z) / m.zDotMax ∧
      cNew.totalRisk P' ≤ c.totalRisk P +
        capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
        capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| := by
  let zRes : ℝ := z' - z
  have hzRes_nn : 0 ≤ zRes := sub_nonneg.mpr hzz'
  have hzRes_bd : zRes ∈ Set.Icc 0 m.zMax := ⟨hzRes_nn, by linarith [hz.1, hz'.2]⟩
  have hz_shift : ∀ t ∈ Set.Icc 0 c.horizon, c.z t + zRes ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨by linarith [(c.hz_range t ht).1, hzRes_nn], by
      have := c.z_antitoneOn (Set.left_mem_Icc.mpr c.hhorizon) ht ht.1
      rw [c.hz_start] at this; linarith [hz'.2]⟩
  have hd_shift : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
      HasDerivAt (fun s => c.z s + zRes) (deriv (fun s => c.z s + zRes) t) t ∧
      deriv (fun s => c.z s + zRes) t ∈ ({0, -m.zDotMax} : Set ℝ) := by
    filter_upwards [c.hz_rate] with t ⟨hd, hm⟩
    have hd' := hd.add_const zRes
    exact ⟨hd'.deriv.symm ▸ hd', hd'.deriv ▸ hm⟩
  let arcPrefix : OnlineArc m z' c.horizon :=
    { hh_nonneg := c.hhorizon,
      z := fun t => c.z t + zRes,
      hz_ac := c.hz_ac.add
        (LipschitzWith.const zRes).lipschitzOnWith.absolutelyContinuousOnInterval,
      hz_range := hz_shift,
      hz_start := by simp [c.hz_start, zRes],
      hz_first_hit := fun t ht => add_pos_of_pos_of_nonneg (c.hz_first_hit t ht) hzRes_nn,
      hz_rate := hd_shift,
      hz_exit := by
        have hne : ∀ᵐ t : ℝ, t ≠ c.horizon := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp c.hz_rate,
          (ae_restrict_iff' measurableSet_Icc).mp c.hz_exit, hne] with t hrate hex ht_ne ht_mem
          _ hlt
        obtain ⟨hd, _⟩ := hrate ht_mem
        rw [(hd.add_const zRes).deriv]
        exact hex ht_mem (c.hz_first_hit t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩)
          (by linarith),
      g := c.g,
      hg_meas := c.hg_meas,
      hg_feas := hc_feas }
  obtain ⟨tail, htail_hor, _⟩ := exists_noHold_onlineControl m hzRes_bd
  have harc_z_end : arcPrefix.z c.horizon = zRes := by
    change c.z c.horizon + zRes = zRes; rw [c.hz_end, zero_add]
  let tail' : OnlineControl m (arcPrefix.z c.horizon) := harc_z_end ▸ tail
  let cNew : OnlineControl m z' := arcPrefix.concat tail'
  have hhor_helper : ∀ (y : ℝ) (hy : y = zRes),
      (hy ▸ tail : OnlineControl m y).horizon = tail.horizon := by rintro _ rfl; rfl
  have hcNew_hor : cNew.horizon = c.horizon + zRes / m.zDotMax := by
    rw [arcPrefix.concat_horizon, hhor_helper _ harc_z_end, htail_hor]
  have hP_box := boxCube_subset_pBarOnBox m pBd hP
  have hP'_box := boxCube_subset_pBarOnBox m pBd hP'
  let Qend' := arcPrefix.tissueState P' c.horizon
  let Qend := c.tissueState P c.horizon
  have hQend'_box := onlineArc_tissueState_mem_box arcPrefix pBd hP'_box
    (Set.right_mem_Icc.mpr c.hhorizon)
  have hQend_box := onlineControl_tissueState_mem_box c pBd hP_box
    (Set.right_mem_Icc.mpr c.hhorizon)
  have htail_term_box := onlineControl_tissueState_mem_box tail pBd hQend'_box
    (Set.right_mem_Icc.mpr tail.hhorizon)
  have htr_helper : ∀ (y : ℝ) (hy : y = zRes),
      (hy ▸ tail : OnlineControl m y).totalRisk Qend' =
      (∫ t in (0 : ℝ)..tail.horizon, m.runningPenalty (tail.z t) (tail.tissueState Qend' t)) +
      m.psi (tail.tissueState Qend' tail.horizon) := by
    rintro _ rfl; exact tail.totalRisk_apply Qend'
  have hcat_risk : cNew.totalRisk P' =
      arcPrefix.runningRisk P' +
        (∫ t in (0 : ℝ)..tail.horizon, m.runningPenalty (tail.z t) (tail.tissueState Qend' t)) +
        m.psi (tail.tissueState Qend' tail.horizon) := by
    rw [arcPrefix.concat_totalRisk tail' P']
    change arcPrefix.runningRisk P' + tail'.totalRisk Qend' = _
    rw [htr_helper _ harc_z_end, add_assoc]
  have htail_run : (∫ t in (0 : ℝ)..tail.horizon,
      m.runningPenalty (tail.z t) (tail.tissueState Qend' t)) ≤
      ellBarOnBox m 1 pBd / m.zDotMax * zRes := by
    have hmono := intervalIntegral.integral_mono_on tail.hhorizon
      (tail.runningPenalty_intervalIntegrable Qend') intervalIntegrable_const fun t ht => by
        have hst := onlineStageCost_le_ellBarOnBox m zero_le_one pBd (tail.hz_range t ht).1
          (onlineControl_tissueState_mem_box tail pBd hQend'_box ht) (tail.g t)
        rw [onlineStageCost_apply, one_mul] at hst
        linarith
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, htail_hor]
    exact le_of_eq (by ring)
  have htail_disp : ∑ i : Fin m.n, |tail.tissueState Qend' tail.horizon i - Qend' i| ≤
      fMax m pBd / m.zDotMax * zRes := by
    have hd := cv_residual_disp_le m pBd hQend'_box tail
    refine hd.trans ?_
    rw [htail_hor]
    exact le_of_eq (by ring)
  have hq_arc : IntervalIntegrable (fun s => m.inspiredInert (c.g s) (arcPrefix.z s))
      volume 0 c.horizon := by
    rw [show (fun s => m.inspiredInert (c.g s) (arcPrefix.z s)) = arcPrefix.drivingInput from
      (funext arcPrefix.drivingInput_def).symm]
    exact arcPrefix.drivingInput_intervalIntegrable
  have hq_c : IntervalIntegrable (fun s => m.inspiredInert (c.g s) (c.z s))
      volume 0 c.horizon := by
    rw [show (fun s => m.inspiredInert (c.g s) (c.z s)) = c.drivingInput from
      (funext c.drivingInput_def).symm]
    exact c.drivingInput_intervalIntegrable
  have hflow : ∀ t ∈ Set.Icc 0 c.horizon,
      ∑ i : Fin m.n, |arcPrefix.tissueState P' t i - c.tissueState P t i| ≤
      Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P' i - P i| +
        cInfty m * (1 - Real.exp (-kMin m * t)) * zRes := fun t ht => by
    rw [OnlineArc.tissueState_def, OnlineControl.tissueState_def,
      show arcPrefix.drivingInput = fun s => m.inspiredInert (c.g s) (arcPrefix.z s) from
        funext arcPrefix.drivingInput_def,
      show c.drivingInput = fun s => m.inspiredInert (c.g s) (c.z s) from
        funext c.drivingInput_def]
    exact onlineFlow_l1_bound m ht hq_arc hq_c (fun s _ => by
      change |(c.z s + zRes) - c.z s| ≤ zRes
      rw [add_sub_cancel_left, abs_of_nonneg hzRes_nn]) P' P
  have hQ_diff : ∑ i : Fin m.n, |Qend' i - Qend i| ≤
      ∑ i : Fin m.n, |P' i - P i| + cInfty m * zRes := by
    have hfl := hflow c.horizon (Set.right_mem_Icc.mpr c.hhorizon)
    have hexp_le : Real.exp (-kMin m * c.horizon) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(kMin_pos m).le, c.hhorizon])
    have h1_sum : Real.exp (-kMin m * c.horizon) * ∑ i : Fin m.n, |P' i - P i| ≤
        ∑ i : Fin m.n, |P' i - P i| :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hexp_le
    have h2_res : cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes ≤ cInfty m * zRes := by
      calc cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes
          ≤ cInfty m * 1 * zRes :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (cInfty_nonneg m))
              hzRes_nn
        _ = cInfty m * zRes := by ring
    dsimp only [Qend', Qend]
    linarith
  have hpsi_diff : m.psi (tail.tissueState Qend' tail.horizon) - m.psi Qend ≤
      Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
        Lpsi * ∑ i : Fin m.n, |P' i - P i| := by
    have htri : ∑ i : Fin m.n, |tail.tissueState Qend' tail.horizon i - Qend i| ≤
        ∑ i : Fin m.n, |tail.tissueState Qend' tail.horizon i - Qend' i| +
        ∑ i : Fin m.n, |Qend' i - Qend i| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
    refine ((le_abs_self _).trans ((hLpsi _ htail_term_box _ hQend_box).trans
      (mul_le_mul_of_nonneg_left (htri.trans (add_le_add htail_disp hQ_diff)) hLpsi_nn))).trans
      (le_of_eq ?_)
    ring
  obtain ⟨g0, _⟩ := m.hfeasible_nonempty 0 ⟨le_rfl, m.hzMax⟩
  have hpref_diff : arcPrefix.runningRisk P' -
      (∫ t in (0 : ℝ)..c.horizon, m.runningPenalty (c.z t) (c.tissueState P t)) ≤
      lEll m 1 pBd Lphi * (1 + cInfty m) * tHor * zRes +
        (lEll m 1 pBd Lphi / kMin m) * ∑ i : Fin m.n, |P' i - P i| := by
    rw [OnlineArc.runningRisk_def]
    exact cv_running_diff_le m hLphi_nn hLphi c.hhorizon hc_hor hzRes_nn g0 hz_shift c.hz_range
      (fun t _ => by rw [add_sub_cancel_left, abs_of_nonneg hzRes_nn])
      (arcPrefix.runningPenalty_intervalIntegrable P') (c.runningPenalty_intervalIntegrable P)
      (fun t ht => onlineArc_tissueState_mem_box arcPrefix pBd hP'_box ht)
      (fun t ht => onlineControl_tissueState_mem_box c pBd hP_box ht) hflow
  refine ⟨cNew, hcNew_hor, ?_⟩
  rw [hcat_risk, OnlineControl.totalRisk_apply]
  have hsum_rhs : (lEll m 1 pBd Lphi * (1 + cInfty m) * tHor * zRes +
      (lEll m 1 pBd Lphi / kMin m) * ∑ i : Fin m.n, |P' i - P i|) +
      (ellBarOnBox m 1 pBd / m.zDotMax * zRes) +
      (Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
        Lpsi * ∑ i : Fin m.n, |P' i - P i|) =
      capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
        capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| := by
    rw [abs_of_nonneg hzRes_nn, capRiskC1_def, capRiskC2_def]; ring
  dsimp only [Qend] at hpsi_diff
  linarith

private lemma cv_hasDerivAt_zero_of_lip {f g : ℝ → ℝ} {t : ℝ} (hd : HasDerivAt f 0 t)
    (hlip : ∀ s, |g s - g t| ≤ |f s - f t|) : HasDerivAt g 0 t := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  refine squeeze_zero_norm (fun s => ?_) (by simpa only [norm_zero] using hd.norm)
  simp only [slope_def_field, Real.norm_eq_abs, abs_div]
  exact div_le_div_of_nonneg_right (hlip s) (abs_nonneg _)

/-- Regime-wise bicriteria trajectory comparison (`rem:cap-repair`): within `[z_exit, Z_max]` or
`[0, z_exit)`, any control `c` from `(z, P)` with `c.horizon ≤ tHor` and feasible shifted gases
yields `cNew` from `(z', P')` with `cNew.horizon ≤ c.horizon + |z' - z| / ż_max` and risk increase
at most `capRiskC1 |z' - z| + capRiskC2 ‖P' - P‖₁`. -/
theorem exists_regime_bicriteria_onlineControl [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor : ℝ} (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' : ℝ}
    (hreg : (z ∈ Set.Icc m.zExit m.zMax ∧ z' ∈ Set.Icc m.zExit m.zMax) ∨
      (z ∈ Set.Ico 0 m.zExit ∧ z' ∈ Set.Ico 0 m.zExit))
    {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (c : OnlineControl m z) (hc_hor : c.horizon ≤ tHor)
    (hc_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
      m.IsFeasibleGas (max 0 (c.z t + (z' - z))) (c.g t)) :
    ∃ cNew : OnlineControl m z',
      cNew.horizon ≤ c.horizon + |z' - z| / m.zDotMax ∧
      cNew.totalRisk P' ≤ c.totalRisk P +
        capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
        capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| := by
  have hz_all : z ∈ Set.Icc 0 m.zMax ∧ z' ∈ Set.Icc 0 m.zMax := by
    rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨m.hzExit_pos.le.trans h1.1, h1.2⟩, ⟨m.hzExit_pos.le.trans h2.1, h2.2⟩⟩
    · exact ⟨⟨h1.1, h1.2.le.trans m.hzExit_le⟩, ⟨h2.1, h2.2.le.trans m.hzExit_le⟩⟩
  rcases le_total z z' with hzz' | hz'z
  · have hc_feas' : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (c.z t + (z' - z)) (c.g t) := by
      filter_upwards [hc_feas, ae_restrict_mem measurableSet_Icc] with t hf ht
      rwa [max_eq_right (add_nonneg (c.hz_range t ht).1 (sub_nonneg.mpr hzz'))] at hf
    obtain ⟨cNew, hhor, hrisk⟩ := exists_upward_bicriteria_onlineControl m hLpsi_nn hLpsi
      hLphi_nn hLphi hz_all.1 hz_all.2 hzz' hP hP' c hc_hor hc_feas'
    exact ⟨cNew, hhor.le.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hzz')]), hrisk⟩
  · let zRes : ℝ := z - z'
    have hzRes_nn : 0 ≤ zRes := sub_nonneg.mpr hz'z
    have hP_box := boxCube_subset_pBarOnBox m pBd hP
    have hP'_box := boxCube_subset_pBarOnBox m pBd hP'
    obtain ⟨g0, _⟩ := m.hfeasible_nonempty 0 ⟨le_rfl, m.hzMax⟩
    rcases hreg with ⟨_, hz'_ge⟩ | ⟨hz_lt, hz'_lt⟩
    · let zCl : ℝ → ℝ := fun t => cv_clampExit m.zExit zRes (c.z t)
      have hcl_lip : LipschitzOnWith m.zDotMax.toNNReal zCl (Set.Icc 0 c.horizon) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro t₁ ht₁ t₂ ht₂; rw [Real.dist_eq]
        exact (cv_clampExit_lip m.zExit zRes (c.z t₁) (c.z t₂)).trans
          (Real.dist_eq (c.z t₁) (c.z t₂) ▸ c.z_lipschitzOnWith.dist_le_mul t₁ ht₁ t₂ ht₂)
      have hcl_bnds : ∀ t ∈ Set.Icc 0 c.horizon,
          max 0 (c.z t - zRes) ≤ zCl t ∧ zCl t ≤ c.z t ∧ |zCl t - c.z t| ≤ zRes := fun t ht =>
        cv_clampExit_bounds m.hzExit_pos.le hzRes_nn (c.hz_range t ht).1
      have hcl_rng : ∀ t ∈ Set.Icc 0 c.horizon, zCl t ∈ Set.Icc 0 m.zMax := fun t ht =>
        ⟨(le_max_left 0 _).trans (hcl_bnds t ht).1, (hcl_bnds t ht).2.1.trans (c.hz_range t ht).2⟩
      have h0_null : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hT_null : ∀ᵐ t : ℝ, t ≠ c.horizon := by simp [ae_iff, measure_singleton]
      have hB1 := cv_level_neg_deriv_null (L := m.zExit) c.z_antitoneOn (neg_lt_zero.mpr m.hzDotMax)
      have hB2 := cv_level_neg_deriv_null (L := m.zExit + zRes) c.z_antitoneOn
        (neg_lt_zero.mpr m.hzDotMax)
      have hcl_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
          (HasDerivAt zCl (deriv zCl t) t ∧ deriv zCl t ∈ ({0, -m.zDotMax} : Set ℝ)) ∧
          (0 < zCl t → zCl t < m.zExit → deriv zCl t = -m.zDotMax) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp c.hz_rate,
          (ae_restrict_iff' measurableSet_Icc).mp c.hz_exit, h0_null, hT_null, hB1, hB2] with t
          hrate hex ht0 htT hnB1 hnB2 hm
        obtain ⟨hd, hmem⟩ := hrate hm
        have ht_ioo : t ∈ Set.Ioo 0 c.horizon :=
          ⟨lt_of_le_of_ne hm.1 ht0.symm, lt_of_le_of_ne hm.2 htT⟩
        have hcont : ContinuousAt c.z t :=
          (c.z_continuousOn t hm).continuousAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
        rcases hmem with hd0 | hdneg
        · have hdc : HasDerivAt zCl 0 t := cv_hasDerivAt_zero_of_lip (hd0 ▸ hd) fun s =>
            cv_clampExit_lip m.zExit zRes (c.z s) (c.z t)
          refine ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inl rfl⟩, fun _ hlt => ?_⟩
          have hcz_lt : c.z t < m.zExit := lt_of_not_ge fun hge =>
            not_lt.mpr (le_min hge (le_max_left _ _)) hlt
          linarith [hex hm (c.hz_first_hit t ⟨hm.1, ht_ioo.2⟩) hcz_lt, m.hzDotMax]
        · have hd' : HasDerivAt c.z (-m.zDotMax) t := (Set.mem_singleton_iff.mp hdneg) ▸ hd
          rcases lt_or_gt_of_ne (fun he => hnB1 ⟨ht_ioo, he, hd'⟩) with hlt1 | hgt1
          · have hdc := hd'.congr_of_eventuallyEq (f₁ := zCl)
              (((tendsto_order.1 hcont.tendsto).2 m.zExit hlt1).mono fun s hs =>
                min_eq_left (hs.le.trans (le_max_left m.zExit (c.z s - zRes))))
            exact ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inr rfl⟩, fun _ _ => hdc.deriv⟩
          · rcases lt_or_gt_of_ne (fun he => hnB2 ⟨ht_ioo, he, hd'⟩) with hlt2 | hgt2
            · have hev : zCl =ᶠ[𝓝 t] fun _ => m.zExit := by
                filter_upwards [(tendsto_order.1 hcont.tendsto).1 m.zExit hgt1,
                  (tendsto_order.1 hcont.tendsto).2 (m.zExit + zRes) hlt2] with s hs1 hs2
                dsimp only [zCl, cv_clampExit]
                rw [max_eq_left (by linarith), min_eq_right hs1.le]
              have hdc := (hasDerivAt_const t m.zExit).congr_of_eventuallyEq hev
              exact ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inl rfl⟩, fun _ hlt =>
                absurd hlt (not_lt.mpr (le_min hgt1.le (le_max_left _ _)))⟩
            · have hev : zCl =ᶠ[𝓝 t] fun s => c.z s - zRes := by
                filter_upwards [(tendsto_order.1 hcont.tendsto).1 (m.zExit + zRes) hgt2] with s hs
                dsimp only [zCl, cv_clampExit]
                rw [max_eq_right (by linarith), min_eq_right (by linarith)]
              have hdc := (hd'.sub_const zRes).congr_of_eventuallyEq hev
              exact ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inr rfl⟩, fun _ _ => hdc.deriv⟩
      let cNew : OnlineControl m z' :=
        { horizon := c.horizon,
          hhorizon := c.hhorizon,
          z := zCl,
          hz_ac := (Set.uIcc_of_le c.hhorizon ▸ hcl_lip).absolutelyContinuousOnInterval,
          hz_range := hcl_rng,
          hz_start := by
            dsimp only [zCl, cv_clampExit]; rw [c.hz_start]
            rw [max_eq_right (by dsimp only [zRes]; linarith [hz'_ge.1]),
              min_eq_right (by linarith [hzRes_nn])]
            dsimp only [zRes]; ring,
          hz_end := by
            dsimp only [zCl, cv_clampExit]; rw [c.hz_end]
            exact min_eq_left (m.hzExit_pos.le.trans (le_max_left _ _)),
          hz_first_hit := fun t ht =>
            lt_min (c.hz_first_hit t ht) (m.hzExit_pos.trans_le (le_max_left _ _)),
          hz_rate := hcl_deriv.mono fun _ h => h.1,
          hz_exit := hcl_deriv.mono fun _ h => h.2,
          g := c.g,
          hg_meas := c.hg_meas,
          hg_feas := by
            filter_upwards [hc_feas, c.hg_feas, ae_restrict_mem measurableSet_Icc] with t hlo hhi ht
            have hlo' : m.IsFeasibleGas (max 0 (c.z t - zRes)) (c.g t) := by
              simpa only [show c.z t - zRes = c.z t + (z' - z) by dsimp only [zRes]; ring] using hlo
            exact cv_isFeasibleGas_between (hcl_bnds t ht).1 (hcl_bnds t ht).2.1 hlo' hhi }
      have hq_cNew : IntervalIntegrable (fun s => m.inspiredInert (c.g s) (cNew.z s))
          volume 0 c.horizon := by
        rw [show (fun s => m.inspiredInert (c.g s) (cNew.z s)) = cNew.drivingInput from
          (funext cNew.drivingInput_def).symm]
        exact cNew.drivingInput_intervalIntegrable
      have hq_c : IntervalIntegrable (fun s => m.inspiredInert (c.g s) (c.z s))
          volume 0 c.horizon := by
        rw [show (fun s => m.inspiredInert (c.g s) (c.z s)) = c.drivingInput from
          (funext c.drivingInput_def).symm]
        exact c.drivingInput_intervalIntegrable
      have hflow_cl : ∀ t ∈ Set.Icc 0 c.horizon,
          ∑ i : Fin m.n, |cNew.tissueState P' t i - c.tissueState P t i| ≤
          Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P' i - P i| +
            cInfty m * (1 - Real.exp (-kMin m * t)) * zRes := fun t ht => by
        rw [OnlineControl.tissueState_def, OnlineControl.tissueState_def,
          show cNew.drivingInput = fun s => m.inspiredInert (c.g s) (cNew.z s) from
            funext cNew.drivingInput_def,
          show c.drivingInput = fun s => m.inspiredInert (c.g s) (c.z s) from
            funext c.drivingInput_def]
        exact onlineFlow_l1_bound m ht hq_cNew hq_c
          (fun s hs => (hcl_bnds s ⟨hs.1, hs.2.trans ht.2⟩).2.2) P' P
      have hrun_diff := cv_running_diff_le m hLphi_nn hLphi c.hhorizon hc_hor hzRes_nn g0
        cNew.hz_range c.hz_range (fun t ht => (hcl_bnds t ht).2.2)
        (cNew.runningPenalty_intervalIntegrable P') (c.runningPenalty_intervalIntegrable P)
        (fun t ht => onlineControl_tissueState_mem_box cNew pBd hP'_box ht)
        (fun t ht => onlineControl_tissueState_mem_box c pBd hP_box ht) hflow_cl
      have hterm_diff : m.psi (cNew.tissueState P' c.horizon) - m.psi (c.tissueState P c.horizon) ≤
          Lpsi * cInfty m * zRes + Lpsi * ∑ i : Fin m.n, |P' i - P i| := by
        have ht_end := Set.right_mem_Icc.mpr c.hhorizon
        have hfl := hflow_cl c.horizon ht_end
        have hexp_le : Real.exp (-kMin m * c.horizon) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [(kMin_pos m).le, c.hhorizon])
        have h1_sum : Real.exp (-kMin m * c.horizon) * ∑ i : Fin m.n, |P' i - P i| ≤
            ∑ i : Fin m.n, |P' i - P i| :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hexp_le
        have h2_res : cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes ≤
            cInfty m * zRes := by
          calc cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes
              ≤ cInfty m * 1 * zRes :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (cInfty_nonneg m))
                  hzRes_nn
            _ = cInfty m * zRes := by ring
        have hQ_diff : ∑ i : Fin m.n,
            |cNew.tissueState P' c.horizon i - c.tissueState P c.horizon i| ≤
            ∑ i : Fin m.n, |P' i - P i| + cInfty m * zRes := by linarith
        refine ((le_abs_self _).trans ((hLpsi _
          (onlineControl_tissueState_mem_box cNew pBd hP'_box ht_end) _
          (onlineControl_tissueState_mem_box c pBd hP_box ht_end)).trans
          (mul_le_mul_of_nonneg_left hQ_diff hLpsi_nn))).trans (le_of_eq ?_)
        ring
      have hextra_nn : 0 ≤ ellBarOnBox m 1 pBd / m.zDotMax * zRes +
          Lpsi * (fMax m pBd / m.zDotMax) * zRes :=
        add_nonneg (mul_nonneg (div_nonneg (ellBarOnBox_nonneg m zero_le_one pBd) m.hzDotMax.le)
          hzRes_nn) (mul_nonneg (mul_nonneg hLpsi_nn (div_nonneg (fMax_nonneg m pBd) m.hzDotMax.le))
          hzRes_nn)
      have hsum_rhs : (lEll m 1 pBd Lphi * (1 + cInfty m) * tHor * zRes +
          (lEll m 1 pBd Lphi / kMin m) * ∑ i : Fin m.n, |P' i - P i|) +
          (Lpsi * cInfty m * zRes + Lpsi * ∑ i : Fin m.n, |P' i - P i|) +
          (ellBarOnBox m 1 pBd / m.zDotMax * zRes + Lpsi * (fMax m pBd / m.zDotMax) * zRes) =
          capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
            capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| := by
        rw [abs_sub_comm z' z, abs_of_nonneg hzRes_nn, capRiskC1_def, capRiskC2_def]; ring
      refine ⟨cNew, le_add_of_nonneg_right (div_nonneg (abs_nonneg _) m.hzDotMax.le), ?_⟩
      have hcNew_r : cNew.totalRisk P' =
          (∫ t in (0 : ℝ)..c.horizon, m.runningPenalty (cNew.z t) (cNew.tissueState P' t)) +
          m.psi (cNew.tissueState P' c.horizon) := cNew.totalRisk_apply P'
      rw [hcNew_r, OnlineControl.totalRisk_apply]
      linarith
    · obtain ⟨hc_T, hc_aff⟩ := onlineControl_below_zExit_affine hz_lt.1 hz_lt.2 c
      let Thit : ℝ := z' / m.zDotMax
      have hThit_nn : 0 ≤ Thit := div_nonneg hz'_lt.1 m.hzDotMax.le
      have hThit_le : Thit ≤ c.horizon := hc_T ▸ div_le_div_of_nonneg_right hz'z m.hzDotMax.le
      have hThit_hor : Thit ≤ tHor := hThit_le.trans hc_hor
      let zSub : ℝ → ℝ := fun t => z' - m.zDotMax * t
      have hderiv_sub : ∀ t, HasDerivAt zSub (-m.zDotMax) t := fun t =>
        ((hasDerivAt_const t z').sub ((hasDerivAt_id' t).const_mul m.zDotMax)).congr_deriv (by ring)
      have hlip_sub : LipschitzWith m.zDotMax.toNNReal zSub :=
        LipschitzWith.of_dist_le_mul fun x y => by
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le]
          simpa only [zSub,
            show z' - m.zDotMax * x - (z' - m.zDotMax * y) = -m.zDotMax * (x - y) by ring,
            abs_mul, abs_neg, abs_of_pos m.hzDotMax] using le_rfl
      have hzSub_rng : ∀ t ∈ Set.Icc 0 Thit, zSub t ∈ Set.Icc 0 m.zMax := fun t ht =>
        ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 m.hzDotMax.le).trans_eq
          (mul_div_cancel₀ z' m.hzDotMax.ne')),
         (sub_le_self z' (mul_nonneg m.hzDotMax.le ht.1)).trans (hz'_lt.2.le.trans m.hzExit_le)⟩
      let cSub : OnlineControl m z' :=
        { horizon := Thit,
          hhorizon := hThit_nn,
          z := zSub,
          hz_ac := hlip_sub.lipschitzOnWith.absolutelyContinuousOnInterval,
          hz_range := hzSub_rng,
          hz_start := by simp [zSub],
          hz_end := by dsimp only [zSub, Thit]; rw [mul_div_cancel₀ _ m.hzDotMax.ne', sub_self],
          hz_first_hit := fun t ht => sub_pos.mpr
            ((mul_lt_mul_of_pos_left ht.2 m.hzDotMax).trans_eq
              (mul_div_cancel₀ z' m.hzDotMax.ne')),
          hz_rate := Eventually.of_forall fun t =>
            ⟨(hderiv_sub t).deriv.symm ▸ hderiv_sub t, (hderiv_sub t).deriv ▸ Or.inr rfl⟩,
          hz_exit := Eventually.of_forall fun t _ _ => (hderiv_sub t).deriv,
          g := c.g,
          hg_meas := c.hg_meas,
          hg_feas := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (Set.Icc_subset_Icc_right hThit_le) hc_feas,
              ae_restrict_mem measurableSet_Icc] with t hf ht
            have hcz : c.z t + (z' - z) = zSub t := by
              rw [hc_aff t ⟨ht.1, ht.2.trans hThit_le⟩]; dsimp only [zSub]; ring
            rwa [hcz, max_eq_right (hzSub_rng t ht).1] at hf }
      have hz_diff_sub : ∀ t ∈ Set.Icc 0 Thit, |cSub.z t - c.z t| ≤ zRes := fun t ht => by
        change |zSub t - c.z t| ≤ zRes
        rw [hc_aff t ⟨ht.1, ht.2.trans hThit_le⟩,
          show zSub t - (z - m.zDotMax * t) = -zRes by dsimp only [zSub, zRes]; ring,
          abs_neg, abs_of_nonneg hzRes_nn]
      have hsub_u : Set.uIcc 0 Thit ⊆ Set.uIcc 0 c.horizon :=
        Set.uIcc_of_le hThit_nn ▸ Set.uIcc_of_le c.hhorizon ▸ Set.Icc_subset_Icc_right hThit_le
      have hq_cSub : IntervalIntegrable (fun s => m.inspiredInert (c.g s) (cSub.z s))
          volume 0 Thit := by
        rw [show (fun s => m.inspiredInert (c.g s) (cSub.z s)) = cSub.drivingInput from
          (funext cSub.drivingInput_def).symm]
        exact cSub.drivingInput_intervalIntegrable
      have hq_c_sub : IntervalIntegrable (fun s => m.inspiredInert (c.g s) (c.z s))
          volume 0 Thit := by
        rw [show (fun s => m.inspiredInert (c.g s) (c.z s)) = c.drivingInput from
          (funext c.drivingInput_def).symm]
        exact c.drivingInput_intervalIntegrable.mono_set hsub_u
      have hflow_sub : ∀ t ∈ Set.Icc 0 Thit,
          ∑ i : Fin m.n, |cSub.tissueState P' t i - c.tissueState P t i| ≤
          Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P' i - P i| +
            cInfty m * (1 - Real.exp (-kMin m * t)) * zRes := fun t ht => by
        rw [OnlineControl.tissueState_def, OnlineControl.tissueState_def,
          show cSub.drivingInput = fun s => m.inspiredInert (c.g s) (cSub.z s) from
            funext cSub.drivingInput_def,
          show c.drivingInput = fun s => m.inspiredInert (c.g s) (c.z s) from
            funext c.drivingInput_def]
        exact onlineFlow_l1_bound m ht hq_cSub hq_c_sub
          (fun s hs => hz_diff_sub s ⟨hs.1, hs.2.trans ht.2⟩) P' P
      have hrun_pref := cv_running_diff_le m hLphi_nn hLphi hThit_nn hThit_hor hzRes_nn g0
        cSub.hz_range (fun t ht => c.hz_range t ⟨ht.1, ht.2.trans hThit_le⟩) hz_diff_sub
        (cSub.runningPenalty_intervalIntegrable P')
        ((c.runningPenalty_intervalIntegrable P).mono_set hsub_u)
        (fun t ht => onlineControl_tissueState_mem_box cSub pBd hP'_box ht)
        (fun t ht => onlineControl_tissueState_mem_box c pBd hP_box ⟨ht.1, ht.2.trans hThit_le⟩)
        hflow_sub
      have hsplit := c.totalRisk_split P Thit hThit_nn hThit_le
      let cTail := c.tail Thit hThit_nn hThit_le
      have hcTail_hor : cTail.horizon = zRes / m.zDotMax := by
        rw [OnlineControl.tail_horizon, hc_T]; dsimp only [Thit, zRes]; ring
      have hcTail_run_nn : 0 ≤ ∫ s in (0 : ℝ)..cTail.horizon,
          m.runningPenalty (cTail.z s) (cTail.tissueState (c.tissueState P Thit) s) :=
        intervalIntegral.integral_nonneg cTail.hhorizon fun _ _ => m.runningPenalty_nonneg _ _
      have hc_end_eq : cTail.tissueState (c.tissueState P Thit) cTail.horizon =
          c.tissueState P c.horizon := by
        rw [OnlineControl.tail_horizon, c.tail_tissueState Thit hThit_nn hThit_le P
          (Set.right_mem_Icc.mpr (sub_nonneg.mpr hThit_le)), add_sub_cancel]
      have htail_disp : ∑ i : Fin m.n,
          |c.tissueState P c.horizon i - c.tissueState P Thit i| ≤
          fMax m pBd / m.zDotMax * zRes := by
        have hd := cv_residual_disp_le m pBd
          (onlineControl_tissueState_mem_box c pBd hP_box ⟨hThit_nn, hThit_le⟩) cTail
        rw [hc_end_eq] at hd
        refine hd.trans ?_
        rw [hcTail_hor]
        exact le_of_eq (by ring)
      have hThit_diff : ∑ i : Fin m.n,
          |cSub.tissueState P' Thit i - c.tissueState P Thit i| ≤
          ∑ i : Fin m.n, |P' i - P i| + cInfty m * zRes := by
        have hfl := hflow_sub Thit (Set.right_mem_Icc.mpr hThit_nn)
        have hexp_le : Real.exp (-kMin m * Thit) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [(kMin_pos m).le, hThit_nn])
        have h1_sum : Real.exp (-kMin m * Thit) * ∑ i : Fin m.n, |P' i - P i| ≤
            ∑ i : Fin m.n, |P' i - P i| :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hexp_le
        have h2_res : cInfty m * (1 - Real.exp (-kMin m * Thit)) * zRes ≤ cInfty m * zRes := by
          calc cInfty m * (1 - Real.exp (-kMin m * Thit)) * zRes
              ≤ cInfty m * 1 * zRes :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (cInfty_nonneg m))
                  hzRes_nn
            _ = cInfty m * zRes := by ring
        linarith
      have hpsi_diff :
          m.psi (cSub.tissueState P' Thit) - m.psi (c.tissueState P c.horizon) ≤
          Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
            Lpsi * ∑ i : Fin m.n, |P' i - P i| := by
        have htri : ∑ i : Fin m.n, |cSub.tissueState P' Thit i - c.tissueState P c.horizon i| ≤
            ∑ i : Fin m.n, |cSub.tissueState P' Thit i - c.tissueState P Thit i| +
            ∑ i : Fin m.n, |c.tissueState P c.horizon i - c.tissueState P Thit i| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ =>
            (abs_sub_le _ (c.tissueState P Thit i) _).trans_eq
              (by rw [abs_sub_comm (c.tissueState P Thit i)])
        refine ((le_abs_self _).trans ((hLpsi (cSub.tissueState P' Thit)
          (onlineControl_tissueState_mem_box cSub pBd hP'_box (Set.right_mem_Icc.mpr hThit_nn)) _
          (onlineControl_tissueState_mem_box c pBd hP_box
            (Set.right_mem_Icc.mpr c.hhorizon))).trans
          (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hThit_diff htail_disp))
            hLpsi_nn))).trans (le_of_eq ?_)
        ring
      have hextra_nn : 0 ≤ ellBarOnBox m 1 pBd / m.zDotMax * zRes :=
        mul_nonneg (div_nonneg (ellBarOnBox_nonneg m zero_le_one pBd) m.hzDotMax.le) hzRes_nn
      have htoArc_run : (c.toArc Thit hThit_nn hThit_le).runningRisk P =
          ∫ t in (0 : ℝ)..Thit, m.runningPenalty (c.z t) (c.tissueState P t) := by
        rw [OnlineArc.runningRisk_def]
        simp only [OnlineControl.toArc_z, OnlineControl.toArc_tissueState]
      have hcTail_r : cTail.totalRisk (c.tissueState P Thit) =
          (∫ s in (0 : ℝ)..cTail.horizon,
            m.runningPenalty (cTail.z s) (cTail.tissueState (c.tissueState P Thit) s)) +
          m.psi (c.tissueState P c.horizon) := by
        rw [OnlineControl.totalRisk_apply, hc_end_eq]
      have hcSub_r : cSub.totalRisk P' =
          (∫ t in (0 : ℝ)..Thit, m.runningPenalty (cSub.z t) (cSub.tissueState P' t)) +
          m.psi (cSub.tissueState P' Thit) := cSub.totalRisk_apply P'
      have hsum_rhs : (lEll m 1 pBd Lphi * (1 + cInfty m) * tHor * zRes +
          (lEll m 1 pBd Lphi / kMin m) * ∑ i : Fin m.n, |P' i - P i|) +
          (Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
            Lpsi * ∑ i : Fin m.n, |P' i - P i|) +
          (ellBarOnBox m 1 pBd / m.zDotMax * zRes) =
          capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
            capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| := by
        rw [abs_sub_comm z' z, abs_of_nonneg hzRes_nn, capRiskC1_def, capRiskC2_def]; ring
      refine ⟨cSub, hThit_le.trans (le_add_of_nonneg_right
        (div_nonneg (abs_nonneg _) m.hzDotMax.le)), ?_⟩
      dsimp only [cTail] at hcTail_r hcTail_run_nn
      rw [hsplit, htoArc_run, hcTail_r, hcSub_r]
      linarith

private lemma cv_bicriteria_from_regime [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor : ℝ} (hLpsi_nn : 0 ≤ Lpsi) (htHor_nn : 0 ≤ tHor)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' r : ℝ}
    (hreg : (z ∈ Set.Icc m.zExit m.zMax ∧ z' ∈ Set.Icc m.zExit m.zMax) ∨
      (z ∈ Set.Ico 0 m.zExit ∧ z' ∈ Set.Ico 0 m.zExit))
    (hr : 0 ≤ r) {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob : ∀ c : OnlineControl m z, c.totalRisk P ≤ r → c.horizon ≤ tHor →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z' - z))) (c.g t))
    (hW_hor : cappedOnlineValue m z P r < (tHor : EReal)) :
    cappedOnlineValue m z' P'
      (r + capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
        capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i|) ≤
      cappedOnlineValue m z P r + ((|z' - z| / m.zDotMax : ℝ) : EReal) := by
  have hnb : cappedOnlineValue m z P r ≠ ⊥ := fun hb => by
    have := cappedOnlineValue_nonneg m z P r
    rw [hb] at this; exact not_le_of_gt EReal.bot_lt_zero this
  have hnt : cappedOnlineValue m z P r ≠ ⊤ := ne_of_lt (hW_hor.trans (EReal.coe_lt_top tHor))
  lift cappedOnlineValue m z P r to ℝ using ⟨hnt, hnb⟩ with w hw
  have hw_lt : w < tHor := EReal.coe_lt_coe_iff.mp hW_hor
  obtain ⟨hC1_nn, hC2_nn⟩ := capRisk_consts_nonneg m hLpsi_nn htHor_nn hLphi_nn
  let r' : ℝ := r + capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
    capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i|
  have hr'_nn : 0 ≤ r' :=
    add_nonneg (add_nonneg hr (mul_nonneg hC1_nn (abs_nonneg _)))
      (mul_nonneg hC2_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have heps : ∀ ε > 0, cappedOnlineValue m z' P' r' ≤
      (((w + |z' - z| / m.zDotMax + ε : ℝ) : EReal)) := fun ε hε => by
    let η : ℝ := min ((tHor - w) / 2) ε
    have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr hw_lt)) hε
    have hlt_w : cappedOnlineValue m z P r < ((w + η : ℝ) : EReal) := by
      rw [← hw]; exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right w hη_pos)
    rw [cappedOnlineValue_def] at hlt_w
    obtain ⟨v, ⟨_, c, hcr, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt_w
    have hc_lt : c.horizon < w + η := EReal.coe_lt_coe_iff.mp hv_lt
    have hc_hor : c.horizon ≤ tHor := by
      linarith [min_le_left ((tHor - w) / 2) ε]
    have hc_eps : c.horizon ≤ w + ε := by
      linarith [min_le_right ((tHor - w) / 2) ε]
    obtain ⟨cNew, hcNew_hor, hcNew_r⟩ := exists_regime_bicriteria_onlineControl m hLpsi_nn hLpsi
      hLphi_nn hLphi hreg hP hP' c hc_hor (hrob c hcr hc_hor)
    have hcNew_r' : cNew.totalRisk P' ≤ r' := by dsimp only [r']; linarith
    refine (cappedOnlineValue_le_of_control hr'_nn cNew hcNew_r').trans ?_
    exact EReal.coe_le_coe_iff.mpr (hcNew_hor.trans (by linarith))
  have hnb' : cappedOnlineValue m z' P' r' ≠ ⊥ := fun hb => by
    have := cappedOnlineValue_nonneg m z' P' r'
    rw [hb] at this; exact not_le_of_gt EReal.bot_lt_zero this
  have hnt' : cappedOnlineValue m z' P' r' ≠ ⊤ :=
    ne_of_lt ((heps 1 zero_lt_one).trans_lt (EReal.coe_lt_top _))
  lift cappedOnlineValue m z' P' r' to ℝ using ⟨hnt', hnb'⟩ with w' hw'
  change cappedOnlineValue m z' P' r' ≤ _
  rw [← hw', ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact EReal.coe_le_coe_iff.mp (heps ε hε)

/-- Bicriteria continuity bound for `W` above `z_exit` (`rem:cap-repair`): without risk repair,
perturbing `(z, P)` to `(z', P')` in `[z_exit, Z_max] × [0, P_bd]^n` satisfies
`W(z', P', r + O(|z' - z| + ‖P' - P‖₁)) ≤ W(z, P, r) + |z' - z| / ż_max`. -/
theorem cappedOnlineValue_bicriteria_le_ge_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor : ℝ} (hLpsi_nn : 0 ≤ Lpsi) (htHor_nn : 0 ≤ tHor)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' r : ℝ} (hz : z ∈ Set.Icc m.zExit m.zMax) (hz' : z' ∈ Set.Icc m.zExit m.zMax)
    (hr : 0 ≤ r) {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob : ∀ c : OnlineControl m z, c.totalRisk P ≤ r → c.horizon ≤ tHor →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z' - z))) (c.g t))
    (hW_hor : cappedOnlineValue m z P r < (tHor : EReal)) :
    cappedOnlineValue m z' P'
      (r + capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
        capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i|) ≤
      cappedOnlineValue m z P r + ((|z' - z| / m.zDotMax : ℝ) : EReal) := by
  exact cv_bicriteria_from_regime m hLpsi_nn htHor_nn hLpsi hLphi_nn hLphi (Or.inl ⟨hz, hz'⟩) hr
    hP hP' hrob hW_hor

/-- Bicriteria continuity bound for `W` below `z_exit` (`rem:cap-repair`): without risk repair,
perturbing `(z, P)` to `(z', P')` in `[0, z_exit) × [0, P_bd]^n` satisfies
`W(z', P', r + O(|z' - z| + ‖P' - P‖₁)) ≤ W(z, P, r) + |z' - z| / ż_max`. -/
theorem cappedOnlineValue_bicriteria_le_lt_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor : ℝ} (hLpsi_nn : 0 ≤ Lpsi) (htHor_nn : 0 ≤ tHor)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' r : ℝ} (hz : z ∈ Set.Ico 0 m.zExit) (hz' : z' ∈ Set.Ico 0 m.zExit)
    (hr : 0 ≤ r) {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob : ∀ c : OnlineControl m z, c.totalRisk P ≤ r → c.horizon ≤ tHor →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z' - z))) (c.g t))
    (hW_hor : cappedOnlineValue m z P r < (tHor : EReal)) :
    cappedOnlineValue m z' P'
      (r + capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
        capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i|) ≤
      cappedOnlineValue m z P r + ((|z' - z| / m.zDotMax : ℝ) : EReal) := by
  exact cv_bicriteria_from_regime m hLpsi_nn htHor_nn hLpsi hLphi_nn hLphi (Or.inr ⟨hz, hz'⟩) hr
    hP hP' hrob hW_hor

/-- Local risk repair error-bound condition (`rem:cap-repair`): any control `c` at `(z, P)` with
`c.horizon ≤ tHor` and `c.totalRisk P ≤ r + δ` (`0 ≤ δ ≤ δ₀`) can be modified to meet `r` at an
added time of at most `K_rep * δ`. -/
def HasLocalRiskRepair [MeasurableSpace G] (m : DecompressionModel G)
    (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) (r K_rep δ₀ tHor : ℝ) : Prop :=
  ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ δ₀ → ∀ c : OnlineControl m z,
    c.horizon ≤ tHor → c.totalRisk P ≤ r + δ →
    ∃ cRep : OnlineControl m z,
      cRep.totalRisk P ≤ r ∧ cRep.horizon ≤ c.horizon + K_rep * δ

/-- Definitional characterization of `HasLocalRiskRepair`. -/
theorem hasLocalRiskRepair_iff [MeasurableSpace G] {m : DecompressionModel G}
    {z : ℝ} {P : EuclideanSpace ℝ (Fin m.n)} {r K_rep δ₀ tHor : ℝ} :
    HasLocalRiskRepair m z P r K_rep δ₀ tHor ↔
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ δ₀ → ∀ c : OnlineControl m z,
        c.horizon ≤ tHor → c.totalRisk P ≤ r + δ →
        ∃ cRep : OnlineControl m z,
          cRep.totalRisk P ≤ r ∧ cRep.horizon ≤ c.horizon + K_rep * δ := by rfl

private lemma cv_repair_one_sided [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor K_rep δ₀ : ℝ} (hLpsi_nn : 0 ≤ Lpsi) (htHor_nn : 0 ≤ tHor) (hK_nn : 0 ≤ K_rep)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' r r' : ℝ}
    (hreg : (z ∈ Set.Icc m.zExit m.zMax ∧ z' ∈ Set.Icc m.zExit m.zMax) ∨
      (z ∈ Set.Ico 0 m.zExit ∧ z' ∈ Set.Ico 0 m.zExit))
    (hr : 0 ≤ r) (hr' : 0 ≤ r') {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hW : cappedOnlineValue m z P r < (tHor : EReal))
    (hW' : cappedOnlineValue m z' P' r' < (tHor : EReal))
    (hδ : |r - r'| + capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
      capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| ≤ δ₀)
    (hrep : HasLocalRiskRepair m z' P' r' K_rep δ₀ (tHor + m.zMax / m.zDotMax))
    (hrob : ∀ c : OnlineControl m z, c.totalRisk P ≤ r → c.horizon ≤ tHor →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z' - z))) (c.g t)) :
    (cappedOnlineValue m z' P' r').toReal - (cappedOnlineValue m z P r).toReal ≤
      (1 / m.zDotMax + K_rep * capRiskC1 m pBd Lpsi Lphi tHor) * |z' - z| +
        (K_rep * capRiskC2 m pBd Lpsi Lphi) * ∑ i : Fin m.n, |P' i - P i| +
        K_rep * |r - r'| := by
  let _ := hr
  have hnb : cappedOnlineValue m z P r ≠ ⊥ := fun hb => by
    have := cappedOnlineValue_nonneg m z P r
    rw [hb] at this; exact not_le_of_gt EReal.bot_lt_zero this
  have hnt : cappedOnlineValue m z P r ≠ ⊤ := ne_of_lt (hW.trans (EReal.coe_lt_top tHor))
  have hnb' : cappedOnlineValue m z' P' r' ≠ ⊥ := fun hb => by
    have := cappedOnlineValue_nonneg m z' P' r'
    rw [hb] at this; exact not_le_of_gt EReal.bot_lt_zero this
  have hnt' : cappedOnlineValue m z' P' r' ≠ ⊤ := ne_of_lt (hW'.trans (EReal.coe_lt_top tHor))
  lift cappedOnlineValue m z P r to ℝ using ⟨hnt, hnb⟩ with w hw
  lift cappedOnlineValue m z' P' r' to ℝ using ⟨hnt', hnb'⟩ with w' hw'
  rw [EReal.toReal_coe, EReal.toReal_coe, sub_le_iff_le_add']
  have hw_lt : w < tHor := EReal.coe_lt_coe_iff.mp hW
  obtain ⟨hC1_nn, hC2_nn⟩ := capRisk_consts_nonneg m hLpsi_nn htHor_nn hLphi_nn
  let δ : ℝ := |r - r'| + capRiskC1 m pBd Lpsi Lphi tHor * |z' - z| +
    capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i|
  have hδ_nn : 0 ≤ δ := add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hC1_nn (abs_nonneg _)))
    (mul_nonneg hC2_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hz_all : z ∈ Set.Icc 0 m.zMax ∧ z' ∈ Set.Icc 0 m.zMax := by
    rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨m.hzExit_pos.le.trans h1.1, h1.2⟩, ⟨m.hzExit_pos.le.trans h2.1, h2.2⟩⟩
    · exact ⟨⟨h1.1, h1.2.le.trans m.hzExit_le⟩, ⟨h2.1, h2.2.le.trans m.hzExit_le⟩⟩
  have hdz_le : |z' - z| ≤ m.zMax :=
    abs_sub_le_iff.mpr ⟨by linarith [hz_all.1.1, hz_all.2.2], by linarith [hz_all.2.1, hz_all.1.2]⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := min ((tHor - w) / 2) ε
  have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr hw_lt)) hε
  have hlt_w : cappedOnlineValue m z P r < ((w + η : ℝ) : EReal) := by
    rw [← hw]; exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right w hη_pos)
  rw [cappedOnlineValue_def] at hlt_w
  obtain ⟨v, ⟨_, c, hcr, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt_w
  have hc_lt : c.horizon < w + η := EReal.coe_lt_coe_iff.mp hv_lt
  have hc_hor : c.horizon ≤ tHor := by linarith [min_le_left ((tHor - w) / 2) ε]
  have hc_eps : c.horizon ≤ w + ε := by linarith [min_le_right ((tHor - w) / 2) ε]
  obtain ⟨cCmp, hcCmp_hor, hcCmp_r⟩ := exists_regime_bicriteria_onlineControl m hLpsi_nn hLpsi
    hLphi_nn hLphi hreg hP hP' c hc_hor (hrob c hcr hc_hor)
  have hcCmp_max : cCmp.horizon ≤ tHor + m.zMax / m.zDotMax :=
    hcCmp_hor.trans (add_le_add hc_hor (div_le_div_of_nonneg_right hdz_le m.hzDotMax.le))
  have hr_le : r ≤ r' + |r - r'| := by linarith [le_abs_self (r - r')]
  have hcCmp_δ : cCmp.totalRisk P' ≤ r' + δ := by dsimp only [δ]; linarith
  obtain ⟨cRep, hcRep_r, hcRep_hor⟩ := hrep hδ_nn hδ cCmp hcCmp_max hcCmp_δ
  have hw'_le : w' ≤ cRep.horizon := by
    have h := cappedOnlineValue_le_of_control hr' cRep hcRep_r
    rw [← hw'] at h; exact EReal.coe_le_coe_iff.mp h
  have hexpand : |z' - z| / m.zDotMax + K_rep * δ =
      (1 / m.zDotMax + K_rep * capRiskC1 m pBd Lpsi Lphi tHor) * |z' - z| +
        (K_rep * capRiskC2 m pBd Lpsi Lphi) * ∑ i : Fin m.n, |P' i - P i| +
        K_rep * |r - r'| := by
    dsimp only [δ]; ring
  have _ := hK_nn
  linarith

/-- **Lipschitz continuity of `W` under local risk repair (`rem:cap-repair`)**: within either
kinematic regime (`[z_exit, Z_max]` or `[0, z_exit)`), robust gas feasibility together with a local
risk repair error bound implies joint Lipschitz continuity of `(W(z, P, r)).toReal` in `(z, P, r)`.
-/
theorem cappedOnlineValue_lipschitz_of_riskRepair [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {pBd Lpsi tHor K_rep δ₀ : ℝ} (hLpsi_nn : 0 ≤ Lpsi) (htHor_nn : 0 ≤ tHor) (hK_nn : 0 ≤ K_rep)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z₁ z₂ r₁ r₂ : ℝ}
    (hreg : (z₁ ∈ Set.Icc m.zExit m.zMax ∧ z₂ ∈ Set.Icc m.zExit m.zMax) ∨
      (z₁ ∈ Set.Ico 0 m.zExit ∧ z₂ ∈ Set.Ico 0 m.zExit))
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hP₁ : P₁ ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP₂ : P₂ ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hW₁ : cappedOnlineValue m z₁ P₁ r₁ < (tHor : EReal))
    (hW₂ : cappedOnlineValue m z₂ P₂ r₂ < (tHor : EReal))
    (hδ : |r₁ - r₂| + capRiskC1 m pBd Lpsi Lphi tHor * |z₁ - z₂| +
      capRiskC2 m pBd Lpsi Lphi * ∑ i : Fin m.n, |P₁ i - P₂ i| ≤ δ₀)
    (hrep₁ : HasLocalRiskRepair m z₁ P₁ r₁ K_rep δ₀ (tHor + m.zMax / m.zDotMax))
    (hrep₂ : HasLocalRiskRepair m z₂ P₂ r₂ K_rep δ₀ (tHor + m.zMax / m.zDotMax))
    (hrob₁₂ : ∀ c : OnlineControl m z₁, c.totalRisk P₁ ≤ r₁ → c.horizon ≤ tHor →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z₂ - z₁))) (c.g t))
    (hrob₂₁ : ∀ c : OnlineControl m z₂, c.totalRisk P₂ ≤ r₂ → c.horizon ≤ tHor →
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z₁ - z₂))) (c.g t)) :
    |(cappedOnlineValue m z₁ P₁ r₁).toReal - (cappedOnlineValue m z₂ P₂ r₂).toReal| ≤
      (1 / m.zDotMax + K_rep * capRiskC1 m pBd Lpsi Lphi tHor) * |z₁ - z₂| +
        (K_rep * capRiskC2 m pBd Lpsi Lphi) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
        K_rep * |r₁ - r₂| := by
  have hsymP : ∑ i : Fin m.n, |P₂ i - P₁ i| = ∑ i : Fin m.n, |P₁ i - P₂ i| :=
    Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  have hreg_swap : (z₂ ∈ Set.Icc m.zExit m.zMax ∧ z₁ ∈ Set.Icc m.zExit m.zMax) ∨
      (z₂ ∈ Set.Ico 0 m.zExit ∧ z₁ ∈ Set.Ico 0 m.zExit) :=
    hreg.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  have hA := cv_repair_one_sided m hLpsi_nn htHor_nn hK_nn hLpsi hLphi_nn hLphi hreg hr₁ hr₂
    hP₁ hP₂ hW₁ hW₂ (by rw [abs_sub_comm z₂ z₁, hsymP]; exact hδ) hrep₂ hrob₁₂
  have hB := cv_repair_one_sided m hLpsi_nn htHor_nn hK_nn hLpsi hLphi_nn hLphi hreg_swap hr₂ hr₁
    hP₂ hP₁ hW₂ hW₁ (by rw [abs_sub_comm r₂ r₁]; exact hδ) hrep₁ hrob₂₁
  rw [abs_sub_comm z₂ z₁, hsymP] at hA
  rw [abs_sub_comm r₂ r₁] at hB
  exact abs_sub_le_iff.mpr ⟨hB, hA⟩

/-- Explicit compact-box stop-depth discretisation sensitivity constant controlled by
`L_ℓ(1)`, `C_∞`, `T_hor`, and `L_Ψ` (`main.tex:2561`). -/
noncomputable def boxAprioriStopConst (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (lam pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) : ℝ :=
  lEll m 1 pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd + Lpsi * cInfty m

/-- Explicit compact-box stop-dwell discretisation sensitivity constant controlled by
`ℓ̄(1)`, `C_{R,2}`, and `F_max` (`main.tex:2561`). -/
noncomputable def boxAprioriDwellConst (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) : ℝ :=
  ellBarOnBox m 1 pBd + capRiskC2 m pBd Lpsi Lphi * fMax m pBd

/-- Definitional equality for `boxAprioriStopConst`. -/
theorem boxAprioriStopConst_def (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (lam pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) :
    boxAprioriStopConst m lam pBd Lpsi Lphi =
      lEll m 1 pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd + Lpsi * cInfty m := by rfl

/-- Definitional equality for `boxAprioriDwellConst`. -/
theorem boxAprioriDwellConst_def (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) :
    boxAprioriDwellConst m pBd Lpsi Lphi =
      ellBarOnBox m 1 pBd + capRiskC2 m pBd Lpsi Lphi * fMax m pBd := by rfl

/-- Nonnegativity and domination of `boxAprioriStopConst` and `boxAprioriDwellConst` by the
compact-box regularity constants of Appendix A (`main.tex:2561`). -/
theorem boxApriori_constants_nonneg (m : DecompressionModel G) [Finite G] [NeZero m.n]
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi : 0 ≤ Lpsi)
    {Lphi : Fin m.n → ℝ} (hLphi : ∀ i, 0 ≤ Lphi i) :
    0 ≤ boxAprioriStopConst m lam pBd Lpsi Lphi ∧
    0 ≤ boxAprioriDwellConst m pBd Lpsi Lphi ∧
    boxAprioriStopConst m lam pBd Lpsi Lphi ≤
      capRiskC1 m pBd Lpsi Lphi (tHorOnBox m lam pBd) := by
  obtain ⟨_, hC2_nn⟩ := capRisk_consts_nonneg m hLpsi (tHorOnBox_nonneg m hlam pBd) hLphi
  refine ⟨?_, ?_, ?_⟩
  · rw [boxAprioriStopConst_def]
    exact add_nonneg (mul_nonneg (mul_nonneg (lEll_nonneg m zero_le_one pBd hLphi)
      (by linarith [cInfty_nonneg m])) (tHorOnBox_nonneg m hlam pBd))
      (mul_nonneg hLpsi (cInfty_nonneg m))
  · rw [boxAprioriDwellConst_def]
    exact add_nonneg (ellBarOnBox_nonneg m zero_le_one pBd)
      (mul_nonneg hC2_nn (fMax_nonneg m pBd))
  · rw [boxAprioriStopConst_def, capRiskC1_def]
    have h1 : 0 ≤ ellBarOnBox m 1 pBd / m.zDotMax :=
      div_nonneg (ellBarOnBox_nonneg m zero_le_one pBd) m.hzDotMax.le
    have h2 : 0 ≤ Lpsi * (fMax m pBd / m.zDotMax) :=
      mul_nonneg hLpsi (div_nonneg (fMax_nonneg m pBd) m.hzDotMax.le)
    linarith

end

end Papers.arxiv_2510_17551
