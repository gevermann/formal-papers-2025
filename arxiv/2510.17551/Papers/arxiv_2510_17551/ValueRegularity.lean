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
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.OnlineDPP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Online Value Function Regularity

Appendix A (`app:value-regularity`: `lem:flow`, `lem:ell`, `thm:Vlip`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms. Local Lipschitz packaging and the `z = z_exit` jump counterexample appear in
`ExitThresholdJump.lean`; risk-capped DPP and repair regularity appear in `CappedValueDPP.lean`.

## Main declarations

* `cInfty`, `onlineFlow_depth_diff_eq`, `onlineFlow_l1_bound`: depth sensitivity identity
  `|z_t - z̃_t| = |z - z̃|` before surface hit and exponential-weighted `ℓ₁` tissue flow
  sensitivity (`lem:flow`).
* `mMax`, `lM`, `lEll`, `onlineStageCost_lipschitz_box`: explicit Lipschitz constant `L_ℓ` and
  joint Lipschitz bound on `ℓ(z, P, g)` (`lem:ell`).
* `fMax`, `vLipC1`, `vLipC2`, `onlineControl_below_zExit_affine`,
  `exists_onlineControl_eps_optimal_le_tHor`,
  `onlineValue_lipschitz_of_robustFeasibility_ge_zExit`,
  `onlineValue_lipschitz_of_robustFeasibility_lt_zExit`: piecewise Lipschitz bounds for `V_λ`
  within `[z_exit, Z_max]` and `[0, z_exit)` with explicit constants `C_1, C_2` (`thm:Vlip`).

## Source correspondence

* `main.tex`: Appendix A, lines 2429–2517
  (`app:value-regularity`, `lem:flow`, `lem:ell`, `thm:Vlip`).

## Formalization notes

* `thm:Vlip` (`main.tex:2482–2517`): states local Lipschitz continuity on any compact
  `K' ⊆ [0, Z_max] × [0, P_bd]^n` with robust gas feasibility and shifts deeper trajectories down
  across `z_exit`; `ExitThresholdJump.not_continuousAt_vLipCounter_zExit` shows `V_λ` can jump at
  `z = z_exit` even when `G = Unit`, and `onlineValue_lipschitz_of_robustFeasibility_ge_zExit` /
  `onlineValue_lipschitz_of_robustFeasibility_lt_zExit` give the sharp regime-separated repair.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

private lemma vr_ambientPressure_val (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl

private lemma vr_inspiredInert_val (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl

private lemma vr_ceiling_val (m : DecompressionModel G) (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl

private lemma vr_normOversat_val (m : DecompressionModel G) (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl

private lemma vr_runningPenalty_val (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl

private lemma vr_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma vr_hasDerivAt_exp_neg_mul (k t s : ℝ) :
    HasDerivAt (fun x => Real.exp (-k * (t - x))) (k * Real.exp (-k * (t - s))) s := by
  have hd : HasDerivAt (fun x => -k * (t - x)) k s := by
    convert ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-k) using 1; ring
  simpa [mul_comm] using hd.exp

/-! ## Flow Sensitivity (`lem:flow`) -/

/-- Constant `C_∞ := n * (k_max / k_min) * F_I^max * γ` (`lem:flow`). -/
noncomputable def cInfty (m : DecompressionModel G) [Finite G] [NeZero m.n] : ℝ :=
  (m.n : ℝ) * (kMax m / kMin m) * fIMax m * m.gamma

/-- Definitional equality for `cInfty`. -/
theorem cInfty_def (m : DecompressionModel G) [Finite G] [NeZero m.n] :
    cInfty m = (m.n : ℝ) * (kMax m / kMin m) * fIMax m * m.gamma := by rfl

/-- Nonnegativity of `cInfty`. -/
theorem cInfty_nonneg (m : DecompressionModel G) [Finite G] [NeZero m.n] :
    0 ≤ cInfty m := by
  rw [cInfty_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (kMax_pos m).le (kMin_pos m).le)) (fIMax_nonneg m)) m.hgamma.le

/-- Constant depth separation `|z_t - z̃_t| = |z - z̃|` for two trajectories sharing the same
vertical rate `u` a.e. before hitting the surface (`lem:flow`). -/
theorem onlineFlow_depth_diff_eq {z₁ z₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz₁_ac : AbsolutelyContinuousOnInterval z₁ 0 T)
    (hz₂_ac : AbsolutelyContinuousOnInterval z₂ 0 T)
    (hz₁_der : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt z₁ (deriv z₁ s) s)
    (hz₂_der : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt z₂ (deriv z₂ s) s)
    (hder_eq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), deriv z₁ s = deriv z₂ s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |z₁ t - z₂ t| = |z₁ 0 - z₂ 0| := by
  have sub_int : ∀ {f : ℝ → ℝ}, AbsolutelyContinuousOnInterval f 0 T →
      (∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt f (deriv f s) s) →
      ∫ s in (0 : ℝ)..t, deriv f s = f t - f 0 := fun hf_ac hf_der =>
    (hf_ac.mono (Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le hT ▸
      Set.Icc_subset_Icc_right ht.2)).integral_eq_sub_of_ae_hasDerivAt (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_der] with s hs hm
        exact hs ⟨(Set.uIcc_of_le ht.1 ▸ Set.uIoc_subset_uIcc hm).1,
          (Set.uIcc_of_le ht.1 ▸ Set.uIoc_subset_uIcc hm).2.trans ht.2⟩)
  have hcongr : ∫ s in (0 : ℝ)..t, deriv z₁ s = ∫ s in (0 : ℝ)..t, deriv z₂ s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hder_eq] with s hs hm
    exact hs ⟨hm.1.le, hm.2.trans ht.2⟩
  have h1 := sub_int hz₁_ac hz₁_der
  have h2 := sub_int hz₂_ac hz₂_der
  rw [show z₁ t - z₂ t = z₁ 0 - z₂ 0 by linarith]

/-- `ℓ₁` tissue flow sensitivity (`lem:flow`): for common gas `g` and depth trajectories
`z₁, z₂` with `|z₁ s - z₂ s| ≤ |z₁₀ - z₂₀|` on `[0, t]`,
`‖P_t - P̃_t‖₁ ≤ e^{-k_min t} ‖P - P̃‖₁ + C_∞ (1 - e^{-k_min t}) |z - z̃|`. -/
theorem onlineFlow_l1_bound [Finite G] (m : DecompressionModel G) [NeZero m.n]
    {z₁ z₂ : ℝ → ℝ} {g : ℝ → G} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hq₁ : IntervalIntegrable (fun s => m.inspiredInert (g s) (z₁ s)) volume 0 T)
    (hq₂ : IntervalIntegrable (fun s => m.inspiredInert (g s) (z₂ s)) volume 0 T)
    {dz : ℝ} (hz_diff : ∀ s ∈ Set.Icc 0 t, |z₁ s - z₂ s| ≤ dz)
    (P₁ P₂ : EuclideanSpace ℝ (Fin m.n)) :
    ∑ i : Fin m.n,
      |m.continuationFlow (fun s => m.inspiredInert (g s) (z₁ s)) t P₁ i -
       m.continuationFlow (fun s => m.inspiredInert (g s) (z₂ s)) t P₂ i| ≤
      Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
        cInfty m * (1 - Real.exp (-kMin m * t)) * dz := by
  have hdz_nn : 0 ≤ dz := (abs_nonneg _).trans (hz_diff 0 ⟨le_rfl, ht.1⟩)
  have hq₁_sub := hq₁.mono_set (Set.uIcc_of_le (ht.1.trans ht.2) ▸ Set.uIcc_of_le ht.1 ▸
    Set.Icc_subset_Icc_right ht.2)
  have hq₂_sub := hq₂.mono_set (Set.uIcc_of_le (ht.1.trans ht.2) ▸ Set.uIcc_of_le ht.1 ▸
    Set.Icc_subset_Icc_right ht.2)
  have hcoord : ∀ i : Fin m.n,
      |m.continuationFlow (fun s => m.inspiredInert (g s) (z₁ s)) t P₁ i -
       m.continuationFlow (fun s => m.inspiredInert (g s) (z₂ s)) t P₂ i| ≤
      Real.exp (-kMin m * t) * |P₁ i - P₂ i| +
        (kMax m / kMin m) * fIMax m * m.gamma * (1 - Real.exp (-kMin m * t)) * dz := by
    intro i
    rw [m.continuationFlow_apply, m.continuationFlow_apply, vr_tissueCoord_val, vr_tissueCoord_val]
    set k := m.rateConst i
    have hk_pos : 0 < k := m.rateConst_pos i
    have hk_ge : kMin m ≤ k := kMin_le_rateConst m i
    have hk_le : k ≤ kMax m := rateConst_le_kMax m i
    have he_cont : Continuous fun s => Real.exp (-k * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hi1 := hq₁_sub.continuousOn_mul he_cont.continuousOn
    have hi2 := hq₂_sub.continuousOn_mul he_cont.continuousOn
    have hi1' : IntervalIntegrable (fun s => Real.exp (-k * (t - s)) *
        m.inspiredInert (g s) (z₁ s)) volume 0 t := by simpa [mul_comm] using hi1
    have hi2' : IntervalIntegrable (fun s => Real.exp (-k * (t - s)) *
        m.inspiredInert (g s) (z₂ s)) volume 0 t := by simpa [mul_comm] using hi2
    have hdiff_eq :
        (Real.exp (-k * t) * P₁ i + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
          m.inspiredInert (g s) (z₁ s)) -
        (Real.exp (-k * t) * P₂ i + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
          m.inspiredInert (g s) (z₂ s)) =
        Real.exp (-k * t) * (P₁ i - P₂ i) +
          k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
            (m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s)) := by
      have hcon : ∫ s in (0 : ℝ)..t, (Real.exp (-k * (t - s)) * m.inspiredInert (g s) (z₁ s) -
          Real.exp (-k * (t - s)) * m.inspiredInert (g s) (z₂ s)) =
          ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
            (m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s)) :=
        intervalIntegral.integral_congr fun s _ => by ring
      rw [show (Real.exp (-k * t) * P₁ i +
            k * (∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * m.inspiredInert (g s) (z₁ s))) -
          (Real.exp (-k * t) * P₂ i +
            k * (∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * m.inspiredInert (g s) (z₂ s))) =
          Real.exp (-k * t) * (P₁ i - P₂ i) +
            k * ((∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * m.inspiredInert (g s) (z₁ s)) -
              ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * m.inspiredInert (g s) (z₂ s)) by ring,
        ← intervalIntegral.integral_sub hi1' hi2', hcon]
    have he_min_cont : Continuous fun s => Real.exp (-kMin m * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hbd_int :
        |∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
          (m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s))| ≤
          (fIMax m * m.gamma * dz) * ∫ s in (0 : ℝ)..t, Real.exp (-kMin m * (t - s)) := by
      have hnorm : |∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
          (m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s))| ≤
          ∫ s in (0 : ℝ)..t,
            (fIMax m * m.gamma * dz) * Real.exp (-kMin m * (t - s)) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s hs => ?_)
          (he_min_cont.continuousOn.const_mul _).intervalIntegrable
        have hsm : s ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hq_diff : |m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s)| ≤
            fIMax m * m.gamma * dz := by
          rw [vr_inspiredInert_val, vr_inspiredInert_val, ← mul_sub, abs_mul,
            abs_of_nonneg (m.inertFrac_nonneg _), vr_ambientPressure_val, vr_ambientPressure_val,
            show m.pSurf + m.gamma * z₁ s - m.w - (m.pSurf + m.gamma * z₂ s - m.w) =
              m.gamma * (z₁ s - z₂ s) by ring, abs_mul, abs_of_pos m.hgamma]
          calc m.inertFrac (g s) * (m.gamma * |z₁ s - z₂ s|)
              ≤ fIMax m * (m.gamma * dz) := mul_le_mul (inertFrac_le_fIMax m _)
                (mul_le_mul_of_nonneg_left (hz_diff s hsm) m.hgamma.le)
                (mul_nonneg m.hgamma.le (abs_nonneg _)) (fIMax_nonneg m)
            _ = fIMax m * m.gamma * dz := by ring
        have hexp_le : Real.exp (-k * (t - s)) ≤ Real.exp (-kMin m * (t - s)) :=
          Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hsm.2])
        calc Real.exp (-k * (t - s)) * |m.inspiredInert (g s) (z₁ s) -
              m.inspiredInert (g s) (z₂ s)|
            ≤ Real.exp (-kMin m * (t - s)) * (fIMax m * m.gamma * dz) :=
              mul_le_mul hexp_le hq_diff (abs_nonneg _) (Real.exp_pos _).le
          _ = (fIMax m * m.gamma * dz) * Real.exp (-kMin m * (t - s)) := by ring
      simpa only [intervalIntegral.integral_const_mul] using hnorm
    have hftc : kMin m * ∫ s in (0 : ℝ)..t, Real.exp (-kMin m * (t - s)) =
        1 - Real.exp (-kMin m * t) := by
      rw [← intervalIntegral.integral_const_mul]
      have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => Real.exp (-kMin m * (t - x)))
        (fun s _ => vr_hasDerivAt_exp_neg_mul (kMin m) t s)
        ((he_min_cont.const_mul (kMin m)).intervalIntegrable 0 t)
      simpa [sub_self, Real.exp_zero, sub_zero] using hev
    have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (-kMin m * (t - s)) =
        (1 - Real.exp (-kMin m * t)) / kMin m := by
      rw [← hftc]; field_simp [(kMin_pos m).ne']
    have hexp_k : Real.exp (-k * t) ≤ Real.exp (-kMin m * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hk_pos]
    have hterm1 : Real.exp (-k * t) * |P₁ i - P₂ i| ≤ Real.exp (-kMin m * t) * |P₁ i - P₂ i| :=
      mul_le_mul_of_nonneg_right hexp_k (abs_nonneg _)
    have hterm2 : k * |∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
        (m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s))| ≤
        (kMax m / kMin m) * fIMax m * m.gamma * (1 - Real.exp (-kMin m * t)) * dz := by
      calc k * |∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) *
            (m.inspiredInert (g s) (z₁ s) - m.inspiredInert (g s) (z₂ s))|
          ≤ kMax m * ((fIMax m * m.gamma * dz) *
              ((1 - Real.exp (-kMin m * t)) / kMin m)) := by
            rw [← hint_eq]
            exact mul_le_mul hk_le hbd_int (abs_nonneg _) (kMax_pos m).le
        _ = (kMax m / kMin m) * fIMax m * m.gamma * (1 - Real.exp (-kMin m * t)) * dz := by
            ring
    linarith
  refine (Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    cInfty_def]
  ring

/-! ## Integrand Lipschitz Bound (`lem:ell`) -/

/-- Maximum compartment ceiling `M_max = max_i M_i(Z_max)` (`lem:ell`). -/
noncomputable def mMax (m : DecompressionModel G) [NeZero m.n] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (m.ceiling · m.zMax)

/-- Definitional equality for `mMax`. -/
theorem mMax_def (m : DecompressionModel G) [NeZero m.n] :
    mMax m = Finset.univ.sup' Finset.univ_nonempty (m.ceiling · m.zMax) := by rfl

/-- Upper bound on each ceiling on `[0, zMax]` by `mMax`. -/
theorem ceiling_le_mMax (m : DecompressionModel G) [NeZero m.n] (i : Fin m.n) {z : ℝ}
    (hz : z ≤ m.zMax) : m.ceiling i z ≤ mMax m :=
  (m.ceiling_mono i hz).trans (Finset.le_sup' (m.ceiling · m.zMax) (Finset.mem_univ i))

/-- Nonnegativity of `mMax`. -/
theorem mMax_pos (m : DecompressionModel G) [NeZero m.n] : 0 < mMax m :=
  (m.ceiling_pos ⟨0, NeZero.pos m.n⟩ le_rfl).trans_le
    (ceiling_le_mMax m ⟨0, NeZero.pos m.n⟩ m.hzMax)

/-- Ceiling depth slope `L_{M,i} = b_i * γ` (`lem:ell`). -/
def lM (m : DecompressionModel G) (i : Fin m.n) : ℝ := m.b i * m.gamma

/-- Definitional equality for `lM`. -/
theorem lM_def (m : DecompressionModel G) (i : Fin m.n) : lM m i = m.b i * m.gamma := by rfl

/-- Nonnegativity of `lM`. -/
theorem lM_pos (m : DecompressionModel G) (i : Fin m.n) : 0 < lM m i := by
  rw [lM_def]; exact mul_pos (m.hb_pos i) m.hgamma

/-- Explicit integrand Lipschitz constant `L_ℓ` (`lem:ell`). -/
noncomputable def lEll (m : DecompressionModel G) [Finite G] [NeZero m.n] (lam pBd : ℝ)
    (Lphi : Fin m.n → ℝ) : ℝ :=
  lam * max ((1 / mMin m) * ∑ i : Fin m.n, Lphi i)
    (∑ i : Fin m.n, Lphi i *
      (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2))

/-- Definitional equality for `lEll`. -/
theorem lEll_def (m : DecompressionModel G) [Finite G] [NeZero m.n] (lam pBd : ℝ)
    (Lphi : Fin m.n → ℝ) :
    lEll m lam pBd Lphi =
      lam * max ((1 / mMin m) * ∑ i : Fin m.n, Lphi i)
        (∑ i : Fin m.n, Lphi i *
          (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2)) := by rfl

/-- Nonnegativity of `lEll`. -/
theorem lEll_nonneg (m : DecompressionModel G) [Finite G] [NeZero m.n] {lam : ℝ} (hlam : 0 ≤ lam)
    (pBd : ℝ) {Lphi : Fin m.n → ℝ} (hLphi : ∀ i, 0 ≤ Lphi i) :
    0 ≤ lEll m lam pBd Lphi := by
  rw [lEll_def]
  refine mul_nonneg hlam (le_max_of_le_left (mul_nonneg (div_nonneg zero_le_one (mMin_pos m).le)
    (Finset.sum_nonneg fun i _ => hLphi i)))

/-- Joint Lipschitz bound for `onlineStageCost` (`lem:ell`): for `(z, P), (z̃, P̃) ∈ [0, Z_max] ×
[0, P̄]^n` and `g ∈ G`, `|ℓ(z, P, g) - ℓ(z̃, P̃, g)| ≤ L_ℓ (|z - z̃| + ‖P - P̃‖₁)`. -/
theorem onlineStageCost_lipschitz_box (m : DecompressionModel G) [Finite G] [NeZero m.n]
    {lam pBd : ℝ} (hlam : 0 ≤ lam) {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc 0 m.zMax) (hz₂ : z₂ ∈ Set.Icc 0 m.zMax)
    {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hP₁ : P₁ ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (hP₂ : P₂ ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd)) (g : G) :
    |onlineStageCost m lam z₁ P₁ g - onlineStageCost m lam z₂ P₂ g| ≤
      lEll m lam pBd Lphi * (|z₁ - z₂| + ∑ i : Fin m.n, |P₁ i - P₂ i|) := by
  rw [onlineStageCost_apply, onlineStageCost_apply,
    show 1 + lam * m.runningPenalty z₁ P₁ - (1 + lam * m.runningPenalty z₂ P₂) =
      lam * (m.runningPenalty z₁ P₁ - m.runningPenalty z₂ P₂) by ring,
    abs_mul, abs_of_nonneg hlam, vr_runningPenalty_val, vr_runningPenalty_val,
    ← Finset.sum_sub_distrib]
  have hcoord : ∀ i : Fin m.n,
      |m.phi i (m.normOversat i z₁ (P₁ i)) - m.phi i (m.normOversat i z₂ (P₂ i))| ≤
      Lphi i * (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2) *
        |z₁ - z₂| + Lphi i * (1 / mMin m) * |P₁ i - P₂ i| := by
    intro i
    have hs₁ : m.normOversat i z₁ (P₁ i) ∈ Set.Icc 0 (sBarOnBox m pBd) :=
      ⟨m.normOversat_nonneg i z₁ (P₁ i), normOversat_le_sBarOnBox m pBd i hz₁.1 hP₁⟩
    have hs₂ : m.normOversat i z₂ (P₂ i) ∈ Set.Icc 0 (sBarOnBox m pBd) :=
      ⟨m.normOversat_nonneg i z₂ (P₂ i), normOversat_le_sBarOnBox m pBd i hz₂.1 hP₂⟩
    have hphi := hLphi i _ _ hs₁ hs₂
    have hM1 := m.ceiling_pos i hz₁.1
    have hM2 := m.ceiling_pos i hz₂.1
    have hM1_ge : mMin m ≤ m.ceiling i z₁ := mMin_le_ceiling m i hz₁.1
    have hM2_ge : mMin m ≤ m.ceiling i z₂ := mMin_le_ceiling m i hz₂.1
    have hMdiff : m.ceiling i z₂ - m.ceiling i z₁ = lM m i * (z₂ - z₁) := by
      rw [vr_ceiling_val, vr_ceiling_val, vr_ambientPressure_val, vr_ambientPressure_val, lM_def]
      ring
    have hdiv_eq :
        (P₁ i - m.ceiling i z₁) / m.ceiling i z₁ - (P₂ i - m.ceiling i z₂) / m.ceiling i z₂ =
        (P₁ i - P₂ i) / m.ceiling i z₁ +
          P₂ i * (m.ceiling i z₂ - m.ceiling i z₁) / (m.ceiling i z₁ * m.ceiling i z₂) := by
      field_simp [hM1.ne', hM2.ne']; ring
    have hmax_le : |m.normOversat i z₁ (P₁ i) - m.normOversat i z₂ (P₂ i)| ≤
        |(P₁ i - m.ceiling i z₁) / m.ceiling i z₁ - (P₂ i - m.ceiling i z₂) / m.ceiling i z₂| :=
      by rw [vr_normOversat_val, vr_normOversat_val]
         exact (abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by simp)
    have hP2_bd : |P₂ i| ≤ pBarOnBox m pBd := by
      have hm := (ODE.mem_boxCube_iff.mp hP₂ i)
      rw [abs_of_nonneg hm.1]; exact hm.2
    have hmMin := mMin_pos m
    have hratio : |(P₁ i - P₂ i) / m.ceiling i z₁ +
        P₂ i * (m.ceiling i z₂ - m.ceiling i z₁) / (m.ceiling i z₁ * m.ceiling i z₂)| ≤
        (1 / mMin m) * |P₁ i - P₂ i| +
          (pBarOnBox m pBd * lM m i / (mMin m) ^ 2) * |z₁ - z₂| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hM1]
        refine (div_le_div_of_nonneg_left (abs_nonneg _) hmMin hM1_ge).trans (le_of_eq ?_)
        ring
      · rw [abs_div, abs_mul, abs_mul, abs_of_pos hM1, abs_of_pos hM2, hMdiff, abs_mul,
          abs_of_pos (lM_pos m i), abs_sub_comm z₂ z₁]
        have hnum : |P₂ i| * (lM m i * |z₁ - z₂|) ≤
            pBarOnBox m pBd * lM m i * |z₁ - z₂| := by
          calc |P₂ i| * (lM m i * |z₁ - z₂|)
              ≤ pBarOnBox m pBd * (lM m i * |z₁ - z₂|) :=
                mul_le_mul_of_nonneg_right hP2_bd
                  (mul_nonneg (lM_pos m i).le (abs_nonneg _))
            _ = pBarOnBox m pBd * lM m i * |z₁ - z₂| := by ring
        have hden : (mMin m) ^ 2 ≤ m.ceiling i z₁ * m.ceiling i z₂ := by
          nlinarith [hmMin, hM1_ge, hM2_ge]
        refine (div_le_div_of_nonneg_right hnum (mul_pos hM1 hM2).le).trans
          ((div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (pBarOnBox_nonneg m pBd) (lM_pos m i).le) (abs_nonneg _))
            (pow_pos hmMin 2) hden).trans (le_of_eq ?_))
        ring
    have hextra : pBarOnBox m pBd * lM m i / (mMin m) ^ 2 ≤
        lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2 := by
      have h1 : 0 ≤ lM m i / mMin m := div_nonneg (lM_pos m i).le hmMin.le
      have h2 : pBarOnBox m pBd * lM m i / (mMin m) ^ 2 ≤
          (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [(mMax_pos m).le, (lM_pos m i).le]
      linarith
    have hcomb := hphi.trans (mul_le_mul_of_nonneg_left (hmax_le.trans (hdiv_eq ▸ hratio))
      (hLphi_nn i))
    have hmul : Lphi i * ((1 / mMin m) * |P₁ i - P₂ i| +
        (pBarOnBox m pBd * lM m i / (mMin m) ^ 2) * |z₁ - z₂|) ≤
        Lphi i * (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2) *
          |z₁ - z₂| + Lphi i * (1 / mMin m) * |P₁ i - P₂ i| := by
      calc Lphi i * ((1 / mMin m) * |P₁ i - P₂ i| +
            (pBarOnBox m pBd * lM m i / (mMin m) ^ 2) * |z₁ - z₂|)
          ≤ Lphi i * ((1 / mMin m) * |P₁ i - P₂ i| +
            (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2) *
              |z₁ - z₂|) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hextra (abs_nonneg _))) (hLphi_nn i)
        _ = Lphi i * (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2) *
            |z₁ - z₂| + Lphi i * (1 / mMin m) * |P₁ i - P₂ i| := by ring
    exact hcomb.trans hmul
  have hsum : |∑ i : Fin m.n, (m.phi i (m.normOversat i z₁ (P₁ i)) -
      m.phi i (m.normOversat i z₂ (P₂ i)))| ≤
      (∑ i : Fin m.n, Lphi i *
        (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2)) * |z₁ - z₂| +
      ((1 / mMin m) * ∑ i : Fin m.n, Lphi i) * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
    have hstep := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hstep
    have hP_part : ∑ i : Fin m.n, Lphi i * (1 / mMin m) * |P₁ i - P₂ i| ≤
        ((1 / mMin m) * ∑ j : Fin m.n, Lphi j) * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : Lphi i ≤ ∑ j : Fin m.n, Lphi j :=
        Finset.single_le_sum (fun j _ => hLphi_nn j) (Finset.mem_univ i)
      calc Lphi i * (1 / mMin m) * |P₁ i - P₂ i|
          = (1 / mMin m * Lphi i) * |P₁ i - P₂ i| := by ring
        _ ≤ (1 / mMin m * ∑ j : Fin m.n, Lphi j) * |P₁ i - P₂ i| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one (mMin_pos m).le))
              (abs_nonneg _)
    exact hstep.trans (add_le_add le_rfl hP_part)
  let A : ℝ := (1 / mMin m) * ∑ i : Fin m.n, Lphi i
  let B : ℝ := ∑ i : Fin m.n, Lphi i *
    (lM m i / mMin m + (pBarOnBox m pBd + mMax m) * lM m i / (mMin m) ^ 2)
  have hbound : B * |z₁ - z₂| + A * ∑ i : Fin m.n, |P₁ i - P₂ i| ≤
      max A B * (|z₁ - z₂| + ∑ i : Fin m.n, |P₁ i - P₂ i|) := by
    have hA : A ≤ max A B := le_max_left A B
    have hB : B ≤ max A B := le_max_right A B
    nlinarith [abs_nonneg (z₁ - z₂), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      abs_nonneg (P₁ i - P₂ i)]
  rw [lEll_def]
  refine (mul_le_mul_of_nonneg_left (hsum.trans hbound) hlam).trans (le_of_eq ?_)
  ring

/-! ## Local Lipschitz Continuity of `V_λ` (`thm:Vlip`) -/

/-- Upper bound `F_max = ∑_i k_i (P̄ + F_I^max (P_surf + γ Z_max))` on the tissue ODE RHS
(`thm:Vlip`). -/
noncomputable def fMax (m : DecompressionModel G) [Finite G] (pBd : ℝ) : ℝ :=
  ∑ i : Fin m.n, m.rateConst i * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax))

/-- Definitional equality for `fMax`. -/
theorem fMax_def (m : DecompressionModel G) [Finite G] (pBd : ℝ) :
    fMax m pBd =
      ∑ i : Fin m.n, m.rateConst i * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) :=
  by rfl

/-- Nonnegativity of `fMax`. -/
theorem fMax_nonneg (m : DecompressionModel G) [Finite G] (pBd : ℝ) : 0 ≤ fMax m pBd := by
  rw [fMax_def]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (m.rateConst_pos i).le
    (add_nonneg (pBarOnBox_nonneg m pBd)
      (mul_nonneg (fIMax_nonneg m) (m.ambientPressure_pos m.hzMax).le))

/-- Depth Lipschitz coefficient `C_1` for `V_λ` (`thm:Vlip`). -/
noncomputable def vLipC1 (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (lam pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) : ℝ :=
  lEll m lam pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd +
    ellBarOnBox m lam pBd / m.zDotMax +
    lam * Lpsi * (cInfty m + fMax m pBd / m.zDotMax)

/-- Tissue pressure Lipschitz coefficient `C_2 = L_ℓ / k_min + λ L_Ψ` (`thm:Vlip`). -/
noncomputable def vLipC2 (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (lam pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) : ℝ :=
  lEll m lam pBd Lphi / kMin m + lam * Lpsi

/-- Definitional equality for `vLipC1`. -/
theorem vLipC1_def (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (lam pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) :
    vLipC1 m lam pBd Lpsi Lphi =
      lEll m lam pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd +
        ellBarOnBox m lam pBd / m.zDotMax +
        lam * Lpsi * (cInfty m + fMax m pBd / m.zDotMax) := by rfl

/-- Definitional equality for `vLipC2`. -/
theorem vLipC2_def (m : DecompressionModel G) [Finite G] [NeZero m.n]
    (lam pBd Lpsi : ℝ) (Lphi : Fin m.n → ℝ) :
    vLipC2 m lam pBd Lpsi Lphi = lEll m lam pBd Lphi / kMin m + lam * Lpsi := by rfl

private lemma residual_ascent_disp_le [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) (pBd : ℝ) {z0 : ℝ} (hz0 : z0 ∈ Set.Icc 0 m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (c : OnlineControl m z0) :
    ∑ i : Fin m.n, |c.tissueState P c.horizon i - P i| ≤ fMax m pBd * c.horizon := by
  let _ := hz0
  have hcoord : ∀ i : Fin m.n, |c.tissueState P c.horizon i - P i| ≤
      m.rateConst i * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) * c.horizon := by
    intro i
    rw [OnlineControl.tissueState_apply, vr_tissueCoord_val]
    set k := m.rateConst i
    have hk_pos : 0 < k := m.rateConst_pos i
    have hdiff_eq : (Real.exp (-k * c.horizon) * P i + k * (∫ s in (0 : ℝ)..c.horizon,
        Real.exp (-k * (c.horizon - s)) * c.drivingInput s)) - P i =
        k * (∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) * c.drivingInput s) -
          (1 - Real.exp (-k * c.horizon)) * P i := by ring
    have he_cont : Continuous fun s => Real.exp (-k * (c.horizon - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hftc : k * ∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) =
        1 - Real.exp (-k * c.horizon) := by
      rw [← intervalIntegral.integral_const_mul]
      have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => Real.exp (-k * (c.horizon - x)))
        (fun s _ => vr_hasDerivAt_exp_neg_mul k c.horizon s)
        ((he_cont.const_mul k).intervalIntegrable 0 c.horizon)
      simpa [sub_self, Real.exp_zero, sub_zero] using hev
    have hq_bd : ∀ s ∈ Set.Icc 0 c.horizon,
        |c.drivingInput s| ≤ fIMax m * (m.pSurf + m.gamma * m.zMax) := fun s hs => by
      have hz_s := c.hz_range s hs
      rw [OnlineControl.drivingInput_apply, vr_inspiredInert_val,
        abs_of_nonneg (mul_nonneg (m.inertFrac_nonneg _) (m.ambientPressure_sub_w_pos hz_s.1).le)]
      have hm1 := inertFrac_le_fIMax m (c.g s)
      have hm2 : m.ambientPressure (c.z s) - m.w ≤ m.pSurf + m.gamma * m.zMax := by
        have := m.ambientPressure_mono hz_s.2
        rw [vr_ambientPressure_val, vr_ambientPressure_val] at this
        rw [vr_ambientPressure_val]
        linarith [m.hw_pos]
      exact mul_le_mul hm1 hm2 (m.ambientPressure_sub_w_pos hz_s.1).le (fIMax_nonneg m)
    have hint_bd : |k * ∫ s in (0 : ℝ)..c.horizon,
        Real.exp (-k * (c.horizon - s)) * c.drivingInput s| ≤
        (1 - Real.exp (-k * c.horizon)) * (fIMax m * (m.pSurf + m.gamma * m.zMax)) := by
      rw [abs_mul, abs_of_pos hk_pos]
      have hnorm : |∫ s in (0 : ℝ)..c.horizon,
          Real.exp (-k * (c.horizon - s)) * c.drivingInput s| ≤
          ∫ s in (0 : ℝ)..c.horizon,
            (fIMax m * (m.pSurf + m.gamma * m.zMax)) * Real.exp (-k * (c.horizon - s)) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le c.hhorizon
          (Eventually.of_forall fun s hs => ?_)
          (he_cont.continuousOn.const_mul _).intervalIntegrable
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hq_bd s (Set.Ioc_subset_Icc_self hs)) (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul] at hnorm
      calc k * |∫ s in (0 : ℝ)..c.horizon,
              Real.exp (-k * (c.horizon - s)) * c.drivingInput s|
          ≤ k * ((fIMax m * (m.pSurf + m.gamma * m.zMax)) *
              ∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s))) :=
            mul_le_mul_of_nonneg_left hnorm hk_pos.le
        _ = (fIMax m * (m.pSurf + m.gamma * m.zMax)) *
              (k * ∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s))) := by ring
        _ = (1 - Real.exp (-k * c.horizon)) * (fIMax m * (m.pSurf + m.gamma * m.zMax)) := by
            rw [hftc]; ring
    have hP_bd : |(1 - Real.exp (-k * c.horizon)) * P i| ≤
        (1 - Real.exp (-k * c.horizon)) * pBarOnBox m pBd := by
      have hexp : 0 ≤ 1 - Real.exp (-k * c.horizon) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [c.hhorizon]))
      have hm := ODE.mem_boxCube_iff.mp hP i
      rw [abs_mul, abs_of_nonneg hexp, abs_of_nonneg hm.1]
      exact mul_le_mul_of_nonneg_left hm.2 hexp
    have hone_sub : 1 - Real.exp (-k * c.horizon) ≤ k * c.horizon := by
      linarith [Real.add_one_le_exp (-k * c.horizon)]
    have htot := (abs_sub _ _).trans (add_le_add hint_bd hP_bd)
    rw [hdiff_eq]
    calc |k * (∫ s in (0 : ℝ)..c.horizon, Real.exp (-k * (c.horizon - s)) * c.drivingInput s) -
            (1 - Real.exp (-k * c.horizon)) * P i|
        ≤ (1 - Real.exp (-k * c.horizon)) *
            (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) := by linarith
      _ ≤ (k * c.horizon) * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) :=
          mul_le_mul_of_nonneg_right hone_sub
            (add_nonneg (pBarOnBox_nonneg m pBd)
              (mul_nonneg (fIMax_nonneg m) (m.ambientPressure_pos m.hzMax).le))
      _ = k * (pBarOnBox m pBd + fIMax m * (m.pSurf + m.gamma * m.zMax)) * c.horizon := by ring
  rw [fMax_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hcoord i

private lemma vr_stage_integral_diff_le [Finite G]
    (m : DecompressionModel G) [NeZero m.n] {lam pBd : ℝ} (hlam : 0 ≤ lam)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {T zRes : ℝ} (hT : 0 ≤ T) (hT_hor : T ≤ tHorOnBox m lam pBd) (hzRes_nn : 0 ≤ zRes)
    {z₁ z₂ : ℝ → ℝ} {g : ℝ → G} {P₁_path P₂_path : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hz₁_rng : ∀ t ∈ Set.Icc 0 T, z₁ t ∈ Set.Icc 0 m.zMax)
    (hz₂_rng : ∀ t ∈ Set.Icc 0 T, z₂ t ∈ Set.Icc 0 m.zMax)
    (hz_diff : ∀ t ∈ Set.Icc 0 T, |z₁ t - z₂ t| ≤ zRes)
    (hi₁ : IntervalIntegrable (fun t => onlineStageCost m lam (z₁ t) (P₁_path t) (g t)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun t => onlineStageCost m lam (z₂ t) (P₂_path t) (g t)) volume 0 T)
    (hP₁_t : ∀ t ∈ Set.Icc 0 T, P₁_path t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (hP₂_t : ∀ t ∈ Set.Icc 0 T, P₂_path t ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd))
    (hP_diff : ∀ t ∈ Set.Icc 0 T, ∑ i : Fin m.n, |P₁_path t i - P₂_path t i| ≤
      Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
        cInfty m * (1 - Real.exp (-kMin m * t)) * zRes) :
    (∫ t in (0 : ℝ)..T, onlineStageCost m lam (z₁ t) (P₁_path t) (g t)) -
      (∫ t in (0 : ℝ)..T, onlineStageCost m lam (z₂ t) (P₂_path t) (g t)) ≤
      lEll m lam pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd * zRes +
        (lEll m lam pBd Lphi / kMin m) * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  let g_bnd : ℝ → ℝ := fun t => lEll m lam pBd Lphi *
    (zRes + (Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
      cInfty m * (1 - Real.exp (-kMin m * t)) * zRes))
  have he_cont : Continuous fun t => Real.exp (-kMin m * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hg_int : IntervalIntegrable g_bnd volume 0 T :=
    ((continuous_const.add ((he_cont.mul continuous_const).add
      ((continuous_const.sub he_cont).const_mul _ |>.mul continuous_const))).const_mul _
      ).intervalIntegrable 0 T
  have hmono := intervalIntegral.integral_mono_on hT (hi₁.sub hi₂) hg_int fun t ht => by
    have hlip := onlineStageCost_lipschitz_box m hlam hLphi_nn hLphi (hz₁_rng t ht)
      (hz₂_rng t ht) (hP₁_t t ht) (hP₂_t t ht) (g t)
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hz_diff t ht) (hP_diff t ht)) (lEll_nonneg m hlam pBd hLphi_nn)))
  have hftc_exp : ∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t) =
      (1 - Real.exp (-kMin m * T)) / kMin m := by
    have hd : ∀ s, HasDerivAt (fun x => -Real.exp (-kMin m * x) / kMin m)
        (Real.exp (-kMin m * s)) s := fun s => by
      have h1 : HasDerivAt (fun x => -kMin m * x) (-kMin m) s := by
        convert (hasDerivAt_id' s).const_mul (-kMin m) using 1; ring
      convert (h1.exp.neg.div_const (kMin m)) using 1
      field_simp [(kMin_pos m).ne']
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (he_cont.intervalIntegrable 0 T)
    rw [hev, mul_zero, Real.exp_zero]; ring
  have hexp_int_le : ∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t) ≤ 1 / kMin m := by
    rw [hftc_exp]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) (kMin_pos m).le
  have h1m_int_le : ∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t)) ≤ tHorOnBox m lam pBd := by
    have hle1 : ∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t)) ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hT
        ((continuous_const.sub he_cont).intervalIntegrable 0 T) intervalIntegrable_const
        fun t _ => sub_le_self 1 (Real.exp_pos _).le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle1
    exact hle1.trans hT_hor
  have hg_eval : ∫ t in (0 : ℝ)..T, g_bnd t =
      lEll m lam pBd Lphi * (zRes * T +
        (∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t)) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
        cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes) := by
    have ha1 : IntervalIntegrable (fun _ : ℝ => zRes) volume 0 T := intervalIntegrable_const
    have ha2 : IntervalIntegrable
        (fun t => Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P₁ i - P₂ i|) volume 0 T :=
      (he_cont.mul continuous_const).intervalIntegrable 0 T
    have ha3 : IntervalIntegrable
        (fun t => cInfty m * (1 - Real.exp (-kMin m * t)) * zRes) volume 0 T :=
      (((continuous_const.sub he_cont).const_mul _).mul continuous_const).intervalIntegrable 0 T
    dsimp only [g_bnd]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha1 (ha2.add ha3),
      intervalIntegral.integral_add ha2 ha3, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_mul_const]
    have hconst3 : ∫ t in (0 : ℝ)..T, cInfty m * (1 - Real.exp (-kMin m * t)) * zRes =
        cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes := by
      rw [show (fun t => cInfty m * (1 - Real.exp (-kMin m * t)) * zRes) =
        fun t => (cInfty m * zRes) * (1 - Real.exp (-kMin m * t)) from by ext t; ring,
        intervalIntegral.integral_const_mul]; ring
    rw [hconst3]; ring_nf
  have h_sum_nn : 0 ≤ ∑ i : Fin m.n, |P₁ i - P₂ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht1 : zRes * T ≤ zRes * tHorOnBox m lam pBd := mul_le_mul_of_nonneg_left hT_hor hzRes_nn
  have ht2 : (∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t)) * ∑ i : Fin m.n, |P₁ i - P₂ i| ≤
      (1 / kMin m) * ∑ i : Fin m.n, |P₁ i - P₂ i| :=
    mul_le_mul_of_nonneg_right hexp_int_le h_sum_nn
  have ht3 : cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes ≤
      cInfty m * tHorOnBox m lam pBd * zRes :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m_int_le (cInfty_nonneg m)) hzRes_nn
  have hinner : zRes * T +
      (∫ t in (0 : ℝ)..T, Real.exp (-kMin m * t)) * ∑ i : Fin m.n, |P₁ i - P₂ i| +
      cInfty m * (∫ t in (0 : ℝ)..T, (1 - Real.exp (-kMin m * t))) * zRes ≤
      (1 + cInfty m) * tHorOnBox m lam pBd * zRes +
        (1 / kMin m) * ∑ i : Fin m.n, |P₁ i - P₂ i| := by linarith
  refine hmono.trans ((hg_eval ▸ mul_le_mul_of_nonneg_left hinner
    (lEll_nonneg m hlam pBd hLphi_nn)).trans (le_of_eq ?_))
  ring

private lemma onlineValue_one_sided_le_of_robust [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) (hz' : z' ∈ Set.Icc 0 m.zMax) (hzz' : z ≤ z')
    {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob : ∀ ε > 0, ∃ c : OnlineControl m z,
      c.cost lam P ≤ onlineValue m lam z P + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (c.z t + (z' - z)) (c.g t)) :
    onlineValue m lam z' P' - onlineValue m lam z P ≤
      vLipC1 m lam pBd Lpsi Lphi * |z' - z| + vLipC2 m lam pBd Lpsi Lphi * ∑ i, |P' i - P i| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc_opt, hc_hor, hc_feas⟩ := hrob ε hε
  let zRes : ℝ := z' - z
  have hzRes_nn : 0 ≤ zRes := sub_nonneg.mpr hzz'
  have hzRes_bd : zRes ∈ Set.Icc 0 m.zMax := ⟨hzRes_nn, by linarith [hz.1, hz'.2]⟩
  have hz_shift : ∀ t ∈ Set.Icc 0 c.horizon, c.z t + zRes ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨by linarith [(c.hz_range t ht).1, hzRes_nn], by
      have := c.z_antitoneOn (Set.left_mem_Icc.mpr c.hhorizon) ht ht.1
      rw [c.hz_start] at this
      linarith [hz'.2]⟩
  have hfirst : ∀ t ∈ Set.Ico 0 c.horizon, 0 < c.z t + zRes := fun t ht =>
    add_pos_of_pos_of_nonneg (c.hz_first_hit t ht) hzRes_nn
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
      hz_first_hit := hfirst,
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
    change c.z c.horizon + zRes = zRes
    rw [c.hz_end, zero_add]
  let tail' : OnlineControl m (arcPrefix.z c.horizon) := harc_z_end ▸ tail
  let cNew : OnlineControl m z' := arcPrefix.concat tail'
  have hP_box : P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
    boxCube_subset_pBarOnBox m pBd hP
  have hP'_box : P' ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
    boxCube_subset_pBarOnBox m pBd hP'
  have hP'_nn : P' ∈ ODE.nonnegOrthant (Fin m.n) := fun i => (ODE.mem_boxCube_iff.mp hP'_box i).1
  have hval_le : onlineValue m lam z' P' ≤ cNew.cost lam P' :=
    onlineValue_le_cost hlam hP'_nn cNew
  let Qend' := arcPrefix.tissueState P' c.horizon
  let Qend := c.tissueState P c.horizon
  have hcost_concat : cNew.cost lam P' =
      (∫ t in (0 : ℝ)..c.horizon,
        onlineStageCost m lam (arcPrefix.z t) (arcPrefix.tissueState P' t) (arcPrefix.g t)) +
      tail'.cost lam Qend' :=
    arcPrefix.concat_cost tail' lam P'
  have htail_helper : ∀ (y : ℝ) (hy : y = zRes),
      (hy ▸ tail : OnlineControl m y).cost lam Qend' =
      (∫ t in (0 : ℝ)..tail.horizon,
        onlineStageCost m lam (tail.z t) (tail.tissueState Qend' t) (tail.g t)) +
      lam * m.psi (tail.tissueState Qend' tail.horizon) := by
    rintro _ rfl; exact tail.cost_apply lam Qend'
  have htail_eq := htail_helper (arcPrefix.z c.horizon) harc_z_end
  have hQend'_box : Qend' ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
    onlineArc_tissueState_mem_box arcPrefix pBd hP'_box (Set.right_mem_Icc.mpr c.hhorizon)
  have hQend_box : Qend ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
    onlineControl_tissueState_mem_box c pBd hP_box (Set.right_mem_Icc.mpr c.hhorizon)
  have htail_term_box : tail.tissueState Qend' tail.horizon ∈
      ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd) :=
    onlineControl_tissueState_mem_box tail pBd hQend'_box (Set.right_mem_Icc.mpr tail.hhorizon)
  have htail_int : ∫ t in (0 : ℝ)..tail.horizon,
      onlineStageCost m lam (tail.z t) (tail.tissueState Qend' t) (tail.g t) ≤
      ellBarOnBox m lam pBd / m.zDotMax * zRes := by
    have hmono := intervalIntegral.integral_mono_on tail.hhorizon
      (tail.stageCost_intervalIntegrable lam Qend') intervalIntegrable_const fun t ht =>
      onlineStageCost_le_ellBarOnBox m hlam pBd (tail.hz_range t ht).1
        (onlineControl_tissueState_mem_box tail pBd hQend'_box ht) (tail.g t)
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, htail_hor]
    exact le_of_eq (by ring)
  have htail_disp : ∑ i : Fin m.n, |tail.tissueState Qend' tail.horizon i - Qend' i| ≤
      fMax m pBd / m.zDotMax * zRes := by
    have hd := residual_ascent_disp_le m pBd hzRes_bd hQend'_box tail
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
  have hflow_bound : ∀ t ∈ Set.Icc 0 c.horizon,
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
  have hQend_diff : ∑ i : Fin m.n, |Qend' i - Qend i| ≤
      ∑ i : Fin m.n, |P' i - P i| + cInfty m * zRes := by
    have hfl := hflow_bound c.horizon (Set.right_mem_Icc.mpr c.hhorizon)
    have hexp_le : Real.exp (-kMin m * c.horizon) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(kMin_pos m).le, c.hhorizon])
    have h1 : Real.exp (-kMin m * c.horizon) * ∑ i : Fin m.n, |P' i - P i| ≤
        ∑ i : Fin m.n, |P' i - P i| :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hexp_le
    have h2 : cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes ≤ cInfty m * zRes := by
      calc cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes
          ≤ cInfty m * 1 * zRes :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (cInfty_nonneg m))
              hzRes_nn
        _ = cInfty m * zRes := by ring
    dsimp only [Qend', Qend]
    linarith
  have hpsi_diff : lam * m.psi (tail.tissueState Qend' tail.horizon) - lam * m.psi Qend ≤
      lam * Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
        (lam * Lpsi) * ∑ i : Fin m.n, |P' i - P i| := by
    have h1 := hLpsi _ htail_term_box _ hQend_box
    have htri : ∑ i : Fin m.n, |tail.tissueState Qend' tail.horizon i - Qend i| ≤
        ∑ i : Fin m.n, |tail.tissueState Qend' tail.horizon i - Qend' i| +
        ∑ i : Fin m.n, |Qend' i - Qend i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
    have htot := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add htail_disp hQend_diff)) hLpsi_nn))
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left htot hlam).trans (le_of_eq ?_)
    ring
  have hint_diff := vr_stage_integral_diff_le m hlam hLphi_nn hLphi c.hhorizon hc_hor hzRes_nn
    hz_shift c.hz_range (fun t _ => by rw [add_sub_cancel_left, abs_of_nonneg hzRes_nn])
    (arcPrefix.stageCost_intervalIntegrable lam P') (c.stageCost_intervalIntegrable lam P)
    (fun t ht => onlineArc_tissueState_mem_box arcPrefix pBd hP'_box ht)
    (fun t ht => onlineControl_tissueState_mem_box c pBd hP_box ht) hflow_bound
  rw [OnlineControl.cost_apply] at hc_opt
  have hsum_rhs : (lEll m lam pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd * zRes +
      (lEll m lam pBd Lphi / kMin m) * ∑ i : Fin m.n, |P' i - P i|) +
      (ellBarOnBox m lam pBd / m.zDotMax * zRes) +
      (lam * Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
        (lam * Lpsi) * ∑ i : Fin m.n, |P' i - P i|) =
      vLipC1 m lam pBd Lpsi Lphi * |z' - z| +
        vLipC2 m lam pBd Lpsi Lphi * ∑ i : Fin m.n, |P' i - P i| := by
    rw [vLipC1_def, vLipC2_def, abs_of_nonneg hzRes_nn]; ring
  dsimp only [Qend', Qend] at hcost_concat htail_eq hpsi_diff
  linarith

private lemma vr_isFeasibleGas_between {m : DecompressionModel G} {g : G} {z₁ z₂ y : ℝ}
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

private def vr_clampExit (zEx dz y : ℝ) : ℝ := min y (max zEx (y - dz))

private lemma vr_clampExit_bounds {zEx dz y : ℝ} (hzEx : 0 ≤ zEx) (hdz : 0 ≤ dz) (hy : 0 ≤ y) :
    max 0 (y - dz) ≤ vr_clampExit zEx dz y ∧ vr_clampExit zEx dz y ≤ y ∧
    |vr_clampExit zEx dz y - y| ≤ dz := by
  dsimp only [vr_clampExit]
  have hlo : max 0 (y - dz) ≤ min y (max zEx (y - dz)) :=
    le_min (max_le hy (by linarith)) (max_le_max_right _ hzEx)
  have hhi : min y (max zEx (y - dz)) ≤ y := min_le_left _ _
  have hsub : y - dz ≤ min y (max zEx (y - dz)) :=
    le_min (by linarith) (le_max_right _ _)
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma vr_clampExit_lip (zEx dz x y : ℝ) :
    |vr_clampExit zEx dz x - vr_clampExit zEx dz y| ≤ |x - y| := by
  dsimp only [vr_clampExit]
  have h1 : |max zEx (x - dz) - max zEx (y - dz)| ≤ |x - y| :=
    (abs_max_sub_max_le_max zEx (x - dz) zEx (y - dz)).trans
      (max_le (by simp) (by rw [show x - dz - (y - dz) = x - y by ring]))
  exact (abs_min_sub_min_le_max x (max zEx (x - dz)) y (max zEx (y - dz))).trans
    (max_le le_rfl h1)

private lemma vr_hasDerivAt_zero_of_lip {f g : ℝ → ℝ} {t : ℝ} (hd : HasDerivAt f 0 t)
    (hlip : ∀ s, |g s - g t| ≤ |f s - f t|) : HasDerivAt g 0 t := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  refine squeeze_zero_norm (fun s => ?_) (by simpa only [norm_zero] using hd.norm)
  simp only [slope_def_field, Real.norm_eq_abs, abs_div]
  exact div_le_div_of_nonneg_right (hlip s) (abs_nonneg _)

private lemma vr_level_neg_deriv_null {f : ℝ → ℝ} {T L d : ℝ}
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
        have h1 := hf_anti hm1 hmu (hu_gt k).le
        have h2 := hf_anti hmu hm2 (hu_lt k).le
        linarith [ht₁.2.1, ht₂.2.1]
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

private lemma onlineValue_down_le_of_robust_ge_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' : ℝ} (hz : z ∈ Set.Icc m.zExit m.zMax) (_hz' : z' ∈ Set.Icc m.zExit m.zMax)
    (hzz' : z ≤ z') {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob : ∀ ε > 0, ∃ c : OnlineControl m z',
      c.cost lam P' ≤ onlineValue m lam z' P' + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t - (z' - z))) (c.g t)) :
    onlineValue m lam z P - onlineValue m lam z' P' ≤
      vLipC1 m lam pBd Lpsi Lphi * |z - z'| + vLipC2 m lam pBd Lpsi Lphi * ∑ i, |P i - P' i| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc_opt, hc_hor, hc_feas⟩ := hrob ε hε
  let zRes : ℝ := z' - z
  have hzRes_nn : 0 ≤ zRes := sub_nonneg.mpr hzz'
  let zCl : ℝ → ℝ := fun t => vr_clampExit m.zExit zRes (c.z t)
  have hcl_lip : LipschitzOnWith m.zDotMax.toNNReal zCl (Set.Icc 0 c.horizon) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq]
    exact (vr_clampExit_lip m.zExit zRes (c.z t₁) (c.z t₂)).trans
      (Real.dist_eq (c.z t₁) (c.z t₂) ▸ c.z_lipschitzOnWith.dist_le_mul t₁ ht₁ t₂ ht₂)
  have hcl_bnds : ∀ t ∈ Set.Icc 0 c.horizon,
      max 0 (c.z t - zRes) ≤ zCl t ∧ zCl t ≤ c.z t ∧ |zCl t - c.z t| ≤ zRes := fun t ht =>
    vr_clampExit_bounds m.hzExit_pos.le hzRes_nn (c.hz_range t ht).1
  have hcl_rng : ∀ t ∈ Set.Icc 0 c.horizon, zCl t ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨(le_max_left 0 _).trans (hcl_bnds t ht).1, (hcl_bnds t ht).2.1.trans (c.hz_range t ht).2⟩
  have h0_null : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hT_null : ∀ᵐ t : ℝ, t ≠ c.horizon := by simp [ae_iff, measure_singleton]
  have hB1 := vr_level_neg_deriv_null (L := m.zExit) c.z_antitoneOn (neg_lt_zero.mpr m.hzDotMax)
  have hB2 := vr_level_neg_deriv_null (L := m.zExit + zRes) c.z_antitoneOn
    (neg_lt_zero.mpr m.hzDotMax)
  have hcl_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
      (HasDerivAt zCl (deriv zCl t) t ∧ deriv zCl t ∈ ({0, -m.zDotMax} : Set ℝ)) ∧
      (0 < zCl t → zCl t < m.zExit → deriv zCl t = -m.zDotMax) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp c.hz_rate,
      (ae_restrict_iff' measurableSet_Icc).mp c.hz_exit, h0_null, hT_null, hB1, hB2] with t
      hrate hex ht0 htT hnB1 hnB2 hm
    obtain ⟨hd, hmem⟩ := hrate hm
    have ht_ioo : t ∈ Set.Ioo 0 c.horizon := ⟨lt_of_le_of_ne hm.1 ht0.symm, lt_of_le_of_ne hm.2 htT⟩
    have hcont : ContinuousAt c.z t :=
      (c.z_continuousOn t hm).continuousAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
    rcases hmem with hd0 | hdneg
    · have hd0' : HasDerivAt c.z 0 t := hd0 ▸ hd
      have hdc : HasDerivAt zCl 0 t := vr_hasDerivAt_zero_of_lip hd0' fun s =>
        vr_clampExit_lip m.zExit zRes (c.z s) (c.z t)
      refine ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inl rfl⟩, fun hp hlt => ?_⟩
      have hcz_lt : c.z t < m.zExit := by
        dsimp only [zCl, vr_clampExit] at hlt
        exact lt_of_not_ge fun hge => not_lt.mpr (le_min hge (le_max_left _ _)) hlt
      have hcz_pos : 0 < c.z t := c.hz_first_hit t ⟨hm.1, ht_ioo.2⟩
      have := hex hm hcz_pos hcz_lt
      linarith [m.hzDotMax]
    · have hd_val : deriv c.z t = -m.zDotMax := Set.mem_singleton_iff.mp hdneg
      have hd' : HasDerivAt c.z (-m.zDotMax) t := hd_val ▸ hd
      have hne1 : c.z t ≠ m.zExit := fun he => hnB1 ⟨ht_ioo, he, hd'⟩
      have hne2 : c.z t ≠ m.zExit + zRes := fun he => hnB2 ⟨ht_ioo, he, hd'⟩
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have hev : zCl =ᶠ[𝓝 t] c.z := by
          filter_upwards [(tendsto_order.1 hcont.tendsto).2 m.zExit hlt1] with s hs
          dsimp only [zCl, vr_clampExit]
          exact min_eq_left (hs.le.trans (le_max_left _ _))
        have hdc := hd'.congr_of_eventuallyEq hev
        exact ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inr rfl⟩, fun _ _ => hdc.deriv⟩
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · have hev : zCl =ᶠ[𝓝 t] fun _ => m.zExit := by
            filter_upwards [(tendsto_order.1 hcont.tendsto).1 m.zExit hgt1,
              (tendsto_order.1 hcont.tendsto).2 (m.zExit + zRes) hlt2] with s hs1 hs2
            dsimp only [zCl, vr_clampExit]
            rw [max_eq_left (by linarith), min_eq_right hs1.le]
          have hdc := (hasDerivAt_const t m.zExit).congr_of_eventuallyEq hev
          refine ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inl rfl⟩, fun _ hlt => ?_⟩
          dsimp only [zCl, vr_clampExit] at hlt
          exact absurd hlt (not_lt.mpr (le_min hgt1.le (le_max_left _ _)))
        · have hev : zCl =ᶠ[𝓝 t] fun s => c.z s - zRes := by
            filter_upwards [(tendsto_order.1 hcont.tendsto).1 (m.zExit + zRes) hgt2] with s hs
            dsimp only [zCl, vr_clampExit]
            rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          have hdc := (hd'.sub_const zRes).congr_of_eventuallyEq hev
          refine ⟨⟨hdc.deriv.symm ▸ hdc, hdc.deriv ▸ Or.inr rfl⟩, fun _ hlt => ?_⟩
          exact hdc.deriv
  let cNew : OnlineControl m z :=
    { horizon := c.horizon,
      hhorizon := c.hhorizon,
      z := zCl,
      hz_ac := (Set.uIcc_of_le c.hhorizon ▸ hcl_lip).absolutelyContinuousOnInterval,
      hz_range := hcl_rng,
      hz_start := by
        dsimp only [zCl, vr_clampExit]; rw [c.hz_start]
        rw [max_eq_right (by dsimp only [zRes]; linarith [hz.1]),
          min_eq_right (by linarith [hzRes_nn])]
        dsimp only [zRes]; ring,
      hz_end := by
        dsimp only [zCl, vr_clampExit]; rw [c.hz_end]
        exact min_eq_left (m.hzExit_pos.le.trans (le_max_left _ _)),
      hz_first_hit := fun t ht => by
        dsimp only [zCl, vr_clampExit]
        exact lt_min (c.hz_first_hit t ht) (m.hzExit_pos.trans_le (le_max_left _ _)),
      hz_rate := hcl_deriv.mono fun _ h => h.1,
      hz_exit := hcl_deriv.mono fun _ h => h.2,
      g := c.g,
      hg_meas := c.hg_meas,
      hg_feas := by
        filter_upwards [hc_feas, c.hg_feas, ae_restrict_mem measurableSet_Icc] with t hlo hhi ht
        exact vr_isFeasibleGas_between (hcl_bnds t ht).1 (hcl_bnds t ht).2.1 hlo hhi }
  have hP_box := boxCube_subset_pBarOnBox m pBd hP
  have hP'_box := boxCube_subset_pBarOnBox m pBd hP'
  have hP_nn : P ∈ ODE.nonnegOrthant (Fin m.n) := fun i => (ODE.mem_boxCube_iff.mp hP_box i).1
  have hval_le : onlineValue m lam z P ≤ cNew.cost lam P := onlineValue_le_cost hlam hP_nn cNew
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
      ∑ i : Fin m.n, |cNew.tissueState P t i - c.tissueState P' t i| ≤
      Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P i - P' i| +
        cInfty m * (1 - Real.exp (-kMin m * t)) * zRes := fun t ht => by
    rw [OnlineControl.tissueState_def, OnlineControl.tissueState_def,
      show cNew.drivingInput = fun s => m.inspiredInert (c.g s) (cNew.z s) from
        funext cNew.drivingInput_def,
      show c.drivingInput = fun s => m.inspiredInert (c.g s) (c.z s) from
        funext c.drivingInput_def]
    exact onlineFlow_l1_bound m ht hq_cNew hq_c
      (fun s hs => (hcl_bnds s ⟨hs.1, hs.2.trans ht.2⟩).2.2) P P'
  have hint_diff := vr_stage_integral_diff_le m hlam hLphi_nn hLphi c.hhorizon hc_hor hzRes_nn
    cNew.hz_range c.hz_range (fun t ht => (hcl_bnds t ht).2.2)
    (cNew.stageCost_intervalIntegrable lam P) (c.stageCost_intervalIntegrable lam P')
    (fun t ht => onlineControl_tissueState_mem_box cNew pBd hP_box ht)
    (fun t ht => onlineControl_tissueState_mem_box c pBd hP'_box ht) hflow_cl
  have hterm_diff :
      lam * m.psi (cNew.tissueState P c.horizon) - lam * m.psi (c.tissueState P' c.horizon) ≤
      lam * Lpsi * cInfty m * zRes + (lam * Lpsi) * ∑ i : Fin m.n, |P i - P' i| := by
    have ht_end : c.horizon ∈ Set.Icc 0 c.horizon := Set.right_mem_Icc.mpr c.hhorizon
    have hfl := hflow_cl c.horizon ht_end
    have hexp_le : Real.exp (-kMin m * c.horizon) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(kMin_pos m).le, c.hhorizon])
    have h1_sum : Real.exp (-kMin m * c.horizon) * ∑ i : Fin m.n, |P i - P' i| ≤
        ∑ i : Fin m.n, |P i - P' i| :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hexp_le
    have h2_res : cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes ≤ cInfty m * zRes := by
      calc cInfty m * (1 - Real.exp (-kMin m * c.horizon)) * zRes
          ≤ cInfty m * 1 * zRes :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (cInfty_nonneg m))
              hzRes_nn
        _ = cInfty m * zRes := by ring
    have hQ_diff : ∑ i : Fin m.n, |cNew.tissueState P c.horizon i -
        c.tissueState P' c.horizon i| ≤ ∑ i : Fin m.n, |P i - P' i| + cInfty m * zRes := by
      linarith
    have h1 := hLpsi _ (onlineControl_tissueState_mem_box cNew pBd hP_box ht_end)
      _ (onlineControl_tissueState_mem_box c pBd hP'_box ht_end)
    have htot := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hQ_diff hLpsi_nn))
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left htot hlam).trans (le_of_eq ?_)
    ring
  have hextra_nn : 0 ≤ ellBarOnBox m lam pBd / m.zDotMax * zRes +
      lam * Lpsi * (fMax m pBd / m.zDotMax) * zRes :=
    add_nonneg (mul_nonneg (div_nonneg (ellBarOnBox_nonneg m hlam pBd) m.hzDotMax.le) hzRes_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg hlam hLpsi_nn)
        (div_nonneg (fMax_nonneg m pBd) m.hzDotMax.le)) hzRes_nn)
  have hcost_new : cNew.cost lam P =
      (∫ t in (0 : ℝ)..c.horizon,
        onlineStageCost m lam (cNew.z t) (cNew.tissueState P t) (cNew.g t)) +
      lam * m.psi (cNew.tissueState P c.horizon) := cNew.cost_apply lam P
  rw [OnlineControl.cost_apply] at hc_opt
  have hsum_rhs : (lEll m lam pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd * zRes +
      (lEll m lam pBd Lphi / kMin m) * ∑ i : Fin m.n, |P i - P' i|) +
      (lam * Lpsi * cInfty m * zRes + (lam * Lpsi) * ∑ i : Fin m.n, |P i - P' i|) +
      (ellBarOnBox m lam pBd / m.zDotMax * zRes +
        lam * Lpsi * (fMax m pBd / m.zDotMax) * zRes) =
      vLipC1 m lam pBd Lpsi Lphi * |z - z'| +
        vLipC2 m lam pBd Lpsi Lphi * ∑ i : Fin m.n, |P i - P' i| := by
    rw [abs_sub_comm z z', abs_of_nonneg hzRes_nn, vLipC1_def, vLipC2_def]; ring
  linarith

/-- Every admissible `OnlineControl` starting at `z₀ ∈ [0, z_exit)` strictly below `z_exit`
descends at `-ż_max` without holds and surfaces at time `z₀ / ż_max` (`ass:kin`, `thm:Vlip`). -/
theorem onlineControl_below_zExit_affine [MeasurableSpace G] {m : DecompressionModel G}
    {z0 : ℝ} (hz0_nn : 0 ≤ z0) (hz0_lt : z0 < m.zExit) (c : OnlineControl m z0) :
    c.horizon = z0 / m.zDotMax ∧ ∀ t ∈ Set.Icc 0 c.horizon, c.z t = z0 - m.zDotMax * t := by
  have hT_null : ∀ᵐ t : ℝ, t ≠ c.horizon := by simp [ae_iff, measure_singleton]
  have hdrv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 c.horizon), deriv c.z s = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp c.hz_exit, hT_null] with s hex hne hs
    have hs_ico : s ∈ Set.Ico 0 c.horizon := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
    have hle : c.z s ≤ z0 := (c.z_antitoneOn ⟨le_rfl, c.hhorizon⟩ hs hs.1).trans_eq c.hz_start
    exact hex hs (c.hz_first_hit s hs_ico) (hle.trans_lt hz0_lt)
  have haff : ∀ t ∈ Set.Icc 0 c.horizon, c.z t = z0 - m.zDotMax * t := fun t ht => by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 c.horizon :=
      Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le c.hhorizon ▸ Set.Icc_subset_Icc_right ht.2
    have hftc : ∫ s in (0 : ℝ)..t, deriv c.z s = c.z t - c.z 0 :=
      (c.hz_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp c.hz_rate] with s hs hm
        exact (hs ⟨(Set.uIcc_of_le ht.1 ▸ Set.uIoc_subset_uIcc hm).1,
          (Set.uIcc_of_le ht.1 ▸ Set.uIoc_subset_uIcc hm).2.trans ht.2⟩).1)
    have hcon : ∫ s in (0 : ℝ)..t, deriv c.z s = ∫ _s in (0 : ℝ)..t, (-m.zDotMax) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdrv] with s hs hm
      exact hs ⟨hm.1.le, hm.2.trans ht.2⟩
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, c.hz_start] at hftc
    linarith
  have _ := hz0_nn
  have hend := haff c.horizon ⟨c.hhorizon, le_rfl⟩
  rw [c.hz_end] at hend
  exact ⟨(eq_div_iff m.hzDotMax.ne').mpr (by linarith), haff⟩

private lemma onlineValue_down_le_of_robust_lt_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z z' : ℝ} (hz : z ∈ Set.Ico 0 m.zExit) (hz' : z' ∈ Set.Ico 0 m.zExit)
    (hzz' : z ≤ z') {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob : ∀ ε > 0, ∃ c : OnlineControl m z',
      c.cost lam P' ≤ onlineValue m lam z' P' + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t - (z' - z))) (c.g t)) :
    onlineValue m lam z P - onlineValue m lam z' P' ≤
      vLipC1 m lam pBd Lpsi Lphi * |z - z'| + vLipC2 m lam pBd Lpsi Lphi * ∑ i, |P i - P' i| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc_opt, hc_hor, hc_feas⟩ := hrob ε hε
  obtain ⟨hc_T, hc_aff⟩ := onlineControl_below_zExit_affine hz'.1 hz'.2 c
  let zRes : ℝ := z' - z
  have hzRes_nn : 0 ≤ zRes := sub_nonneg.mpr hzz'
  let Thit : ℝ := z / m.zDotMax
  have hThit_nn : 0 ≤ Thit := div_nonneg hz.1 m.hzDotMax.le
  have hThit_le : Thit ≤ c.horizon := hc_T ▸ div_le_div_of_nonneg_right hzz' m.hzDotMax.le
  have hThit_hor : Thit ≤ tHorOnBox m lam pBd := hThit_le.trans hc_hor
  let zSub : ℝ → ℝ := fun t => z - m.zDotMax * t
  have hderiv_sub : ∀ t, HasDerivAt zSub (-m.zDotMax) t := fun t =>
    ((hasDerivAt_const t z).sub ((hasDerivAt_id' t).const_mul m.zDotMax)).congr_deriv (by ring)
  have hlip_sub : LipschitzWith m.zDotMax.toNNReal zSub :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le]
      simpa only [zSub, show z - m.zDotMax * x - (z - m.zDotMax * y) = -m.zDotMax * (x - y) by ring,
        abs_mul, abs_neg, abs_of_pos m.hzDotMax] using le_rfl
  have hzSub_rng : ∀ t ∈ Set.Icc 0 Thit, zSub t ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 m.hzDotMax.le).trans_eq
      (mul_div_cancel₀ z m.hzDotMax.ne')),
     (sub_le_self z (mul_nonneg m.hzDotMax.le ht.1)).trans (hz.2.le.trans m.hzExit_le)⟩
  let cSub : OnlineControl m z :=
    { horizon := Thit,
      hhorizon := hThit_nn,
      z := zSub,
      hz_ac := hlip_sub.lipschitzOnWith.absolutelyContinuousOnInterval,
      hz_range := hzSub_rng,
      hz_start := by simp [zSub],
      hz_end := by dsimp only [zSub, Thit]; rw [mul_div_cancel₀ _ m.hzDotMax.ne', sub_self],
      hz_first_hit := fun t ht => sub_pos.mpr
        ((mul_lt_mul_of_pos_left ht.2 m.hzDotMax).trans_eq (mul_div_cancel₀ z m.hzDotMax.ne')),
      hz_rate := Eventually.of_forall fun t =>
        ⟨(hderiv_sub t).deriv.symm ▸ hderiv_sub t, (hderiv_sub t).deriv ▸ Or.inr rfl⟩,
      hz_exit := Eventually.of_forall fun t _ _ => (hderiv_sub t).deriv,
      g := c.g,
      hg_meas := c.hg_meas,
      hg_feas := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Icc_subset_Icc_right hThit_le) hc_feas,
          ae_restrict_mem measurableSet_Icc] with t hf ht
        have hcz : c.z t - zRes = zSub t := by
          rw [hc_aff t ⟨ht.1, ht.2.trans hThit_le⟩]; dsimp only [zSub, zRes]; ring
        rwa [hcz, max_eq_right (hzSub_rng t ht).1] at hf }
  have hP_box := boxCube_subset_pBarOnBox m pBd hP
  have hP'_box := boxCube_subset_pBarOnBox m pBd hP'
  have hP_nn : P ∈ ODE.nonnegOrthant (Fin m.n) := fun i => (ODE.mem_boxCube_iff.mp hP_box i).1
  have hval_le : onlineValue m lam z P ≤ cSub.cost lam P := onlineValue_le_cost hlam hP_nn cSub
  have hz_diff_sub : ∀ t ∈ Set.Icc 0 Thit, |cSub.z t - c.z t| ≤ zRes := fun t ht => by
    change |zSub t - c.z t| ≤ zRes
    rw [hc_aff t ⟨ht.1, ht.2.trans hThit_le⟩,
      show zSub t - (z' - m.zDotMax * t) = -zRes by dsimp only [zSub, zRes]; ring,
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
      ∑ i : Fin m.n, |cSub.tissueState P t i - c.tissueState P' t i| ≤
      Real.exp (-kMin m * t) * ∑ i : Fin m.n, |P i - P' i| +
        cInfty m * (1 - Real.exp (-kMin m * t)) * zRes := fun t ht => by
    rw [OnlineControl.tissueState_def, OnlineControl.tissueState_def,
      show cSub.drivingInput = fun s => m.inspiredInert (c.g s) (cSub.z s) from
        funext cSub.drivingInput_def,
      show c.drivingInput = fun s => m.inspiredInert (c.g s) (c.z s) from
        funext c.drivingInput_def]
    exact onlineFlow_l1_bound m ht hq_cSub hq_c_sub
      (fun s hs => hz_diff_sub s ⟨hs.1, hs.2.trans ht.2⟩) P P'
  have hint_pref := vr_stage_integral_diff_le m hlam hLphi_nn hLphi hThit_nn hThit_hor hzRes_nn
    cSub.hz_range (fun t ht => c.hz_range t ⟨ht.1, ht.2.trans hThit_le⟩) hz_diff_sub
    (cSub.stageCost_intervalIntegrable lam P)
    ((c.stageCost_intervalIntegrable lam P').mono_set hsub_u)
    (fun t ht => onlineControl_tissueState_mem_box cSub pBd hP_box ht)
    (fun t ht => onlineControl_tissueState_mem_box c pBd hP'_box ⟨ht.1, ht.2.trans hThit_le⟩)
    hflow_sub
  have hsplit := c.cost_split lam P' Thit hThit_nn hThit_le
  let cTail := c.tail Thit hThit_nn hThit_le
  have hcTail_hor : cTail.horizon = zRes / m.zDotMax := by
    rw [OnlineControl.tail_horizon, hc_T]; dsimp only [Thit, zRes]; ring
  have hcTail_int_nn : 0 ≤ ∫ s in (0 : ℝ)..cTail.horizon,
      onlineStageCost m lam (cTail.z s) (cTail.tissueState (c.tissueState P' Thit) s)
        (cTail.g s) :=
    intervalIntegral.integral_nonneg cTail.hhorizon fun s _ =>
      onlineStageCost_nonneg m hlam _ _ _
  have hc_end_eq : cTail.tissueState (c.tissueState P' Thit) cTail.horizon =
      c.tissueState P' c.horizon := by
    rw [OnlineControl.tail_horizon, c.tail_tissueState Thit hThit_nn hThit_le P'
      (Set.right_mem_Icc.mpr (sub_nonneg.mpr hThit_le)), add_sub_cancel]
  have htail_disp : ∑ i : Fin m.n,
      |c.tissueState P' c.horizon i - c.tissueState P' Thit i| ≤
      fMax m pBd / m.zDotMax * zRes := by
    have hz_Thit : c.z Thit ∈ Set.Icc 0 m.zMax := c.hz_range Thit ⟨hThit_nn, hThit_le⟩
    have hd := residual_ascent_disp_le m pBd hz_Thit
      (onlineControl_tissueState_mem_box c pBd hP'_box ⟨hThit_nn, hThit_le⟩) cTail
    rw [hc_end_eq] at hd
    refine hd.trans ?_
    rw [hcTail_hor]
    exact le_of_eq (by ring)
  have hThit_diff : ∑ i : Fin m.n,
      |cSub.tissueState P Thit i - c.tissueState P' Thit i| ≤
      ∑ i : Fin m.n, |P i - P' i| + cInfty m * zRes := by
    have hfl := hflow_sub Thit (Set.right_mem_Icc.mpr hThit_nn)
    have hexp_le : Real.exp (-kMin m * Thit) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(kMin_pos m).le, hThit_nn])
    have h1_sum : Real.exp (-kMin m * Thit) * ∑ i : Fin m.n, |P i - P' i| ≤
        ∑ i : Fin m.n, |P i - P' i| :=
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
      lam * m.psi (cSub.tissueState P Thit) - lam * m.psi (c.tissueState P' c.horizon) ≤
      lam * Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
        (lam * Lpsi) * ∑ i : Fin m.n, |P i - P' i| := by
    have htri : ∑ i : Fin m.n, |cSub.tissueState P Thit i - c.tissueState P' c.horizon i| ≤
        ∑ i : Fin m.n, |cSub.tissueState P Thit i - c.tissueState P' Thit i| +
        ∑ i : Fin m.n, |c.tissueState P' c.horizon i - c.tissueState P' Thit i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        (abs_sub_le _ (c.tissueState P' Thit i) _).trans_eq
          (by rw [abs_sub_comm (c.tissueState P' Thit i)])
    have h1 := hLpsi (cSub.tissueState P Thit) (onlineControl_tissueState_mem_box cSub pBd hP_box
        (Set.right_mem_Icc.mpr hThit_nn))
      _ (onlineControl_tissueState_mem_box c pBd hP'_box (Set.right_mem_Icc.mpr c.hhorizon))
    have htot := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add hThit_diff htail_disp)) hLpsi_nn))
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left htot hlam).trans (le_of_eq ?_)
    ring
  have hextra_nn : 0 ≤ ellBarOnBox m lam pBd / m.zDotMax * zRes :=
    mul_nonneg (div_nonneg (ellBarOnBox_nonneg m hlam pBd) m.hzDotMax.le) hzRes_nn
  have hcTail_cost : cTail.cost lam (c.tissueState P' Thit) =
      (∫ s in (0 : ℝ)..cTail.horizon,
        onlineStageCost m lam (cTail.z s) (cTail.tissueState (c.tissueState P' Thit) s)
          (cTail.g s)) + lam * m.psi (c.tissueState P' c.horizon) := by
    rw [OnlineControl.cost_apply, hc_end_eq]
  have hcSub_cost : cSub.cost lam P =
      (∫ t in (0 : ℝ)..Thit, onlineStageCost m lam (cSub.z t) (cSub.tissueState P t) (cSub.g t)) +
      lam * m.psi (cSub.tissueState P Thit) := cSub.cost_apply lam P
  rw [hsplit, hcTail_cost] at hc_opt
  have hsum_rhs : (lEll m lam pBd Lphi * (1 + cInfty m) * tHorOnBox m lam pBd * zRes +
      (lEll m lam pBd Lphi / kMin m) * ∑ i : Fin m.n, |P i - P' i|) +
      (lam * Lpsi * (cInfty m + fMax m pBd / m.zDotMax) * zRes +
        (lam * Lpsi) * ∑ i : Fin m.n, |P i - P' i|) +
      (ellBarOnBox m lam pBd / m.zDotMax * zRes) =
      vLipC1 m lam pBd Lpsi Lphi * |z - z'| +
        vLipC2 m lam pBd Lpsi Lphi * ∑ i : Fin m.n, |P i - P' i| := by
    rw [abs_sub_comm z z', abs_of_nonneg hzRes_nn, vLipC1_def, vLipC2_def]; ring
  linarith

/-- Existence of an `ε`-optimal `OnlineControl` whose horizon is uniformly bounded by
`tHorOnBox m lam pBd` (`sec:online-dpp`, `thm:Vlip`). -/
theorem exists_onlineControl_eps_optimal_le_tHor [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam z pBd ε : ℝ} (hlam : 0 ≤ lam) (hz : z ∈ Set.Icc 0 m.zMax)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBd) (hε : 0 < ε) :
    ∃ c : OnlineControl m z,
      c.cost lam P ≤ onlineValue m lam z P + ε ∧ c.horizon ≤ tHorOnBox m lam pBd := by
  have hP_box := boxCube_subset_pBarOnBox m pBd hP
  have hP_nn : P ∈ ODE.nonnegOrthant (Fin m.n) := fun i => (ODE.mem_boxCube_iff.mp hP_box i).1
  rcases lt_or_ge (onlineValue m lam z P) (tHorOnBox m lam pBd) with hlt | hge
  · let δ := min ε (tHorOnBox m lam pBd - onlineValue m lam z P)
    have hδ_pos : 0 < δ := lt_min hε (sub_pos.mpr hlt)
    obtain ⟨c, hc⟩ := exists_onlineControl_eps_optimal m hlam hz.1 hz.2 hP_nn hδ_pos
    exact ⟨c, hc.trans (add_le_add le_rfl (min_le_left _ _)),
      (c.horizon_le_cost hlam hP_nn).trans (hc.trans (by
        linarith [min_le_right ε (tHorOnBox m lam pBd - onlineValue m lam z P)]))⟩
  · obtain ⟨c0, hc0_hor, _⟩ := exists_noHold_onlineControl m hz
    have hc0_cost : c0.cost lam P ≤ tHorOnBox m lam pBd := by
      rw [OnlineControl.cost_apply]
      have hint_le : ∫ t in (0 : ℝ)..c0.horizon,
          onlineStageCost m lam (c0.z t) (c0.tissueState P t) (c0.g t) ≤
          ellBarOnBox m lam pBd * tNd m z := by
        simpa [hc0_hor, tNd_def, mul_comm] using intervalIntegral.integral_mono_on c0.hhorizon
          (c0.stageCost_intervalIntegrable lam P) intervalIntegrable_const fun t ht =>
          onlineStageCost_le_ellBarOnBox m hlam pBd (c0.hz_range t ht).1
            (onlineControl_tissueState_mem_box c0 pBd hP_box ht) (c0.g t)
      have hpsi_le := mul_le_mul_of_nonneg_left (le_psiBarOnBox m pBd
        (onlineControl_tissueState_mem_box c0 pBd hP_box
          (Set.right_mem_Icc.mpr c0.hhorizon))) hlam
      exact (add_le_add hint_le hpsi_le).trans (ellBar_tNd_le_tHor m hlam hz.2)
    have hc0_le_tHor : c0.horizon ≤ tHorOnBox m lam pBd := by
      rw [hc0_hor]
      have h1 : z / m.zDotMax ≤ m.zMax / m.zDotMax :=
        div_le_div_of_nonneg_right hz.2 m.hzDotMax.le
      have h2 : 1 * (m.zMax / m.zDotMax) ≤ ellBarOnBox m lam pBd * (m.zMax / m.zDotMax) :=
        mul_le_mul_of_nonneg_right (one_le_ellBarOnBox m hlam pBd)
          (div_nonneg m.hzMax m.hzDotMax.le)
      have h3 : 0 ≤ lam * psiBarOnBox m pBd := mul_nonneg hlam (psiBarOnBox_nonneg m pBd)
      rw [tHorOnBox_def]; linarith
    exact ⟨c0, hc0_cost.trans (hge.trans (le_add_of_nonneg_right hε.le)), hc0_le_tHor⟩

/-- **Piecewise Lipschitz continuity of `V_λ` above `z_exit` (`thm:Vlip`)**: for states in
`[z_exit, Z_max] × [0, P_bd]^n` satisfying robust feasibility along complete comparison
trajectories, `|V_λ(z₁, P₁) - V_λ(z₂, P₂)| ≤ C_1 |z₁ - z₂| + C_2 ‖P₁ - P₂‖₁`. -/
theorem onlineValue_lipschitz_of_robustFeasibility_ge_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc m.zExit m.zMax) (hz₂ : z₂ ∈ Set.Icc m.zExit m.zMax)
    {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hP₁ : P₁ ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP₂ : P₂ ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob₁₂ : ∀ ε > 0, ∃ c : OnlineControl m z₁,
      c.cost lam P₁ ≤ onlineValue m lam z₁ P₁ + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z₂ - z₁))) (c.g t))
    (hrob₂₁ : ∀ ε > 0, ∃ c : OnlineControl m z₂,
      c.cost lam P₂ ≤ onlineValue m lam z₂ P₂ + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z₁ - z₂))) (c.g t)) :
    |onlineValue m lam z₁ P₁ - onlineValue m lam z₂ P₂| ≤
      vLipC1 m lam pBd Lpsi Lphi * |z₁ - z₂| +
        vLipC2 m lam pBd Lpsi Lphi * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
  wlog h12 : z₁ ≤ z₂ generalizing z₁ z₂ P₁ P₂
  · rw [abs_sub_comm, abs_sub_comm z₁ z₂, show ∑ i : Fin m.n, |P₁ i - P₂ i| =
        ∑ i : Fin m.n, |P₂ i - P₁ i| from Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
    exact this hz₂ hz₁ hP₂ hP₁ hrob₂₁ hrob₁₂ (le_of_not_ge h12)
  have hz₁' : z₁ ∈ Set.Icc 0 m.zMax := ⟨m.hzExit_pos.le.trans hz₁.1, hz₁.2⟩
  have hz₂' : z₂ ∈ Set.Icc 0 m.zMax := ⟨m.hzExit_pos.le.trans hz₂.1, hz₂.2⟩
  have hA := onlineValue_one_sided_le_of_robust m hlam hLpsi_nn hLpsi hLphi_nn hLphi
    hz₁' hz₂' h12 hP₁ hP₂ fun ε hε => by
      obtain ⟨c, hc1, hc2, hc3⟩ := hrob₁₂ ε hε
      refine ⟨c, hc1, hc2, ?_⟩
      filter_upwards [hc3, ae_restrict_mem measurableSet_Icc] with t hf ht
      rwa [max_eq_right (add_nonneg (c.hz_range t ht).1 (sub_nonneg.mpr h12))] at hf
  have hB := onlineValue_down_le_of_robust_ge_zExit m hlam hLpsi_nn hLpsi hLphi_nn hLphi
    hz₁ hz₂ h12 hP₁ hP₂ fun ε hε => by
      obtain ⟨c, hc1, hc2, hc3⟩ := hrob₂₁ ε hε
      exact ⟨c, hc1, hc2, by simpa only [show c.z _ - (z₂ - z₁) = c.z _ + (z₁ - z₂) by ring]
        using hc3⟩
  rw [abs_sub_comm z₂ z₁, show ∑ i : Fin m.n, |P₂ i - P₁ i| = ∑ i : Fin m.n, |P₁ i - P₂ i| from
    Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _] at hA
  exact abs_sub_le_iff.mpr ⟨hB, hA⟩

/-- **Piecewise Lipschitz continuity of `V_λ` below `z_exit` (`thm:Vlip`)**: for states in
`[0, z_exit) × [0, P_bd]^n` satisfying robust feasibility along complete comparison
trajectories, `|V_λ(z₁, P₁) - V_λ(z₂, P₂)| ≤ C_1 |z₁ - z₂| + C_2 ‖P₁ - P₂‖₁`. -/
theorem onlineValue_lipschitz_of_robustFeasibility_lt_zExit [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) [NeZero m.n]
    {lam pBd Lpsi : ℝ} (hlam : 0 ≤ lam) (hLpsi_nn : 0 ≤ Lpsi)
    (hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBarOnBox m pBd),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {Lphi : Fin m.n → ℝ} (hLphi_nn : ∀ i, 0 ≤ Lphi i)
    (hLphi : ∀ i (s₁ s₂ : ℝ), s₁ ∈ Set.Icc 0 (sBarOnBox m pBd) →
      s₂ ∈ Set.Icc 0 (sBarOnBox m pBd) → |m.phi i s₁ - m.phi i s₂| ≤ Lphi i * |s₁ - s₂|)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Ico 0 m.zExit) (hz₂ : z₂ ∈ Set.Ico 0 m.zExit)
    {P₁ P₂ : EuclideanSpace ℝ (Fin m.n)}
    (hP₁ : P₁ ∈ ODE.boxCube (Fin m.n) 0 pBd) (hP₂ : P₂ ∈ ODE.boxCube (Fin m.n) 0 pBd)
    (hrob₁₂ : ∀ ε > 0, ∃ c : OnlineControl m z₁,
      c.cost lam P₁ ≤ onlineValue m lam z₁ P₁ + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z₂ - z₁))) (c.g t))
    (hrob₂₁ : ∀ ε > 0, ∃ c : OnlineControl m z₂,
      c.cost lam P₂ ≤ onlineValue m lam z₂ P₂ + ε ∧ c.horizon ≤ tHorOnBox m lam pBd ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 c.horizon),
        m.IsFeasibleGas (max 0 (c.z t + (z₁ - z₂))) (c.g t)) :
    |onlineValue m lam z₁ P₁ - onlineValue m lam z₂ P₂| ≤
      vLipC1 m lam pBd Lpsi Lphi * |z₁ - z₂| +
        vLipC2 m lam pBd Lpsi Lphi * ∑ i : Fin m.n, |P₁ i - P₂ i| := by
  wlog h12 : z₁ ≤ z₂ generalizing z₁ z₂ P₁ P₂
  · rw [abs_sub_comm, abs_sub_comm z₁ z₂, show ∑ i : Fin m.n, |P₁ i - P₂ i| =
        ∑ i : Fin m.n, |P₂ i - P₁ i| from Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
    exact this hz₂ hz₁ hP₂ hP₁ hrob₂₁ hrob₁₂ (le_of_not_ge h12)
  have hz₁' : z₁ ∈ Set.Icc 0 m.zMax := ⟨hz₁.1, hz₁.2.le.trans m.hzExit_le⟩
  have hz₂' : z₂ ∈ Set.Icc 0 m.zMax := ⟨hz₂.1, hz₂.2.le.trans m.hzExit_le⟩
  have hA := onlineValue_one_sided_le_of_robust m hlam hLpsi_nn hLpsi hLphi_nn hLphi
    hz₁' hz₂' h12 hP₁ hP₂ fun ε hε => by
      obtain ⟨c, hc1, hc2, hc3⟩ := hrob₁₂ ε hε
      refine ⟨c, hc1, hc2, ?_⟩
      filter_upwards [hc3, ae_restrict_mem measurableSet_Icc] with t hf ht
      rwa [max_eq_right (add_nonneg (c.hz_range t ht).1 (sub_nonneg.mpr h12))] at hf
  have hB := onlineValue_down_le_of_robust_lt_zExit m hlam hLpsi_nn hLpsi hLphi_nn hLphi
    hz₁ hz₂ h12 hP₁ hP₂ fun ε hε => by
      obtain ⟨c, hc1, hc2, hc3⟩ := hrob₂₁ ε hε
      exact ⟨c, hc1, hc2, by simpa only [show c.z _ - (z₂ - z₁) = c.z _ + (z₁ - z₂) by ring]
        using hc3⟩
  rw [abs_sub_comm z₂ z₁, show ∑ i : Fin m.n, |P₂ i - P₁ i| = ∑ i : Fin m.n, |P₁ i - P₂ i| from
    Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _] at hA
  exact abs_sub_le_iff.mpr ⟨hB, hA⟩

end

end Papers.arxiv_2510_17551
