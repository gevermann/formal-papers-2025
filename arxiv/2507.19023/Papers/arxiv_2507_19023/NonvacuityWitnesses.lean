module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2507_19023.Defs
public import Papers.arxiv_2507_19023.FractionalBarrier
public import Papers.arxiv_2507_19023.SingularModulus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2507_19023.NonlinearModulus
import Papers.arxiv_2507_19023.NonlinearPVModulus
import Papers.arxiv_2507_19023.RnModulus
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Non-Vacuity Witnesses for Euclidean Nonlocal Modulus of Continuity Theorems

Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all four positive Euclidean
modulus-of-continuity theorems in Andrews and Chen, *Modulus of continuity for solutions of
non-local heat equations* (`arXiv:2507.19023v5`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2507_19023.thm_modulus_Rn_hypotheses_nonempty`: joint non-vacuity witness for
  `\label{thm_modulus_Rn}` (`nonlocal_modulus_of_continuity_Rn`).
* `Papers.arxiv_2507_19023.thm_pv_modulus_Rn_hypotheses_nonempty`: joint non-vacuity witness for
  `\label{thm:pv_modulus_continuity}` (`nonlocal_pv_modulus_of_continuity_Rn`) with
  `fracKernel 0 (1 / 2)`.
* `Papers.arxiv_2507_19023.thm_mod_cont_nonlin_hypotheses_nonempty`: joint non-vacuity witness for
  `\label{thm_mod_cont_nonlin}` (`nonlocal_nonlinear_modulus_of_continuity_Rn`) with a genuinely
  nonlinear `q`.
* `Papers.arxiv_2507_19023.thm_nonlinear_pv_hypotheses_nonempty`: joint non-vacuity witness for
  the Section 4 Remark (`nonlocal_nonlinear_pv_modulus_of_continuity_Rn`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter Metric
open scoped Topology

section WitnessBuildingBlocks

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private def eFin1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma hmp_fin1 : MeasurePreserving eFin1 volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma reducedKernel_fin0 {K : EuclideanSpace ℝ (Fin 1) → ℝ} (w : ℝ) :
    reducedKernel K w = K (WithLp.toLp 2 (fun _ ↦ w)) := by
  rw [reducedKernel_def]
  have hconst : (fun p : EuclideanSpace ℝ (Fin 0) ↦
      K (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i))) =
      fun _ ↦ K (WithLp.toLp 2 (fun _ ↦ w)) := by
    ext p
    congr 1
    exact congrArg (WithLp.toLp 2) (funext fun i ↦ by fin_cases i; rfl)
  have hpre := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at hpre
  have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 :=
    hpre.trans (Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ)))
  rw [hconst, integral_const, smul_eq_mul]
  simp [Measure.real, hvol]

private def phiW (r _t : ℝ) : ℝ := 1 - Real.exp (-r)

private def phiWOdd (r : ℝ) : ℝ := oddExtension (fun ξ ↦ 1 - Real.exp (-ξ)) r

private lemma phiW_cont : ContinuousOn (Function.uncurry phiW) (Ici 0 ×ˢ Ici 0) :=
  (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg)).continuousOn

private lemma phiW_zero (t : ℝ) : phiW 0 t = 0 := by
  simp [phiW]

private lemma phiW_le_one (r t : ℝ) : phiW r t ≤ 1 := by
  dsimp [phiW]; linarith [Real.exp_pos (-r)]

private lemma phiW_hasDerivAt (r t : ℝ) : HasDerivAt (fun ξ ↦ phiW ξ t) (Real.exp (-r)) r := by
  have hd : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ)) (Real.exp (-r) * (-1)) r :=
    (hasDerivAt_neg r).exp
  refine (hd.const_sub (1 : ℝ)).congr_deriv ?_
  ring

private lemma phiW_tendsto_one (t : ℝ) :
    Tendsto (fun r ↦ oddExtension (fun ξ ↦ phiW ξ t) r) atTop (𝓝 1) := by
  have hexp : Tendsto (fun r : ℝ ↦ 1 - Real.exp (-r)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact (oddExtension_of_nonneg (fun ξ ↦ phiW ξ t) hr).symm

private lemma phiWOdd_hasDerivAt (r : ℝ) : HasDerivAt phiWOdd (Real.exp (-|r|)) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hd : HasDerivAt (fun x : ℝ ↦ -(1 - Real.exp x)) (Real.exp r) r :=
      ((Real.hasDerivAt_exp r).const_sub (1 : ℝ)).neg.congr_deriv (by ring)
    have heq : (fun x : ℝ ↦ -(1 - Real.exp x)) =ᶠ[𝓝 r] phiWOdd := by
      filter_upwards [Iio_mem_nhds hr] with x hx
      dsimp [phiWOdd]
      rw [oddExtension_of_neg _ hx, neg_neg]
    have h1 := hd.congr_of_eventuallyEq heq.symm
    rwa [show Real.exp r = Real.exp (-|r|) by rw [abs_of_neg hr, neg_neg]] at h1
  · have hd0 : HasDerivWithinAt (fun ξ ↦ 1 - Real.exp (-ξ)) 1 (Ici 0) 0 := by
      simpa [phiW] using (phiW_hasDerivAt 0 0).hasDerivWithinAt
    have h0 := hasDerivAt_oddExtension hd0 (by simp)
    change HasDerivAt (oddExtension (fun ξ ↦ 1 - Real.exp (-ξ))) (Real.exp (-|0|)) 0
    simpa using h0
  · have heq : (fun x : ℝ ↦ phiW x 0) =ᶠ[𝓝 r] phiWOdd := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      dsimp [phiWOdd, phiW]
      exact (oddExtension_of_nonneg (fun ξ ↦ 1 - Real.exp (-ξ)) hx.le).symm
    have h1 := (phiW_hasDerivAt r 0).congr_of_eventuallyEq heq.symm
    rwa [show Real.exp (-r) = Real.exp (-|r|) by rw [abs_of_pos hr]] at h1

private lemma phiWOdd_c11 :
    Differentiable ℝ phiWOdd ∧ LocallyLipschitzOn univ (deriv phiWOdd) := by
  refine ⟨fun r ↦ (phiWOdd_hasDerivAt r).differentiableAt, ?_⟩
  have hderiv_eq : deriv phiWOdd = fun r ↦ Real.exp (-|r|) :=
    funext fun r ↦ (phiWOdd_hasDerivAt r).deriv
  rw [hderiv_eq]
  have hnonneg_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ b - a :=
    fun a b ha hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x := fun x ↦ by
          simpa using (hasDerivAt_neg x).exp
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.exp (-t))
          (fun x ↦ -Real.exp (-x)) hlt
          (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
        have hξ_nn : 0 ≤ ξ := ha.trans hξ.1.le
        have hexp_le : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hξ_nn)
        have hdiff : Real.exp (-a) - Real.exp (-b) = Real.exp (-ξ) * (b - a) := by
          rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
          linarith
        rw [hdiff, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hab))]
        nlinarith [sub_nonneg.mpr hab]
  have hlip : LipschitzWith 1 (fun r : ℝ ↦ Real.exp (-|r|)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have habs : |Real.exp (-|x|) - Real.exp (-|y|)| ≤ abs (|x| - |y|) := by
      rcases le_total |x| |y| with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
        exact hnonneg_lip |x| |y| (abs_nonneg x) hxy
      · rw [abs_sub_comm (Real.exp (-|x|)), abs_sub_comm |x|, abs_of_nonpos (sub_nonpos.mpr hyx),
          neg_sub]
        exact hnonneg_lip |y| |x| (abs_nonneg y) hyx
    exact habs.trans (abs_abs_sub_abs_le_abs_sub x y)
  exact hlip.locallyLipschitz.locallyLipschitzOn

private lemma phiWOdd_symmDiff_nonpos {s : ℝ} (hs : 0 < s) (w : ℝ) :
    phiWOdd (s + w) + phiWOdd (s - w) - 2 * phiW s 0 ≤ 0 := by
  have hnonneg : ∀ u ≥ 0, phiWOdd (s + u) + phiWOdd (s - u) - 2 * phiW s 0 ≤ 0 := fun u hu ↦ by
    have hsu_nn : 0 ≤ s + u := add_nonneg hs.le hu
    rcases le_or_gt u s with hus | hsu
    · have hsmu_nn : 0 ≤ s - u := sub_nonneg.mpr hus
      dsimp [phiWOdd, phiW]
      rw [oddExtension_of_nonneg _ hsu_nn, oddExtension_of_nonneg _ hsmu_nn]
      have hsq : 2 - Real.exp u - Real.exp (-u) =
          -(Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
        have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; ring_nf
        have h2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
          rw [← Real.exp_add]; ring_nf
        have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      have he1 : Real.exp (-(s + u)) = Real.exp (-s) * Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(s - u)) = Real.exp (-s) * Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      rw [he1, he2]
      have hfac : 1 - Real.exp (-s) * Real.exp (-u) + (1 - Real.exp (-s) * Real.exp u) -
          2 * (1 - Real.exp (-s)) = Real.exp (-s) * (2 - Real.exp u - Real.exp (-u)) := by ring
      rw [hfac, hsq]
      nlinarith [Real.exp_pos (-s), sq_nonneg (Real.exp (u / 2) - Real.exp (-(u / 2)))]
    · have hsmu_neg : s - u < 0 := sub_neg.mpr hsu
      dsimp [phiWOdd, phiW]
      rw [oddExtension_of_nonneg _ hsu_nn, oddExtension_of_neg _ hsmu_neg]
      have he1 : Real.exp (-(s + u)) = Real.exp (s - u) * (Real.exp (-s) * Real.exp (-s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(-(s - u))) = Real.exp (s - u) := by ring_nf
      rw [he1, he2, show 1 - Real.exp (s - u) * (Real.exp (-s) * Real.exp (-s)) +
          -(1 - Real.exp (s - u)) - 2 * (1 - Real.exp (-s)) =
          (1 - Real.exp (-s)) * (Real.exp (s - u) * (1 + Real.exp (-s)) - 2) by ring]
      have h1_es : 0 < 1 - Real.exp (-s) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
      have h_esu : Real.exp (s - u) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hsu)
      have h_1plus : 1 + Real.exp (-s) < 2 := by
        linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)]
      have hprod : Real.exp (s - u) * (1 + Real.exp (-s)) ≤ 2 := by
        nlinarith [Real.exp_pos (s - u)]
      nlinarith
  rcases le_total 0 w with hw | hw
  · exact hnonneg w hw
  · simpa [sub_eq_add_neg, add_comm] using hnonneg (-w) (neg_nonneg.mpr hw)

private lemma nonlocalOp_reducedKernel_phiW_nonpos {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ) (hρ_int : Integrable ρ) (s t : ℝ) (hs : 0 < s) :
    nonlocalOp Set.univ (reducedKernel ρ)
      (fun w ↦ oddExtension (fun ξ ↦ phiW ξ t) w) s ≤ 0 := by
  have hodd_eq : (fun w ↦ oddExtension (fun ξ ↦ phiW ξ t) w) = phiWOdd := rfl
  rw [hodd_eq, nonlocalOp_def, setIntegral_univ]
  have hshift : (∫ x : ℝ, reducedKernel ρ (x - s) * (phiWOdd x - phiWOdd s)) =
      ∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s) := by
    rw [← (measurePreserving_add_left (volume : Measure ℝ) s).integral_comp'
      (f := MeasurableEquiv.addLeft s)]
    simp [MeasurableEquiv.addLeft]
  rw [hshift]
  have hint : Integrable (fun w ↦ reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s)) :=
    integrable_reducedKernel_mul_sub_of_bdd hρ hρ_int
      phiWOdd_c11.1.continuous.measurable (Mf := 1)
      (oddExtension_abs_le fun r hr ↦ by
        rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)])]
        exact phiW_le_one r 0) s
  let negMap : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hint_neg : Integrable (fun w ↦ reducedKernel ρ w * (phiWOdd (s - w) - phiWOdd s)) := by
    refine ((negMap.measurePreserving.integrable_comp_emb
      negMap.toHomeomorph.measurableEmbedding).mpr hint).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hn : negMap w = -w := rfl
    dsimp only [Function.comp_apply]
    rw [hn, reducedKernel_neg hρ w, ← sub_eq_add_neg]
  have heq_neg : (∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s)) =
      ∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s - w) - phiWOdd s) := by
    rw [← negMap.measurePreserving.integral_comp negMap.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    have hn : negMap w = -w := rfl
    dsimp only
    rw [hn, reducedKernel_neg hρ w, ← sub_eq_add_neg]
  have hsum : 2 * ∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s) =
      ∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s + w) + phiWOdd (s - w) - 2 * phiW s 0) := by
    calc 2 * ∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s)
        = (∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s)) +
            (∫ w : ℝ, reducedKernel ρ w * (phiWOdd (s - w) - phiWOdd s)) := by
          rw [← heq_neg]; ring
      _ = ∫ w : ℝ, (reducedKernel ρ w * (phiWOdd (s + w) - phiWOdd s) +
            reducedKernel ρ w * (phiWOdd (s - w) - phiWOdd s)) := (integral_add hint hint_neg).symm
      _ = ∫ w : ℝ, reducedKernel ρ w *
            (phiWOdd (s + w) + phiWOdd (s - w) - 2 * phiW s 0) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          have hps : phiWOdd s = phiW s 0 := oddExtension_of_nonneg _ hs.le
          rw [hps]
          ring
  have hle : ∫ w : ℝ, reducedKernel ρ w *
      (phiWOdd (s + w) + phiWOdd (s - w) - 2 * phiW s 0) ≤ 0 :=
    integral_nonpos fun w ↦ mul_nonpos_of_nonneg_of_nonpos
      (reducedKernel_nonneg hρ.nonneg w) (phiWOdd_symmDiff_nonpos hs w)
  linarith

private lemma pvNonlocalOp_reducedKernel_phiW_nonpos {K : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r)) (s t : ℝ) (hs : 0 < s) :
    pvNonlocalOp (reducedKernel K) (fun w ↦ oddExtension (fun ξ ↦ phiW ξ t) w) s ≤ 0 := by
  have hodd_eq : (fun w ↦ oddExtension (fun ξ ↦ phiW ξ t) w) = phiWOdd := rfl
  rw [hodd_eq]
  have hK_red := isRadialNonnegAntitoneSingularKernel_reducedKernel hK hK_meas hK_levy
  have hK_red_meas := measurable_reducedKernel hK_meas
  have hK_red_levy : Integrable (fun w : ℝ ↦ min 1 (w ^ 2) * reducedKernel K w) :=
    integrable_levy_reducedKernel hK.nonneg hK_meas hK_levy
  have hbdd : ∀ w : ℝ, |phiWOdd w| ≤ 1 := oddExtension_abs_le fun r hr ↦ by
    rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)])]
    exact phiW_le_one r 0
  have hpv := hasPVNonlocalOp_real_of_isLocC11 hK_red hK_red_meas hK_red_levy
    phiWOdd_c11.1 phiWOdd_c11.2 hbdd s
  rw [hpv.pvNonlocalOp_eq]
  have hps : phiWOdd s = phiW s 0 := oddExtension_of_nonneg _ hs.le
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos fun w ↦ ?_)
  rw [hps]
  exact mul_nonpos_of_nonneg_of_nonpos (hK_red.nonneg w) (phiWOdd_symmDiff_nonpos hs w)

private lemma exp_neg_le_one_sub_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp (-r) ≤ 1 - r / 2 := by
  have h1 : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hpos : 0 < 1 + r := by linarith
  have hinv : Real.exp (-r) ≤ (1 + r)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hmul : 1 ≤ (1 + r) * (1 - r / 2) := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hdiv : (1 + r)⁻¹ ≤ 1 - r / 2 := (inv_le_iff_one_le_mul₀' hpos).mpr hmul
  exact hinv.trans hdiv

private lemma exp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h1

private lemma sin_profile_init_modulus :
    IsModulusOfContinuity (fun r ↦ phiW r 0) Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * Real.sin (x 0)) := by
  rw [isModulusOfContinuity_iff]
  refine ⟨((phiW_hasDerivAt 0 0).continuousAt.continuousWithinAt), phiW_zero 0,
    fun r hr ↦ by dsimp [phiW]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)],
    fun x _ y _ ↦ ?_⟩
  let r : ℝ := ‖y - x‖ / 2
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) (by norm_num)
  have hsin_diff : |(1 / 4 : ℝ) * Real.sin (y 0) - (1 / 4 : ℝ) * Real.sin (x 0)| =
      (1 / 4 : ℝ) * |Real.sin (y 0) - Real.sin (x 0)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
  rw [hsin_diff]
  rcases le_or_gt r 1 with hr1 | hr1
  · have hsin_lip : |Real.sin (y 0) - Real.sin (x 0)| ≤ |y 0 - x 0| := by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul (y 0) (x 0)
    have hcoord : |y 0 - x 0| ≤ 2 * r := by
      dsimp [r]; rw [← PiLp.sub_apply, ← norm_fin1 (y - x)]; linarith
    have hexp := exp_neg_le_one_sub_half hr_nn hr1
    dsimp [phiW]
    linarith
  · have hsin_bd : |Real.sin (y 0) - Real.sin (x 0)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (y 0), Real.abs_sin_le_one (x 0)])
    have hexp_le : Real.exp (-r) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith : -r ≤ -1)).trans exp_neg_one_le_half
    dsimp [phiW]
    linarith

private def uW (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-lam * t) * Real.sin (x 0)

private lemma sin_profile_init_modulus_uW (lam : ℝ) :
    IsModulusOfContinuity (fun r ↦ phiW r 0) Set.univ (fun x ↦ uW lam x 0) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ uW lam x 0) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * Real.sin (x 0) :=
    funext fun x ↦ by simp [uW]
  rw [heq]
  exact sin_profile_init_modulus

private lemma uW_cont (lam : ℝ) :
    ContinuousOn (Function.uncurry (uW lam)) (univ ×ˢ Ici 0) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
    (Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.comp
      continuous_fst))).continuousOn

private lemma uW_bdd {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : 0 ≤ t) : |uW lam x t| ≤ 1 := by
  have hexp : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ht)
  dsimp [uW]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    abs_of_nonneg (Real.exp_pos _).le]
  calc (1 / 4 : ℝ) * Real.exp (-lam * t) * |Real.sin (x 0)|
      ≤ (1 / 4 : ℝ) * 1 * 1 := by
        gcongr
        exact Real.abs_sin_le_one (x 0)
    _ ≤ 1 := by norm_num

private lemma uW_hasFDerivAt (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasFDerivAt (fun z ↦ uW lam z t)
      (((1 / 4 : ℝ) * Real.exp (-lam * t) * Real.cos (x 0)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (z 0))
      ((Real.cos (x 0)) • p0) x := by
    have hcomp := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x p0.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [p0, smul_eq_mul]
  refine (h1.const_mul ((1 / 4 : ℝ) * Real.exp (-lam * t))).congr_fderiv ?_
  ext v
  simp [p0, smul_eq_mul]; ring

private lemma uW_c11 (lam t : ℝ) :
    Differentiable ℝ (fun z ↦ uW lam z t) ∧
      LocallyLipschitzOn univ (fderiv ℝ (fun z ↦ uW lam z t)) := by
  refine ⟨fun z ↦ (uW_hasFDerivAt lam z t).differentiableAt, ?_⟩
  let C : ℝ := (1 / 4 : ℝ) * Real.exp (-lam * t)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.exp_pos _).le
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hp0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simp [p0, norm_fin1]
  let K : NNReal := ⟨C, hC⟩
  have hlip : LipschitzWith K (fderiv ℝ (fun z ↦ uW lam z t)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (fderiv ℝ (fun z ↦ uW lam z t) x) (fderiv ℝ (fun z ↦ uW lam z t) y) ≤ C * dist x y
    rw [dist_eq_norm, dist_eq_norm,
      (uW_hasFDerivAt lam x t).fderiv, (uW_hasFDerivAt lam y t).fderiv, ← sub_smul, norm_smul,
      Real.norm_eq_abs, show C * Real.cos (x 0) - C * Real.cos (y 0) =
        C * (Real.cos (x 0) - Real.cos (y 0)) by ring,
      abs_mul, abs_of_nonneg hC]
    have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      rw [← PiLp.sub_apply, ← norm_fin1 (x - y)]
    calc C * |Real.cos (x 0) - Real.cos (y 0)| * ‖p0‖
        ≤ C * ‖x - y‖ * 1 := by
          gcongr
          exact hcos.trans hcoord
      _ = C * ‖x - y‖ := mul_one _
  exact hlip.locallyLipschitz.locallyLipschitzOn

private lemma uW_fderiv_norm_le {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : 0 ≤ t) : ‖fderiv ℝ (fun z ↦ uW lam z t) x‖ ≤ 1 / 4 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hp0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simp [p0, norm_fin1]
  have hexp : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ht)
  rw [(uW_hasFDerivAt lam x t).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg (Real.exp_pos _).le]
  calc (1 / 4 : ℝ) * Real.exp (-lam * t) * |Real.cos (x 0)| * ‖p0‖
      ≤ (1 / 4 : ℝ) * 1 * 1 * 1 := by
        gcongr
        exact Real.abs_cos_le_one (x 0)
    _ = 1 / 4 := by ring

private lemma uW_hasDerivAt_t (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (uW lam x) (-lam * uW lam x t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id' t).const_mul (-lam)
  refine ((hd.exp.const_mul (1 / 4 : ℝ)).mul_const (Real.sin (x 0))).congr_deriv ?_
  dsimp [uW]
  ring

private lemma uW_nonconst (lam : ℝ) :
    uW lam (WithLp.toLp 2 (fun _ ↦ (0 : ℝ))) 0 ≠ uW lam (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 0 := by
  dsimp [uW]
  rw [mul_zero, Real.exp_zero, mul_one, Real.sin_zero, mul_zero]
  exact Ne.symm (mul_ne_zero (by norm_num)
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne')

private def rhoBox (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if ‖x‖ ≤ 1 / 2 then 1 else 0

private def rhoBox0 (z : ℝ) : ℝ :=
  if |z| ≤ (1 / 2 : ℝ) then 1 else 0

private def lamBox : ℝ := 1 - 2 * Real.sin (1 / 2)

private lemma lamBox_bounds : 0 < lamBox ∧ lamBox < 1 := by
  have hpi3 := Real.pi_gt_three
  have hsin_pos : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hsin_lt : Real.sin (1 / 2) < 1 / 2 := (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)).trans_eq Real.sin_pi_div_six
  exact ⟨by dsimp [lamBox]; linarith, by dsimp [lamBox]; linarith⟩

private lemma rhoBox_radial : IsRadialNonnegAntitoneKernel rhoBox := by
  rw [isRadialNonnegAntitoneKernel_iff]
  refine ⟨fun x ↦ by dsimp [rhoBox]; split_ifs <;> norm_num, fun x y hxy ↦ ?_⟩
  dsimp [rhoBox]
  by_cases hx : ‖x‖ ≤ 1 / 2 <;> by_cases hy : ‖y‖ ≤ 1 / 2 <;>
    simp only [hx, hy, ↓reduceIte] <;>
    first | exact le_rfl | (norm_num; done) | exact absurd (hxy.trans hy) hx

private lemma rhoBox0_eq_ind :
    rhoBox0 = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z; simp only [rhoBox0, indicator, mem_Icc, abs_le]; norm_num

private lemma rhoBox_int : Integrable rhoBox := by
  have hfn : rhoBox = rhoBox0 ∘ eFin1 := by
    ext x; simp [rhoBox, rhoBox0, norm_fin1, eFin1]
  rw [hfn, hmp_fin1.integrable_comp_emb eFin1.measurableEmbedding, rhoBox0_eq_ind]
  exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma integral_sin_sub_box (x : ℝ) :
    (∫ w in (-1 / 2 : ℝ)..(1 / 2), (Real.sin (x + w) - Real.sin x)) = -lamBox * Real.sin x := by
  have hd : ∀ w ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt (fun t ↦ -Real.cos (x + t) -
      t * Real.sin x) (Real.sin (x + w) - Real.sin x) w := fun w _ ↦
    ((by simpa using (hasDerivAt_id' w).const_add x :
      HasDerivAt (fun t : ℝ ↦ x + t) 1 w).cos.neg.congr_deriv (by ring)).sub
      (by simpa using (hasDerivAt_id' w).mul_const (Real.sin x))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((Real.continuous_sin.comp
      (continuous_const.add continuous_id)).sub continuous_const).intervalIntegrable _ _),
    show x + (-1 / 2 : ℝ) = x - 1 / 2 by ring, Real.cos_sub, Real.cos_add]
  dsimp [lamBox]; ring

private lemma nonlocalOp_rhoBox_sin (A : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    nonlocalOp Set.univ rhoBox (fun z ↦ A * Real.sin (z 0)) x = -lamBox * (A * Real.sin (x 0)) := by
  have h1 : nonlocalOp Set.univ rhoBox (fun z ↦ A * Real.sin (z 0)) x =
      ∫ r : ℝ, rhoBox0 (r - x 0) * (A * Real.sin r - A * Real.sin (x 0)) := by
    rw [nonlocalOp_def, setIntegral_univ,
      show (fun z : EuclideanSpace ℝ (Fin 1) ↦
          rhoBox (z - x) * (A * Real.sin (z 0) - A * Real.sin (x 0))) =
        fun z ↦ (fun r : ℝ ↦ rhoBox0 (r - x 0) * (A * Real.sin r - A * Real.sin (x 0)))
          (eFin1 z) by
          ext z; simp [rhoBox, rhoBox0, norm_fin1, eFin1]]
    exact hmp_fin1.integral_comp'
      (fun r : ℝ ↦ rhoBox0 (r - x 0) * (A * Real.sin r - A * Real.sin (x 0)))
  have h2 : (∫ r : ℝ, rhoBox0 (r - x 0) * (A * Real.sin r - A * Real.sin (x 0))) =
      ∫ w in (-1 / 2 : ℝ)..(1 / 2), (A * Real.sin (x 0 + w) - A * Real.sin (x 0)) := by
    rw [← (measurePreserving_add_left (volume : Measure ℝ) (x 0)).integral_comp'
      (f := MeasurableEquiv.addLeft (x 0)),
      show (fun w : ℝ ↦ rhoBox0 ((MeasurableEquiv.addLeft (x 0)) w - x 0) *
          (A * Real.sin ((MeasurableEquiv.addLeft (x 0)) w) - A * Real.sin (x 0))) =
        (Icc (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun w ↦ A * Real.sin (x 0 + w) - A * Real.sin (x 0)) by
          ext w; simp [MeasurableEquiv.addLeft, rhoBox0_eq_ind, indicator],
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  rw [h1, h2]
  simp_rw [← mul_sub]
  rw [intervalIntegral.integral_const_mul, integral_sin_sub_box]
  ring

private lemma psiW_int_rhoBox (x : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun z ↦ rhoBox (z - x) * (fracBarrier (1 / 2) z - fracBarrier (1 / 2) x)) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      rhoBox (z - x) * (fracBarrier (1 / 2) z - fracBarrier (1 / 2) x)) =
      (closedBall x (1 / 2)).indicator (fun z ↦ fracBarrier (1 / 2) z - fracBarrier (1 / 2) x) := by
    ext z
    simp only [rhoBox, indicator, mem_closedBall, dist_eq_norm]
    split_ifs <;> ring
  rw [heq]
  exact (((continuous_fracBarrier (1 / 2)).sub continuous_const).continuousOn.integrableOn_compact
    (isCompact_closedBall x (1 / 2))).integrable_indicator measurableSet_closedBall

private lemma nonlocalOp_rhoBox_psiW_le (x : EuclideanSpace ℝ (Fin 1)) :
    nonlocalOp Set.univ rhoBox (fracBarrier (1 / 2)) x ≤
      (1 / 4 : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hshift : nonlocalOp Set.univ rhoBox (fracBarrier (1 / 2)) x =
      ∫ r in closedBall (0 : E) (1 / 2), (fracBarrier (1 / 2) (x + r) - fracBarrier (1 / 2) x) := by
    let mapX : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ x
    rw [nonlocalOp_def, setIntegral_univ,
      ← mapX.measurePreserving.integral_comp mapX.toHomeomorph.measurableEmbedding]
    have hfun : (fun r : E ↦ rhoBox (mapX r - x) *
          (fracBarrier (1 / 2) (mapX r) - fracBarrier (1 / 2) x)) =
        (closedBall (0 : E) (1 / 2)).indicator
          (fun r ↦ fracBarrier (1 / 2) (x + r) - fracBarrier (1 / 2) x) := by
      ext r
      have hmx : mapX r = x + r := by change r +ᵥ x = x + r; rw [vadd_eq_add, add_comm]
      rw [hmx, add_sub_cancel_left]
      simp [rhoBox, indicator, mem_closedBall, dist_zero_right]
    rw [hfun, integral_indicator measurableSet_closedBall]
  have hlip : ∀ r : E, |fracBarrier (1 / 2) (x + r) - fracBarrier (1 / 2) x| ≤ (1 / 2 : ℝ) * ‖r‖ :=
    fun r ↦ by
      let g : ℝ → ℝ := fun τ ↦ fracBarrier (1 / 2) (x + τ • r)
      have hg_cont : ContinuousOn g (Icc 0 1) :=
        ((continuous_fracBarrier (1 / 2)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      let g' : ℝ → ℝ := fun τ ↦ fderiv ℝ (fracBarrier (E := E) (1 / 2)) (x + τ • r) r
      have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • r) r τ := by
          simpa using ((hasDerivAt_id' τ).smul_const r).const_add x
        refine ((hasFDerivAt_fracBarrier (1 / 2) (x + τ • r)).comp_hasDerivAt τ hlin).congr_deriv ?_
        dsimp [g']
        rw [(hasFDerivAt_fracBarrier (1 / 2) (x + τ • r)).fderiv]
      obtain ⟨τ, _, hτ⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_deriv
      rw [show g 1 - g 0 = fracBarrier (1 / 2) (x + r) - fracBarrier (1 / 2) x by
        simp [g], sub_zero, div_one] at hτ
      have hfd_bd : ∀ y : E, ‖fderiv ℝ (fracBarrier (E := E) (1 / 2)) y‖ ≤ 1 / 2 := fun y ↦ by
        rw [(hasFDerivAt_fracBarrier (1 / 2) y).fderiv, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)),
          innerSL_apply_norm]
        have hu : 1 ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
        have hu_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
        have hy_le : ‖y‖ ≤ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [← Real.sqrt_sq (norm_nonneg y), Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
        have hpow : (1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) / 2 - 1) * ‖y‖ ≤ 1 := by
          calc (1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) / 2 - 1) * ‖y‖
              ≤ (1 + ‖y‖ ^ 2) ^ (-3 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
                gcongr
                norm_num
            _ = (1 + ‖y‖ ^ 2) ^ (-1 / 4 : ℝ) := by
                rw [← Real.rpow_add hu_pos]; ring_nf
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
        calc (1 / 2 : ℝ) * (1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) / 2 - 1) * ‖y‖
            = (1 / 2 : ℝ) * ((1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) / 2 - 1) * ‖y‖) := by ring
          _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ = 1 / 2 := mul_one _
      rw [← hτ]; dsimp [g']
      calc |fderiv ℝ (fracBarrier (E := E) (1 / 2)) (x + τ • r) r|
          = ‖fderiv ℝ (fracBarrier (E := E) (1 / 2)) (x + τ • r) r‖ := rfl
        _ ≤ ‖fderiv ℝ (fracBarrier (E := E) (1 / 2)) (x + τ • r)‖ * ‖r‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 2 : ℝ) * ‖r‖ := mul_le_mul_of_nonneg_right (hfd_bd _) (norm_nonneg r)
  have hint_lhs : IntegrableOn
      (fun r : E ↦ fracBarrier (1 / 2) (x + r) - fracBarrier (1 / 2) x) (closedBall 0 (1 / 2)) :=
    ((continuous_fracBarrier (1 / 2)).comp (continuous_const.add continuous_id) |>.sub
      continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 2))
  have hint_rhs : IntegrableOn (fun _ : E ↦ (1 / 4 : ℝ)) (closedBall 0 (1 / 2)) :=
    integrableOn_const (measure_closedBall_lt_top (x := (0 : E)) (r := 1 / 2)).ne
  rw [hshift]
  calc ∫ r in closedBall (0 : E) (1 / 2), (fracBarrier (1 / 2) (x + r) - fracBarrier (1 / 2) x)
      ≤ ∫ _ in closedBall (0 : E) (1 / 2), (1 / 4 : ℝ) := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun r hr ↦ ?_
        rw [mem_closedBall, dist_zero_right] at hr
        exact ((le_abs_self _).trans (hlip r)).trans (by linarith)
    _ = (1 / 4 : ℝ) * volume.real (closedBall (0 : E) (1 / 2)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private def lamFrac : ℝ :=
  (1 / 2 : ℝ) * ∫ r : EuclideanSpace ℝ (Fin 1),
    fracKernel 0 (1 / 2) r * (2 * (1 - Real.cos (r 0)))

private lemma lamFrac_pos : 0 < lamFrac := by
  let E := EuclideanSpace ℝ (Fin 1)
  let g : E → ℝ := fun r ↦ fracKernel 0 (1 / 2) r * (2 * (1 - Real.cos (r 0)))
  let f : E → ℝ := fun z ↦ -Real.cos (z 0)
  have hf_diff : Differentiable ℝ f :=
    (Real.differentiable_cos.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).differentiable).neg
  have hf_lip : LocallyLipschitzOn univ (fderiv ℝ f) := by
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
    have hp0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simp [p0, norm_fin1]
    have hfd : ∀ z : E, fderiv ℝ f z = (Real.sin (z 0)) • p0 := fun z ↦ by
      have hd := ((Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z p0.hasFDerivAt).neg
      refine hd.fderiv.trans ?_
      ext v; simp [p0, smul_eq_mul]
    have hlip : LipschitzWith 1 (fderiv ℝ f) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hfd x, hfd y, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
          Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by rw [← PiLp.sub_apply, ← norm_fin1 (x - y)]
      calc |Real.sin (x 0) - Real.sin (y 0)| * ‖p0‖
          ≤ ‖x - y‖ * 1 := mul_le_mul (hsin.trans hcoord) hp0 (norm_nonneg _) (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _
    exact hlip.locallyLipschitz.locallyLipschitzOn
  have hf_bdd : ∀ z : E, |f z| ≤ 1 := fun z ↦ by
    dsimp [f]; rw [abs_neg]; exact Real.abs_cos_le_one (z 0)
  have hg_int_eq : (fun r : E ↦ fracKernel 0 (1 / 2) r * (f (0 + r) + f (0 - r) - 2 * f 0)) =
    g := by
    ext r
    dsimp only [f, g]
    rw [zero_add, zero_sub, PiLp.zero_apply, PiLp.neg_apply, Real.cos_neg, Real.cos_zero]
    ring
  have hg_int : Integrable g volume := by
    rw [← hg_int_eq]
    exact integrable_symmDiff_fracKernel_of_isLocC11 (by norm_num) (by norm_num) hf_diff hf_lip
      hf_bdd 0
  have hK_nn := (isRadialNonnegAntitoneSingularKernel_fracKernel (n := 0) (s := 1 / 2)
    (by norm_num) (by norm_num)).nonneg
  have hg_nn : 0 ≤ g := fun r ↦ mul_nonneg (hK_nn r) (by linarith [Real.cos_le_one (r 0)])
  have hsupp : ball (0 : E) 1 \ {0} ⊆ Function.support g := by
    intro r hr
    rw [Function.mem_support]
    have hr0 : r ≠ 0 := hr.2
    have hr_norm : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hr_lt : ‖r‖ < 1 := by simpa [mem_ball, dist_zero_right] using hr.1
    have hr0_ne : r 0 ≠ 0 := fun h0 ↦ by
      have hnz : ‖r‖ = 0 := by rw [norm_fin1, h0, abs_zero]
      linarith
    have hr0_bd : |r 0| < 1 := by rwa [← norm_fin1]
    have hcos_lt : Real.cos (r 0) < 1 := by
      have h1 := Real.cos_lt_one_div_sqrt_sq_add_one (x := r 0)
        (by linarith [Real.pi_gt_three, (abs_lt.mp hr0_bd).1])
        (by linarith [Real.pi_gt_three, (abs_lt.mp hr0_bd).2]) hr0_ne
      have hsqrt : 1 < √((r 0) ^ 2 + 1) := by
        rw [Real.lt_sqrt (by norm_num)]
        nlinarith [sq_pos_of_ne_zero hr0_ne]
      have hdiv : (1 : ℝ) / √((r 0) ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr hsqrt
      exact h1.trans hdiv
    have hK_pos : 0 < fracKernel 0 (1 / 2) r := by
      rw [fracKernel_def]
      exact mul_pos (MeasureTheory.fractionalKernelConst_pos 1 (by norm_num) (by norm_num))
        (Real.rpow_pos_of_pos hr_norm _)
    exact (mul_pos hK_pos (by linarith)).ne'
  have hint_pos : 0 < ∫ r : E, g r := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hg_int]
    have hmeas_ball := Metric.measure_ball_pos volume (0 : E) zero_lt_one
    have hmeas_diff : volume (ball (0 : E) 1 \ {0}) = volume (ball (0 : E) 1) :=
      measure_sdiff_null (measure_singleton (0 : E))
    exact hmeas_ball.trans_le (hmeas_diff.symm.trans_le (measure_mono hsupp))
  dsimp [lamFrac]
  positivity

private lemma pvNonlocalOp_fracKernel_uW (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : 0 ≤ t) :
    pvNonlocalOp (fracKernel 0 (1 / 2)) (fun z ↦ uW lamFrac z t) x = -lamFrac * uW lamFrac x t := by
  have hc11 := uW_c11 lamFrac t
  have hpv := pvNonlocalOp_fracKernel_eq_symmetric (n := 0) (s := 1 / 2) (by norm_num) (by norm_num)
    hc11.1 hc11.2 (fun z ↦ uW_bdd lamFrac_pos.le z ht) x
  rw [hpv]
  have hid : (fun r : EuclideanSpace ℝ (Fin 1) ↦
      fracKernel 0 (1 / 2) r * (uW lamFrac (x + r) t + uW lamFrac (x - r) t - 2 * uW lamFrac x t)) =
      fun r ↦ -(uW lamFrac x t) * (fracKernel 0 (1 / 2) r * (2 * (1 - Real.cos (r 0)))) := by
    ext r
    dsimp [uW]
    rw [Real.sin_add, Real.sin_sub]
    ring
  rw [hid, integral_const_mul]
  dsimp [lamFrac]
  ring

private def qW (p : ℝ) : ℝ :=
  if p ≤ 1 / 2 then 0 else (p - 1 / 2) ^ 2 / (1 + (p - 1 / 2) ^ 2)

private def qWDeriv (p : ℝ) : ℝ :=
  if p ≤ 1 / 2 then 0 else 2 * (p - 1 / 2) / (1 + (p - 1 / 2) ^ 2) ^ 2

private lemma qW_zero : qW 0 = 0 := by
  dsimp [qW]; rw [ite_eq_left_iff.mpr (by norm_num)]

private lemma qW_eq_zero_of_le {p : ℝ} (hp : p ≤ 1 / 2) : qW p = 0 := by
  dsimp [qW]; exact ite_eq_left_iff.mpr fun h ↦ (h hp).elim

private lemma qW_hasDerivAt (p : ℝ) : HasDerivAt qW (qWDeriv p) p := by
  let g : ℝ → ℝ := fun x ↦ (x - 1 / 2) ^ 2 / (1 + (x - 1 / 2) ^ 2)
  have hg : ∀ x : ℝ, HasDerivAt g (2 * (x - 1 / 2) / (1 + (x - 1 / 2) ^ 2) ^ 2) x := fun x ↦ by
    have hx : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id' x).sub_const _
    have hnum : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
      refine ((hx.mul hx).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.mul_def]; ring)).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x :=
      hnum.const_add (1 : ℝ)
    have hpos : 1 + (x - 1 / 2) ^ 2 ≠ 0 := by positivity
    refine (hnum.div hden hpos).congr_deriv ?_
    ring
  rcases lt_trichotomy p (1 / 2) with hp | rfl | hp
  · have hq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 p] qW := by
      filter_upwards [Iio_mem_nhds hp] with x hx
      exact (qW_eq_zero_of_le hx.le).symm
    rw [show qWDeriv p = 0 by dsimp [qWDeriv]; exact ite_eq_left_iff.mpr fun h ↦ (h hp.le).elim]
    exact (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hq.symm
  · have hL : HasDerivWithinAt qW 0 (Iic (1 / 2)) (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) 0).hasDerivWithinAt.congr
        (fun x hx ↦ qW_eq_zero_of_le hx) (qW_eq_zero_of_le le_rfl)
    have hR : HasDerivWithinAt qW 0 (Ici (1 / 2)) (1 / 2) := by
      have hg0 : HasDerivWithinAt g 0 (Ici (1 / 2)) (1 / 2) := by
        simpa using (hg (1 / 2)).hasDerivWithinAt
      refine hg0.congr (fun x hx ↦ ?_) (by dsimp [g]; rw [qW_eq_zero_of_le le_rfl]; norm_num)
      rcases eq_or_lt_of_le hx with rfl | hgt
      · dsimp [g]; rw [qW_eq_zero_of_le le_rfl]; norm_num
      · dsimp [qW, g]; exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim
    have hu := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [qWDeriv] using hu
  · have hq : g =ᶠ[𝓝 p] qW := by
      filter_upwards [Ioi_mem_nhds hp] with x hx
      dsimp [qW, g]
      exact (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim).symm
    rw [show qWDeriv p = 2 * (p - 1 / 2) / (1 + (p - 1 / 2) ^ 2) ^ 2 by
      dsimp [qWDeriv]; exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp h).elim]
    exact (hg p).congr_of_eventuallyEq hq.symm

private lemma qWDeriv_bounds (p : ℝ) : 0 ≤ qWDeriv p ∧ qWDeriv p ≤ 1 := by
  dsimp [qWDeriv]
  split_ifs with hp
  · norm_num
  · push Not at hp
    have hu : 0 < p - 1 / 2 := sub_pos.mpr hp
    have hden : 0 < (1 + (p - 1 / 2) ^ 2) ^ 2 := by positivity
    refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr ?_⟩
    nlinarith [sq_nonneg ((p - 1 / 2) - 1), sq_nonneg (p - 1 / 2)]

private lemma qW_monotoneOn : MonotoneOn qW (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun p _ ↦ (qW_hasDerivAt p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (qW_hasDerivAt p).differentiableAt.differentiableWithinAt)
    fun p _ ↦ by rw [(qW_hasDerivAt p).deriv]; exact (qWDeriv_bounds p).1

private lemma qW_nonlinear : qW (3 / 2) = 1 / 2 ∧ qW (3 / 2) ≠ 0 ∧ qW (5 / 2) ≠ 2 * qW (3 / 2) := by
  have h1 : qW (3 / 2) = 1 / 2 := by
    dsimp [qW]
    rw [ite_eq_right_iff.mpr (by norm_num)]
    norm_num
  have h2 : qW (5 / 2) = 4 / 5 := by
    dsimp [qW]
    rw [ite_eq_right_iff.mpr (by norm_num)]
    norm_num
  refine ⟨h1, ?_, ?_⟩ <;> linarith

end WitnessBuildingBlocks

section NonvacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the Euclidean nonlocal
modulus-of-continuity theorem (`nonlocal_modulus_of_continuity_Rn`), with non-constant `u`,
nontrivial modulus `φ(r, t) = 1 - e^{-r}`, box kernel `ρ`, and unbounded smooth barrier
`Ψ = fracBarrier (1 / 2)`. -/
theorem thm_modulus_Rn_hypotheses_nonempty :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
      (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (K : ℝ),
      IsRadialNonnegAntitoneKernel ρ ∧ Integrable ρ ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Ici 0) ∧
      (∀ x t, 0 ≤ t → |u x t| ≤ 1) ∧
      (∀ x, ∀ t > 0, HasDerivAt (u x) (nonlocalOp Set.univ ρ (fun z ↦ u z t) x) t) ∧
      ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0) ∧
      (∀ t, 0 ≤ t → φ 0 t = 0) ∧
      (∀ t ≥ 0, ∀ r ≥ 0, ∃ d > 0, HasDerivWithinAt (fun ξ ↦ φ ξ t) d (Ici 0) r) ∧
      (∀ t, 0 ≤ t → Tendsto (fun r ↦ oddExtension (fun ξ ↦ φ ξ t) r) atTop (nhds 1)) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) Set.univ (fun x ↦ u x 0) ∧
      (∀ r > 0, ∀ t > 0, ∃ φ_t, HasDerivAt (fun s ↦ φ r s) φ_t t ∧
        nonlocalOp Set.univ (reducedKernel ρ)
          (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) r ≤ φ_t) ∧
      Continuous Ψ ∧ (∀ x, 1 ≤ Ψ x) ∧
      Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin 1))) atTop ∧
      (∀ x, Integrable (fun z ↦ ρ (z - x) * (Ψ z - Ψ x))) ∧
      0 ≤ K ∧ (∀ x, nonlocalOp Set.univ ρ Ψ x ≤ K) ∧
      (∀ t, 0 ≤ t → IsModulusOfContinuity (fun r ↦ φ r t) Set.univ (fun x ↦ u x t)) ∧
      0 < ρ 0 ∧ Ψ = fracBarrier (1 / 2) ∧ (∃ x y, u x 0 ≠ u y 0) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let K_box : ℝ := (1 / 4 : ℝ) * volume.real (closedBall (0 : E) (1 / 2))
  let u := uW lamBox
  have hu_pde : ∀ x : E, ∀ t > 0,
      HasDerivAt (u x) (nonlocalOp Set.univ rhoBox (fun z ↦ u z t) x) t := fun x t _ ↦ by
    have hnl : nonlocalOp Set.univ rhoBox (fun z ↦ u z t) x = -lamBox * u x t := by
      simpa [u, uW] using nonlocalOp_rhoBox_sin ((1 / 4 : ℝ) * Real.exp (-lamBox * t)) x
    exact (uW_hasDerivAt_t lamBox x t).congr_deriv hnl.symm
  have hK_nn : 0 ≤ K_box := by positivity
  have hconc : ∀ t, 0 ≤ t → IsModulusOfContinuity (fun r ↦ phiW r t) Set.univ (fun x ↦ u x t) :=
    nonlocal_modulus_of_continuity_Rn rhoBox_radial rhoBox_int (uW_cont lamBox)
      (fun x t ht ↦ uW_bdd lamBox_bounds.1.le x ht) hu_pde phiW_cont (fun t _ ↦ phiW_zero t)
      (fun t _ r _ ↦ ⟨Real.exp (-r), Real.exp_pos _, (phiW_hasDerivAt r t).hasDerivWithinAt⟩)
      (fun t _ ↦ phiW_tendsto_one t) (sin_profile_init_modulus_uW lamBox)
      (fun r hr t _ ↦ ⟨0, hasDerivAt_const t (phiW r t),
        nonlocalOp_reducedKernel_phiW_nonpos rhoBox_radial rhoBox_int r t hr⟩)
      (continuous_fracBarrier (1 / 2)) (fun x ↦ fracBarrier_ge_one (by norm_num) x)
      (fracBarrier_tendsto_atTop (by norm_num)) psiW_int_rhoBox hK_nn nonlocalOp_rhoBox_psiW_le
  refine ⟨rhoBox, u, phiW, fracBarrier (1 / 2), K_box, rhoBox_radial, rhoBox_int, uW_cont lamBox,
    fun x t ht ↦ uW_bdd lamBox_bounds.1.le x ht, hu_pde, phiW_cont, fun t _ ↦ phiW_zero t,
    fun t _ r _ ↦ ⟨Real.exp (-r), Real.exp_pos _, (phiW_hasDerivAt r t).hasDerivWithinAt⟩,
    fun t _ ↦ phiW_tendsto_one t, sin_profile_init_modulus_uW lamBox,
    fun r hr t _ ↦ ⟨0, hasDerivAt_const t (phiW r t),
      nonlocalOp_reducedKernel_phiW_nonpos rhoBox_radial rhoBox_int r t hr⟩,
    continuous_fracBarrier (1 / 2), fun x ↦ fracBarrier_ge_one (by norm_num) x,
    fracBarrier_tendsto_atTop (by norm_num), psiW_int_rhoBox, hK_nn, nonlocalOp_rhoBox_psiW_le,
    hconc, ?_, rfl, WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    uW_nonconst lamBox⟩
  dsimp [rhoBox]
  rw [norm_zero, ite_eq_left_iff.mpr (by norm_num)]
  norm_num

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the Euclidean
principal-value nonlocal modulus-of-continuity theorem (`nonlocal_pv_modulus_of_continuity_Rn`),
with genuine singular fractional kernel `fracKernel 0 (1 / 2)`, non-constant `u`, nontrivial
modulus `φ(r, t) = 1 - e^{-r}`, and barrier `fracBarrier (1 / 2)`. -/
theorem thm_pv_modulus_Rn_hypotheses_nonempty :
    ∃ (K : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
      (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (K₀ : ℝ),
      K = fracKernel 0 (1 / 2) ∧ Ψ = fracBarrier (1 / 2) ∧
      IsRadialNonnegAntitoneSingularKernel K ∧ Measurable K ∧
      Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Ici 0) ∧
      (∀ x t, 0 ≤ t → |u x t| ≤ 1) ∧
      (∀ t > 0, Differentiable ℝ (fun x ↦ u x t) ∧
        LocallyLipschitzOn univ (fderiv ℝ (fun x ↦ u x t))) ∧
      (∀ x, ∀ t > 0, HasDerivAt (u x) (pvNonlocalOp K (fun z ↦ u z t) x) t) ∧
      ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0) ∧
      (∀ t ≥ 0, φ 0 t = 0) ∧
      (∀ t ≥ 0, StrictMonoOn (fun r ↦ φ r t) (Ici 0)) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) univ (fun x ↦ u x 0) ∧
      (∀ t > 0, Differentiable ℝ (oddExtension (fun ξ ↦ φ ξ t)) ∧
        LocallyLipschitzOn univ (deriv (oddExtension (fun ξ ↦ φ ξ t)))) ∧
      (∀ t > 0, Tendsto (fun r ↦ oddExtension (fun ξ ↦ φ ξ t) r) atTop (𝓝 1)) ∧
      (∀ s > 0, ∀ t > 0, ∃ φ_t,
        HasDerivAt (fun τ ↦ φ s τ) φ_t t ∧
        pvNonlocalOp (reducedKernel K) (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) s ≤ φ_t) ∧
      Continuous Ψ ∧ (∀ x, 1 ≤ Ψ x) ∧
      Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin 1))) atTop ∧
      (∀ x, ∀ δ > 0, IntegrableOn (fun r ↦ K r * (Ψ (x + r) - Ψ x)) (closedBall 0 δ)ᶜ) ∧
      0 ≤ K₀ ∧ (∀ x, ∃ v, HasPVNonlocalOp K Ψ x v ∧ v ≤ K₀) ∧
      (∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) univ (fun x ↦ u x t)) ∧
      (∃ x y, u x 0 ≠ u y 0) := by
  let K : EuclideanSpace ℝ (Fin 1) → ℝ := fracKernel 0 (1 / 2)
  let u := uW lamFrac
  let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fracBarrier (1 / 2)
  let K₀ : ℝ := sSup (Set.range (fracBarrierOp 0 (1 / 2) (1 / 2)))
  have hK_rad := isRadialNonnegAntitoneSingularKernel_fracKernel (n := 0) (s := 1 / 2)
    (by norm_num) (by norm_num)
  have hK_meas := measurable_fracKernel 0 (1 / 2)
  have hK_levy := integrable_levy_fracKernel (n := 0) (s := 1 / 2) (by norm_num) (by norm_num)
  have hu_pde : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t > 0,
      HasDerivAt (u x) (pvNonlocalOp K (fun z ↦ u z t) x) t := fun x t ht ↦ by
    rw [pvNonlocalOp_fracKernel_uW x ht.le]
    exact uW_hasDerivAt_t lamFrac x t
  have hφ_mono : ∀ t ≥ 0, StrictMonoOn (fun r ↦ phiW r t) (Ici 0) :=
    fun _ _ _ _ _ _ hab ↦ by dsimp [phiW]; linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]
  have hφ_pde : ∀ s > 0, ∀ t > 0, ∃ φ_t,
      HasDerivAt (fun τ ↦ phiW s τ) φ_t t ∧
      pvNonlocalOp (reducedKernel K) (fun w ↦ oddExtension (fun ξ ↦ phiW ξ t) w) s ≤ φ_t :=
    fun s hs t _ ↦ ⟨0, hasDerivAt_const t (phiW s t),
      pvNonlocalOp_reducedKernel_phiW_nonpos hK_rad hK_meas hK_levy s t hs⟩
  obtain ⟨_, _, _, hK₀_pos, hK₀_le⟩ :=
    prop_frac_lap_reg_fn (n := 0) (s := 1 / 2) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΨ_int : ∀ x, ∀ δ > 0,
      IntegrableOn (fun r ↦ K r * (Ψ (x + r) - Ψ x)) (closedBall 0 δ)ᶜ := fun x δ hδ ↦ by
    simpa [K, Ψ, fracKernel_def] using
      integrableOn_fracBarrier_compl_closedBall (n := 0) (s := 1 / 2) (α := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) hδ x
  have hΨ_pv : ∀ x, ∃ v, HasPVNonlocalOp K Ψ x v ∧ v ≤ K₀ := fun x ↦ by
    refine ⟨fracBarrierOp 0 (1 / 2) (1 / 2) x, ?_, hK₀_le x⟩
    exact hasPVNonlocalOp_fracBarrier (n := 0) (s := 1 / 2) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  have hconc := nonlocal_fracLaplacian_modulus_of_continuity_Rn (n := 0) (s := 1 / 2)
    (by norm_num) (by norm_num) (uW_cont lamFrac) (fun x t ht ↦ uW_bdd lamFrac_pos.le x ht)
    (fun t _ ↦ uW_c11 lamFrac t) hu_pde phiW_cont (fun t _ ↦ phiW_zero t) hφ_mono
    (sin_profile_init_modulus_uW lamFrac) (fun t _ ↦ phiWOdd_c11) (fun t _ ↦ phiW_tendsto_one t)
    hφ_pde
  refine ⟨K, u, phiW, Ψ, K₀, rfl, rfl, hK_rad, hK_meas, hK_levy, uW_cont lamFrac,
    fun x t ht ↦ uW_bdd lamFrac_pos.le x ht, fun t _ ↦ uW_c11 lamFrac t, hu_pde,
    phiW_cont, fun t _ ↦ phiW_zero t, hφ_mono,
    sin_profile_init_modulus_uW lamFrac, fun t _ ↦ phiWOdd_c11, fun t _ ↦ phiW_tendsto_one t,
    hφ_pde, continuous_fracBarrier (1 / 2), fun x ↦ fracBarrier_ge_one (by norm_num) x,
    fracBarrier_tendsto_atTop (by norm_num), hΨ_int, hK₀_pos.le, hΨ_pv, hconc,
    WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), uW_nonconst lamFrac⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the Euclidean nonlinear
nonlocal modulus-of-continuity theorem (`nonlocal_nonlinear_modulus_of_continuity_Rn`), with
genuinely nonlinear monotone source `qW`, non-constant `u`, nontrivial modulus
`φ(r, t) = 1 - e^{-r}`, and barrier `fracBarrier (1 / 2)`. -/
theorem thm_mod_cont_nonlin_hypotheses_nonempty :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (q : ℝ → ℝ) (c : ℝ)
      (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
      (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (K K_grad : ℝ),
      IsRadialNonnegAntitoneKernel ρ ∧ Integrable ρ ∧ 0 < c ∧
      q 0 = 0 ∧ MonotoneOn q (Ici 0) ∧
      (∀ p ≥ 0, ∃ q', HasDerivWithinAt q q' (Ici 0) p ∧ |q'| ≤ c) ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Ici 0) ∧
      (∀ x t, 0 ≤ t → |u x t| ≤ 1) ∧
      (∀ t > 0, Differentiable ℝ (fun x ↦ u x t)) ∧
      (∀ x, ∀ t > 0, HasDerivAt (u x)
        (nonlocalOp Set.univ ρ (fun z ↦ u z t) x + q ‖fderiv ℝ (fun z ↦ u z t) x‖) t) ∧
      ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0) ∧
      (∀ t ≥ 0, φ 0 t = 0) ∧
      (∀ t ≥ 0, ∀ r > 0, ∃ d > 0, HasDerivAt (fun ξ ↦ φ ξ t) d r) ∧
      (∀ r > 0, ∀ t > 0,
        Integrable (fun w ↦ reducedKernel ρ w *
          (oddExtension (fun ξ ↦ φ ξ t) (r + w) - oddExtension (fun ξ ↦ φ ξ t) r))) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) Set.univ (fun x ↦ u x 0) ∧
      (∀ r > 0, ∀ t > 0, ∃ φ_t, HasDerivAt (fun s ↦ φ r s) φ_t t ∧
        nonlocalOp Set.univ (reducedKernel ρ)
          (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) r ≤ φ_t) ∧
      Differentiable ℝ Ψ ∧ (∀ x, 1 ≤ Ψ x) ∧
      Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin 1))) atTop ∧
      (∀ x, Integrable (fun z ↦ ρ (z - x) * (Ψ z - Ψ x))) ∧
      0 ≤ K ∧ (∀ x, nonlocalOp Set.univ ρ Ψ x ≤ K) ∧
      0 ≤ K_grad ∧ (∀ x, ‖fderiv ℝ Ψ x‖ ≤ K_grad * Ψ x) ∧
      (∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) Set.univ (fun x ↦ u x t)) ∧
      q (3 / 2) ≠ 0 ∧ q (5 / 2) ≠ 2 * q (3 / 2) ∧ 0 < ρ 0 ∧
      Ψ = fracBarrier (1 / 2) ∧ (∃ x y, u x 0 ≠ u y 0) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let K_box : ℝ := (1 / 4 : ℝ) * volume.real (closedBall (0 : E) (1 / 2))
  let u := uW lamBox
  have hq_deriv : ∀ p ≥ 0, ∃ q', HasDerivWithinAt qW q' (Ici 0) p ∧ |q'| ≤ 1 := fun p _ ↦
    ⟨qWDeriv p, (qW_hasDerivAt p).hasDerivWithinAt,
      by rw [abs_of_nonneg (qWDeriv_bounds p).1]; exact (qWDeriv_bounds p).2⟩
  have hu_pde : ∀ x : E, ∀ t > 0, HasDerivAt (u x)
      (nonlocalOp Set.univ rhoBox (fun z ↦ u z t) x + qW ‖fderiv ℝ (fun z ↦ u z t) x‖) t :=
    fun x t ht ↦ by
      have hfd_le : ‖fderiv ℝ (fun z ↦ u z t) x‖ ≤ 1 / 2 :=
        (uW_fderiv_norm_le lamBox_bounds.1.le x ht.le).trans (by norm_num)
      have hnl : nonlocalOp Set.univ rhoBox (fun z ↦ u z t) x = -lamBox * u x t := by
        simpa [u, uW] using nonlocalOp_rhoBox_sin ((1 / 4 : ℝ) * Real.exp (-lamBox * t)) x
      rw [qW_eq_zero_of_le hfd_le, add_zero, hnl]
      exact uW_hasDerivAt_t lamBox x t
  have hφ_int : ∀ r > 0, ∀ t > 0,
      Integrable (fun w ↦ reducedKernel rhoBox w *
        (oddExtension (fun ξ ↦ phiW ξ t) (r + w) - oddExtension (fun ξ ↦ phiW ξ t) r)) :=
    fun r _ _ _ ↦ integrable_reducedKernel_mul_sub_of_bdd rhoBox_radial rhoBox_int
      phiWOdd_c11.1.continuous.measurable (Mf := 1)
      (oddExtension_abs_le fun ξ hξ ↦ by
        rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hξ)])]
        exact phiW_le_one ξ 0) r
  have hK_nn : 0 ≤ K_box := by positivity
  have hΨ_diff : Differentiable ℝ (fracBarrier (E := E) (1 / 2)) :=
    fun x ↦ (hasFDerivAt_fracBarrier (1 / 2) x).differentiableAt
  have hconc := nonlocal_nonlinear_modulus_of_continuity_Rn
    rhoBox_radial rhoBox_int one_pos hq_deriv
    (uW_cont lamBox) (fun x t ht ↦ uW_bdd lamBox_bounds.1.le x ht)
    (fun t _ ↦ (uW_c11 lamBox t).1) hu_pde phiW_cont (fun t _ ↦ phiW_zero t)
    (fun t _ r _ ↦ ⟨Real.exp (-r), Real.exp_pos _, phiW_hasDerivAt r t⟩)
    hφ_int (sin_profile_init_modulus_uW lamBox)
    (fun r hr t _ ↦ ⟨0, hasDerivAt_const t (phiW r t),
      nonlocalOp_reducedKernel_phiW_nonpos rhoBox_radial rhoBox_int r t hr⟩)
    hΨ_diff (fun x ↦ fracBarrier_ge_one (by norm_num) x) (fracBarrier_tendsto_atTop (by norm_num))
    psiW_int_rhoBox hK_nn nonlocalOp_rhoBox_psiW_le (by norm_num)
    (fun x ↦ fderiv_fracBarrier_norm_le (α := 1 / 2) (by norm_num) x)
  refine ⟨rhoBox, qW, 1, u, phiW, fracBarrier (1 / 2), K_box, 1 / 4, rhoBox_radial, rhoBox_int,
    one_pos, qW_zero, qW_monotoneOn, hq_deriv, uW_cont lamBox,
    fun x t ht ↦ uW_bdd lamBox_bounds.1.le x ht, fun t _ ↦ (uW_c11 lamBox t).1, hu_pde,
    phiW_cont, fun t _ ↦ phiW_zero t,
    fun t _ r _ ↦ ⟨Real.exp (-r), Real.exp_pos _, phiW_hasDerivAt r t⟩,
    hφ_int, sin_profile_init_modulus_uW lamBox,
    fun r hr t _ ↦ ⟨0, hasDerivAt_const t (phiW r t),
      nonlocalOp_reducedKernel_phiW_nonpos rhoBox_radial rhoBox_int r t hr⟩,
    hΨ_diff, fun x ↦ fracBarrier_ge_one (by norm_num) x, fracBarrier_tendsto_atTop (by norm_num),
    psiW_int_rhoBox, hK_nn, nonlocalOp_rhoBox_psiW_le, by norm_num,
    fun x ↦ (fderiv_fracBarrier_norm_le (α := 1 / 2) (by norm_num) x).trans_eq (by ring),
    hconc, qW_nonlinear.2.1,
    qW_nonlinear.2.2, ?_, rfl, WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    uW_nonconst lamBox⟩
  dsimp [rhoBox]
  rw [norm_zero, ite_eq_left_iff.mpr (by norm_num)]
  norm_num

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the principal-value
nonlinear nonlocal modulus-of-continuity theorem (`nonlocal_nonlinear_pv_modulus_of_continuity_Rn`),
with genuine singular kernel `fracKernel 0 (1 / 2)`, genuinely nonlinear monotone source `qW`,
non-constant `u`, nontrivial modulus `φ(r, t) = 1 - e^{-r}`, and barrier `fracBarrier (1 / 2)`. -/
theorem thm_nonlinear_pv_hypotheses_nonempty :
    ∃ (K : EuclideanSpace ℝ (Fin 1) → ℝ) (q : ℝ → ℝ) (c : ℝ)
      (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
      (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (K₀ K_grad : ℝ),
      K = fracKernel 0 (1 / 2) ∧ Ψ = fracBarrier (1 / 2) ∧
      IsRadialNonnegAntitoneSingularKernel K ∧ Measurable K ∧
      Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r) ∧ 0 < c ∧
      q 0 = 0 ∧ MonotoneOn q (Ici 0) ∧
      (∀ p ≥ 0, ∃ q', HasDerivWithinAt q q' (Ici 0) p ∧ |q'| ≤ c) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Ici 0) ∧
      (∀ x t, 0 ≤ t → |u x t| ≤ 1) ∧
      (∀ t > 0, Differentiable ℝ (fun x ↦ u x t) ∧
        LocallyLipschitzOn univ (fderiv ℝ (fun x ↦ u x t))) ∧
      (∀ x, ∀ t > 0, HasDerivAt (u x)
        (pvNonlocalOp K (fun z ↦ u z t) x + q ‖fderiv ℝ (fun z ↦ u z t) x‖) t) ∧
      ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0) ∧
      (∀ t ≥ 0, φ 0 t = 0) ∧
      (∀ t ≥ 0, ∀ r > 0, ∃ d > 0, HasDerivAt (fun ξ ↦ φ ξ t) d r) ∧
      (∀ t > 0, ∃ M, ∀ r ≥ 0, φ r t ≤ M) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) univ (fun x ↦ u x 0) ∧
      (∀ t > 0, Differentiable ℝ (oddExtension (fun ξ ↦ φ ξ t)) ∧
        LocallyLipschitzOn univ (deriv (oddExtension (fun ξ ↦ φ ξ t)))) ∧
      (∀ s > 0, ∀ t > 0, ∃ φ_t,
        HasDerivAt (fun τ ↦ φ s τ) φ_t t ∧
        pvNonlocalOp (reducedKernel K) (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) s ≤ φ_t) ∧
      Differentiable ℝ Ψ ∧ (∀ x, 1 ≤ Ψ x) ∧
      Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin 1))) atTop ∧
      (∀ x, ∀ δ > 0, IntegrableOn (fun r ↦ K r * (Ψ (x + r) - Ψ x)) (closedBall 0 δ)ᶜ) ∧
      0 ≤ K₀ ∧ (∀ x, ∃ v, HasPVNonlocalOp K Ψ x v ∧ v ≤ K₀) ∧
      0 ≤ K_grad ∧ (∀ x, ‖fderiv ℝ Ψ x‖ ≤ K_grad * Ψ x) ∧
      (∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) univ (fun x ↦ u x t)) ∧
      q (3 / 2) ≠ 0 ∧ q (5 / 2) ≠ 2 * q (3 / 2) ∧ (∃ x y, u x 0 ≠ u y 0) := by
  let K : EuclideanSpace ℝ (Fin 1) → ℝ := fracKernel 0 (1 / 2)
  let u := uW lamFrac
  let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fracBarrier (1 / 2)
  let K₀ : ℝ := sSup (Set.range (fracBarrierOp 0 (1 / 2) (1 / 2)))
  have hK_rad := isRadialNonnegAntitoneSingularKernel_fracKernel (n := 0) (s := 1 / 2)
    (by norm_num) (by norm_num)
  have hK_meas := measurable_fracKernel 0 (1 / 2)
  have hK_levy := integrable_levy_fracKernel (n := 0) (s := 1 / 2) (by norm_num) (by norm_num)
  have hq_deriv : ∀ p ≥ 0, ∃ q', HasDerivWithinAt qW q' (Ici 0) p ∧ |q'| ≤ 1 := fun p _ ↦
    ⟨qWDeriv p, (qW_hasDerivAt p).hasDerivWithinAt,
      by rw [abs_of_nonneg (qWDeriv_bounds p).1]; exact (qWDeriv_bounds p).2⟩
  have hu_pde : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t > 0, HasDerivAt (u x)
      (pvNonlocalOp K (fun z ↦ u z t) x + qW ‖fderiv ℝ (fun z ↦ u z t) x‖) t := fun x t ht ↦ by
    have hfd_le : ‖fderiv ℝ (fun z ↦ u z t) x‖ ≤ 1 / 2 :=
      (uW_fderiv_norm_le lamFrac_pos.le x ht.le).trans (by norm_num)
    rw [qW_eq_zero_of_le hfd_le, add_zero, pvNonlocalOp_fracKernel_uW x ht.le]
    exact uW_hasDerivAt_t lamFrac x t
  have hφ_pde : ∀ s > 0, ∀ t > 0, ∃ φ_t,
      HasDerivAt (fun τ ↦ phiW s τ) φ_t t ∧
      pvNonlocalOp (reducedKernel K) (fun w ↦ oddExtension (fun ξ ↦ phiW ξ t) w) s ≤ φ_t :=
    fun s hs t _ ↦ ⟨0, hasDerivAt_const t (phiW s t),
      pvNonlocalOp_reducedKernel_phiW_nonpos hK_rad hK_meas hK_levy s t hs⟩
  obtain ⟨_, _, _, hK₀_pos, hK₀_le⟩ :=
    prop_frac_lap_reg_fn (n := 0) (s := 1 / 2) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΨ_diff : Differentiable ℝ Ψ := fun x ↦ (hasFDerivAt_fracBarrier (1 / 2) x).differentiableAt
  have hΨ_int : ∀ x, ∀ δ > 0,
      IntegrableOn (fun r ↦ K r * (Ψ (x + r) - Ψ x)) (closedBall 0 δ)ᶜ := fun x δ hδ ↦ by
    simpa [K, Ψ, fracKernel_def] using
      integrableOn_fracBarrier_compl_closedBall (n := 0) (s := 1 / 2) (α := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) hδ x
  have hΨ_pv : ∀ x, ∃ v, HasPVNonlocalOp K Ψ x v ∧ v ≤ K₀ := fun x ↦ by
    refine ⟨fracBarrierOp 0 (1 / 2) (1 / 2) x, ?_, hK₀_le x⟩
    exact hasPVNonlocalOp_fracBarrier (n := 0) (s := 1 / 2) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  have hconc := nonlocal_nonlinear_fracLaplacian_modulus_of_continuity_Rn (n := 0) (s := 1 / 2)
    (by norm_num) (by norm_num) one_pos hq_deriv (uW_cont lamFrac)
    (fun x t ht ↦ uW_bdd lamFrac_pos.le x ht) (fun t _ ↦ uW_c11 lamFrac t) hu_pde
    phiW_cont (fun t _ ↦ phiW_zero t)
    (fun t _ r _ ↦ ⟨Real.exp (-r), Real.exp_pos _, phiW_hasDerivAt r t⟩)
    (fun t _ ↦ ⟨1, fun r _ ↦ phiW_le_one r t⟩) (sin_profile_init_modulus_uW lamFrac)
    (fun t _ ↦ phiWOdd_c11) hφ_pde
  refine ⟨K, qW, 1, u, phiW, Ψ, K₀, 1 / 4, rfl, rfl, hK_rad, hK_meas, hK_levy, one_pos,
    qW_zero, qW_monotoneOn, hq_deriv, uW_cont lamFrac, fun x t ht ↦ uW_bdd lamFrac_pos.le x ht,
    fun t _ ↦ uW_c11 lamFrac t, hu_pde, phiW_cont, fun t _ ↦ phiW_zero t,
    fun t _ r _ ↦ ⟨Real.exp (-r), Real.exp_pos _, phiW_hasDerivAt r t⟩,
    fun t _ ↦ ⟨1, fun r _ ↦ phiW_le_one r t⟩, sin_profile_init_modulus_uW lamFrac,
    fun t _ ↦ phiWOdd_c11, hφ_pde, hΨ_diff, fun x ↦ fracBarrier_ge_one (by norm_num) x,
    fracBarrier_tendsto_atTop (by norm_num), hΨ_int, hK₀_pos.le, hΨ_pv, by norm_num,
    fun x ↦ (fderiv_fracBarrier_norm_le (α := 1 / 2) (by norm_num) x).trans_eq (by ring),
    hconc, qW_nonlinear.2.1,
    qW_nonlinear.2.2, WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    uW_nonconst lamFrac⟩

end NonvacuityWitnesses

end Papers.arxiv_2507_19023
