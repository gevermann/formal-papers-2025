module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio Diaz, Jesus Ildefonso Diaz, "A
   bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain",
   arXiv:2501.14821, https://arxiv.org/abs/2501.14821. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_14821/README.md.
-/

public import Papers.arxiv_2501_14821.MonotoneDependence
public import Papers.arxiv_2501_14821.SwitchingCharacterization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Regularity, Variation-of-Constants, and Uniqueness Counterexamples

This module constructs compiling counterexamples on genuine admissible systems
(`IsAdmissibleGateSystem`, `IsAdmissiblePainObjective`) for the remaining regularity, sign, and
uniqueness discrepancies in `Bangbangoptimalcontrol_arXiv26January.tex` (`arXiv:2501.14821`):

* `erratum_teo_existenciaunicidad_nonLipschitz`: `(F)`–`(H)` do not imply global Lipschitz
  regularity of `responseE`/`I`/`T` or `gateField` (`.tex:296–308`), nor `BddAbove` of the
  two-variable ratio in `eq:Vtaci` (`sqrtRectTanhSystem` with `f_k(s) = √(max (s - V_{uk}) 0)`).
* `erratum_bcs_nonDifferentiable_at_threshold`: Remark 2's `bcsTanhSystem` reaches
  `statState p 0 k = p.vu_k` for all `k` while failing differentiability / `ContDiff ℝ 1` at
  threshold, justifying `statState p xs k ≠ p.vu_k` in Theorem 3 and `ContDiff ℝ 1` in Section 4.
* `erratum_eq_variacionconstanteP_sign`: on an optimal trajectory/adjoint pair `(V_star, P)` of
  `flatGateSystem`, `P(0)` satisfies `-∫` in `adjoint_variation_of_constants` and violates
  the `+∫` sign in `eq:variacionconstanteP` (`.tex:855`).
* `erratum_theo_PTdecre_nonunique_control`: exhibits two distinct global optimal controls
  (`¬ xs₁ =ᵐ xs₂` on `[0, t_f]`) under all hypotheses of Theorem 5 (`theo:PTdecre`), showing that
  Theorem 5 establishes switching-time uniqueness per optimal trajectory rather than uniqueness
  across distinct global minimizers.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

section RegularityAndSignErrata

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh from
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm] at hdiv
  exact hdiv.congr_deriv (by
    have hsq := Real.cosh_sq_sub_sinh_sq x; linear_combination hsq / Real.cosh x ^ 2)

private lemma abs_tanh_le_one' (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
  exact (div_le_one (Real.cosh_pos x)).mpr <| (sq_le_sq₀ (abs_nonneg _)
    (Real.cosh_pos x).le).mp (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq x])

private lemma tanh_ge_div_five {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 5 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hdiv_eq : ((Real.exp x - Real.exp (-x)) / 2) / ((Real.exp x + Real.exp (-x)) / 2) =
      (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
    rw [two_mul, Real.exp_add, Real.exp_neg]; field_simp [hexp_pos.ne']
  have hnum : 2 * x ≤ Real.exp (2 * x) - 1 := by linarith [Real.add_one_le_exp (2 * x)]
  have hexp2_le : Real.exp (2 * x) ≤ Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) * x = (2 : ℕ) * x by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos x).le (Real.exp_le_exp.mpr hx1) 2
  have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hden : Real.exp (2 * x) + 1 < 10 := by nlinarith [Real.exp_pos (1 : ℝ)]
  rw [hdiv_eq, le_div_iff₀ (by positivity)]
  nlinarith [div_mul_cancel₀ x (by norm_num : (5 : ℝ) ≠ 0)]

private noncomputable def sqrtRect (vu x : ℝ) : ℝ := Real.sqrt (max (x - vu) 0)

private lemma isAdmissibleFiringRate_sqrtRect (vu : ℝ) :
    IsAdmissibleFiringRate (sqrtRect vu) vu where
  continuous :=
    Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).max continuous_const)
  zero_of_lt s hs := by
    dsimp only [sqrtRect]; rw [max_eq_right (sub_nonpos.mpr hs.le), Real.sqrt_zero]
  nonneg _ := Real.sqrt_nonneg _
  contDiffOn := by
    have hcd : ContDiffOn ℝ 1 (fun x ↦ Real.sqrt (x - vu)) (Set.Ioi vu) := fun x hx ↦
      ((contDiffAt_id.sub contDiffAt_const).sqrt (sub_pos.mpr hx).ne').contDiffWithinAt
    exact hcd.congr fun x hx ↦ by
      dsimp only [sqrtRect]; rw [max_eq_left (sub_pos.mpr hx).le]
  strictMonoOn x hx y hy hxy := by
    dsimp only [sqrtRect]; rw [max_eq_left (sub_pos.mpr hx).le, max_eq_left (sub_pos.mpr hy).le]
    exact Real.sqrt_lt_sqrt (sub_pos.mpr hx).le (sub_lt_sub_right hxy vu)

private noncomputable def sqrtRectTanhSystem : GateControlSystem where
  tauE := 1; tauI := 1; tauT := 1
  vuE := 0; vuI := 0; vuT := 0
  vE0 := 0; vI0 := 0; vT0 := 0
  alphaCI := 0; xl := 0
  fE := sqrtRect 0; fI := sqrtRect 0; fT := sqrtRect 0
  gSE := Real.tanh; gST := Real.tanh; gLI := Real.tanh; gLT := Real.tanh
  gDI := Real.tanh; gCI := Real.tanh; gET := Real.tanh; gIT := Real.tanh
  varphi := id; psi := id

private lemma isAdmissibleGateSystem_sqrtRectTanh :
    IsAdmissibleGateSystem sqrtRectTanhSystem := by
  have hg : IsAdmissibleSynapticGain Real.tanh := by
    simpa only [one_mul] using isAdmissibleSynapticGain_mul_tanh (c := 1) zero_lt_one
  exact ⟨zero_lt_one, zero_lt_one, zero_lt_one, show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num,
    le_rfl, isAdmissibleFiringRate_sqrtRect 0, isAdmissibleFiringRate_sqrtRect 0,
    isAdmissibleFiringRate_sqrtRect 0, hg, hg, hg, hg, hg, hg, hg, hg,
    isAdmissibleControlResponse_id, isAdmissibleControlResponse_id⟩

/-- **Erratum (Theorem 1 `teo:existenciaunicidad` L308 & `eq:Vtaci` boundedness)**:
assumptions `(F)`–`(H)` do NOT imply that `responseE`/`I`/`T` or `gateField` are globally
Lipschitz (`sqrtRectTanhSystem` with `f_k(s) = √(max s 0)` and `tanh` gains satisfies
`IsAdmissibleGateSystem`), and the two-variable ratio set in `statVT_sub_negPart_le_twoVar`
is not bounded above (`¬ BddAbove`). -/
theorem erratum_teo_existenciaunicidad_nonLipschitz :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p),
      (∀ K : ℝ≥0, ¬ LipschitzWith K (responseE p)) ∧
      (∀ K : ℝ≥0, ¬ LipschitzWith K (responseI p)) ∧
      (∀ K : ℝ≥0, ¬ LipschitzWith K (responseT p)) ∧
      (∀ K : ℝ≥0, ¬ LipschitzWith K (gateField p 0)) ∧
      ¬ BddAbove { r : ℝ | ∃ θI > p.vuI, ∃ θT > p.vuT,
        r = deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT) } := by
  let p := sqrtRectTanhSystem
  have hp := isAdmissibleGateSystem_sqrtRectTanh
  have hr_eq (v : ℝ) : responseE p v = Real.tanh (Real.sqrt (max v 0)) := by
    simp [p, sqrtRectTanhSystem, responseE_apply, sqrtRect]
  have hrI_eq : responseI p = responseE p := rfl
  have hrT_eq : responseT p = responseE p := rfl
  have hnot_lip : ∀ K : ℝ≥0, ¬ LipschitzWith K (responseE p) := fun K hK ↦ by
    let δ : ℝ := min 1 (1 / (6 * ((K : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_leK : δ ≤ 1 / (6 * ((K : ℝ) + 1)) := min_le_right _ _
    have hdist := hK.dist_le_mul (δ ^ 2) 0
    have hr0 : responseE p 0 = 0 := by rw [hr_eq]; simp
    have hry : responseE p (δ ^ 2) = Real.tanh δ := by
      rw [hr_eq, max_eq_left (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
    rw [Real.dist_eq, Real.dist_eq, hry, hr0, sub_zero, sub_zero,
      abs_of_nonneg (by linarith [tanh_ge_div_five hδ_pos.le hδ_le1]),
      abs_of_nonneg (sq_nonneg δ)] at hdist
    have htanh := tanh_ge_div_five hδ_pos.le hδ_le1
    have hKmul : (K : ℝ) * δ ≤ 1 / 6 := by
      calc (K : ℝ) * δ ≤ (K : ℝ) * (1 / (6 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hδ_leK K.coe_nonneg
        _ ≤ 1 / 6 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [K.coe_nonneg]
    have hKsq : (K : ℝ) * δ ^ 2 ≤ δ / 6 := by
      calc (K : ℝ) * δ ^ 2 = ((K : ℝ) * δ) * δ := by ring
        _ ≤ (1 / 6) * δ := mul_le_mul_of_nonneg_right hKmul hδ_pos.le
        _ = δ / 6 := by ring
    linarith
  have hnot_field : ∀ K : ℝ≥0, ¬ LipschitzWith K (gateField p 0) := fun K hK ↦
    hnot_lip K (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      let vx : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, 0, 0]
      let vy : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y, 0, 0]
      have hsub : responseE p x - responseE p y = gateField p 0 vx 2 - gateField p 0 vy 2 := by
        have hI0 : responseI p 0 = 0 := responseI_eq_zero_of_le p (le_rfl : (0 : ℝ) ≤ p.vuI)
        rw [gateField_two, gateField_two]
        change responseE p x - responseE p y =
          (-(0 - 0) + p.gST 0 + p.gLT 0 + responseE p x - responseI p 0) / 1 -
          (-(0 - 0) + p.gST 0 + p.gLT 0 + responseE p y - responseI p 0) / 1
        rw [hI0]; ring
      have hnorm : ‖vx - vy‖ = |x - y| := by
        rw [EuclideanSpace.norm_eq]; simp [vx, vy, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
      calc dist (responseE p x) (responseE p y)
        _ = |gateField p 0 vx 2 - gateField p 0 vy 2| := by rw [Real.dist_eq, hsub]
        _ ≤ ‖gateField p 0 vx - gateField p 0 vy‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
              PiLp.norm_apply_le (gateField p 0 vx - gateField p 0 vy) 2
        _ ≤ (K : ℝ) * dist vx vy := by simpa only [dist_eq_norm] using hK.dist_le_mul vx vy
        _ = (K : ℝ) * dist x y := by rw [dist_eq_norm, hnorm, Real.dist_eq])
  have hderiv_pos {θ : ℝ} (hθ : 0 < θ) :
      HasDerivAt (responseE p) ((1 / Real.cosh (Real.sqrt θ) ^ 2) * (1 / (2 * Real.sqrt θ))) θ := by
    have hd_sqrt : HasDerivAt (fun v ↦ Real.tanh (Real.sqrt v))
        ((1 / Real.cosh (Real.sqrt θ) ^ 2) * (1 / (2 * Real.sqrt θ))) θ :=
      (hasDerivAt_tanh (Real.sqrt θ)).comp θ (Real.hasDerivAt_sqrt hθ.ne')
    refine hd_sqrt.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hθ) fun v hv ↦ ?_)
    dsimp only; rw [hr_eq, max_eq_left (Set.mem_Ioi.mp hv).le]
  have hnot_bdd : ¬ BddAbove { r : ℝ | ∃ θI > p.vuI, ∃ θT > p.vuT,
      r = deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT) } := by
    rintro ⟨M, hM⟩
    set M' : ℝ := max M 1
    have hM'_ge : 1 ≤ M' := le_max_right M 1
    have hM_le : M ≤ M' := le_max_left M 1
    let θI : ℝ := 1 / (256 * (M' + 1) ^ 2)
    have hθI_pos : 0 < θI := by positivity
    have hsqrtI : Real.sqrt θI = 1 / (16 * (M' + 1)) := by
      dsimp only [θI]
      rw [show 1 / (256 * (M' + 1) ^ 2) = (1 / (16 * (M' + 1))) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    have hsqrtI_le1 : Real.sqrt θI ≤ 1 := by
      rw [hsqrtI]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hcosh_lt : Real.cosh (Real.sqrt θI) < 2 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (Real.sqrt θI) < 3 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr hsqrtI_le1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h2 : Real.exp (-Real.sqrt θI) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg θI])
      linarith
    have hcosh_pos : 0 < Real.cosh (Real.sqrt θI) := Real.cosh_pos _
    have hcosh_sq : Real.cosh (Real.sqrt θI) ^ 2 < 4 := by nlinarith
    let dI : ℝ := deriv (responseI p) θI
    have hdI_eq : dI = (1 / Real.cosh (Real.sqrt θI) ^ 2) * (1 / (2 * Real.sqrt θI)) := by
      dsimp only [dI]; rw [hrI_eq, (hderiv_pos hθI_pos).deriv]
    have hdI_gt : 2 * (M' + 1) < dI := by
      have hm1 : M' + 1 ≠ 0 := by positivity
      rw [hdI_eq, hsqrtI,
        show 1 / (2 * (1 / (16 * (M' + 1)))) = 8 * (M' + 1) by field_simp [hm1]; ring]
      rw [hsqrtI] at hcosh_sq
      have h1 : (1 / 4 : ℝ) < 1 / Real.cosh (1 / (16 * (M' + 1))) ^ 2 :=
        one_div_lt_one_div_of_lt (by positivity) hcosh_sq
      nlinarith
    have hdI_pos : 0 < dI := by linarith
    let θT : ℝ := max 1 (dI ^ 2)
    have hθT_pos : 0 < θT := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hsqrtT_ge : dI ≤ Real.sqrt θT := by
      rw [← Real.sqrt_sq hdI_pos.le]; exact Real.sqrt_le_sqrt (le_max_right 1 _)
    let dT : ℝ := deriv (responseT p) θT
    have hdT_eq : dT = (1 / Real.cosh (Real.sqrt θT) ^ 2) * (1 / (2 * Real.sqrt θT)) := by
      dsimp only [dT]; rw [hrT_eq, (hderiv_pos hθT_pos).deriv]
    have hdT_nn : 0 ≤ dT := by rw [hdT_eq]; positivity
    have hdT_le : dT ≤ 1 / (2 * dI) := by
      rw [hdT_eq]
      have hc1 : 1 / Real.cosh (Real.sqrt θT) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh (Real.sqrt θT)])
      have hdiv : 1 / (2 * Real.sqrt θT) ≤ 1 / (2 * dI) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      calc (1 / Real.cosh (Real.sqrt θT) ^ 2) * (1 / (2 * Real.sqrt θT))
        _ ≤ 1 * (1 / (2 * Real.sqrt θT)) := mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = 1 / (2 * Real.sqrt θT) := one_mul _
        _ ≤ 1 / (2 * dI) := hdiv
    have hprod_le : dI * dT ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hdT_le hdI_pos.le).trans_eq (by field_simp [hdI_pos.ne'])
    have hmem : dI / (1 + dI * dT) ≤ M :=
      hM ⟨θI, by simpa [p, sqrtRectTanhSystem] using hθI_pos,
        θT, by simpa [p, sqrtRectTanhSystem] using hθT_pos, rfl⟩
    have hden_pos : 0 < 1 + dI * dT := by positivity
    have hgt : M' < dI / (1 + dI * dT) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    linarith
  exact ⟨p, hp, hnot_lip, fun K hK ↦ hnot_lip K (hrI_eq ▸ hK),
    fun K hK ↦ hnot_lip K (hrT_eq ▸ hK), hnot_field, hnot_bdd⟩

private lemma not_differentiableAt_tanh_sub_neg55 :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ Real.tanh (max (x - (-55)) 0)) (-55) := by
  intro hd
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt)
  have hneg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
      Eventually.of_forall fun n ↦ neg_ne_zero.mpr (by positivity)⟩
  have hlim0 := htend.comp hneg
  have heq0 : (fun n : ℕ ↦ (-(1 / ((n : ℝ) + 1)))⁻¹ •
      (Real.tanh (max ((-55 + -(1 / ((n : ℝ) + 1))) - (-55)) 0) -
        Real.tanh (max ((-55 : ℝ) - (-55)) 0))) = fun _ ↦ (0 : ℝ) := by
    ext n
    have hn : -(1 / ((n : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
    rw [show (-55 + -(1 / ((n : ℝ) + 1)) - (-55 : ℝ)) = -(1 / ((n : ℝ) + 1)) by ring,
      max_eq_right hn]
    simp
  change Tendsto (fun n : ℕ ↦ (-(1 / ((n : ℝ) + 1)))⁻¹ •
      (Real.tanh (max ((-55 + -(1 / ((n : ℝ) + 1))) - (-55)) 0) -
        Real.tanh (max ((-55 : ℝ) - (-55)) 0))) atTop (𝓝 _) at hlim0
  rw [heq0] at hlim0
  have hd0 : deriv (fun x : ℝ ↦ Real.tanh (max (x - (-55)) 0)) (-55) = 0 := by
    rw [hd.hasDerivAt.deriv]
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hpos : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
  have hlim1 := htend.comp hpos
  have heq1 : (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))⁻¹ •
      (Real.tanh (max ((-55 + 1 / ((n : ℝ) + 1)) - (-55)) 0) -
        Real.tanh (max ((-55 : ℝ) - (-55)) 0))) = fun n : ℕ ↦ (1 / ((n : ℝ) + 1))⁻¹ •
      (Real.tanh (0 + 1 / ((n : ℝ) + 1)) - Real.tanh 0) := by
    ext n
    have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [show (-55 + 1 / ((n : ℝ) + 1) - (-55 : ℝ)) = 1 / ((n : ℝ) + 1) by ring,
      max_eq_left hn]
    simp
  change Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))⁻¹ •
      (Real.tanh (max ((-55 + 1 / ((n : ℝ) + 1)) - (-55)) 0) -
        Real.tanh (max ((-55 : ℝ) - (-55)) 0))) atTop (𝓝 _) at hlim1
  rw [heq1] at hlim1
  have ht0 := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_tanh 0)).comp hpos
  have hd1 := tendsto_nhds_unique hlim1 ht0
  rw [hd.hasDerivAt.deriv] at hd1
  rw [hd0, Real.cosh_zero, one_pow, div_one] at hd1
  norm_num at hd1

/-- **Erratum (Theorem 3 threshold kink & Section 4 `ContDiff ℝ 1` narrowing vs Remark 2)**:
on Remark 2's admissible `bcsTanhSystem` with `vE0 = vI0 = vT0 = -55 = vuE = vuI = vuT` and
`xs = xl = 0`, the unique stationary equilibrium sits at the threshold (`statState p 0 k = p.vu_k`),
where `responseE`, `responseI`, `responseT`, and `gateField p 0` are all non-differentiable,
justifying the threshold-avoidance hypotheses in Theorem 3 and explicit `ContDiff ℝ 1` binders in
Section 4. -/
theorem erratum_bcs_nonDifferentiable_at_threshold :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p),
      statState p 0 0 = p.vuE ∧ statState p 0 1 = p.vuI ∧ statState p 0 2 = p.vuT ∧
      ¬ DifferentiableAt ℝ (responseE p) p.vuE ∧
      ¬ DifferentiableAt ℝ (responseI p) p.vuI ∧
      ¬ DifferentiableAt ℝ (responseT p) p.vuT ∧
      ¬ ContDiff ℝ 1 (responseE p) ∧
      ¬ ContDiff ℝ 1 (responseI p) ∧
      ¬ ContDiff ℝ 1 (responseT p) ∧
      ¬ DifferentiableAt ℝ (gateField p 0) (statState p 0) := by
  let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-55) (-55) (-55) 0 0 1 1 1 1 1 1 1 1 1 1 1
  have h1 := zero_lt_one (α := ℝ); have ha : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hp := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-55) (-55) (-55)
    0 ha le_rfl h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  obtain ⟨_, _, htT, hvuE, hvuI, hvuT, hvE0, hvI0, hvT0, hα, hxl⟩ :=
    bcsTanhSystem_scalars 1 1 1 (-55) (-55) (-55) (-55) (-55) (-55) 0 0 1 1 1 1 1 1 1 1 1 1 1
  obtain ⟨hfE, hfI, hfT, hgSE, hgST, hgLI, hgLT, hgDI, _, hgET, hgIT, hφ, _⟩ :=
    bcsTanhSystem_maps 1 1 1 (-55) (-55) (-55) (-55) (-55) (-55) 0 0 1 1 1 1 1 1 1 1 1 1 1
  have hE0 : responseE p (-55) = 0 := responseE_eq_zero_of_le p (by rw [hvuE])
  have hI0 : responseI p (-55) = 0 := responseI_eq_zero_of_le p (by rw [hvuI])
  have hT0 : responseT p (-55) = 0 := responseT_eq_zero_of_le p (by rw [hvuT])
  have h0_stat : gateField p 0 (WithLp.toLp 2 ![-55, -55, -55]) = 0 := by
    rw [gateField_apply, hE0, hI0, hT0, hvE0, hvI0, hvT0, hxl, hα, hgSE, hgLI, hgST, hgLT]
    ext i; fin_cases i <;> simp
  have hstat : statState p 0 = WithLp.toLp 2 ![-55, -55, -55] :=
    (eq_statState_of_gateField_eq_zero p h0_stat).symm
  have hs0 : statState p 0 0 = p.vuE := by rw [hstat, hvuE]; rfl
  have hs1 : statState p 0 1 = p.vuI := by rw [hstat, hvuI]; rfl
  have hs2 : statState p 0 2 = p.vuT := by rw [hstat, hvuT]; rfl
  have hrespE_eq : responseE p = fun v ↦ Real.tanh (max (v - (-55)) 0) := funext fun v ↦ by
    rw [responseE_apply, hgET, hfE]; simp
  have hrespI_eq : responseI p = fun v ↦ Real.tanh (max (v - (-55)) 0) := funext fun v ↦ by
    rw [responseI_apply, hgIT, hfI]; simp
  have hrespT_eq : responseT p = fun v ↦ Real.tanh (max (v - (-55)) 0) := funext fun v ↦ by
    rw [responseT_apply, hgDI, hφ, hfT]; simp
  have hndE : ¬ DifferentiableAt ℝ (responseE p) p.vuE := by
    rw [hrespE_eq]; exact not_differentiableAt_tanh_sub_neg55
  have hndI : ¬ DifferentiableAt ℝ (responseI p) p.vuI := by
    rw [hrespI_eq]; exact not_differentiableAt_tanh_sub_neg55
  have hndT : ¬ DifferentiableAt ℝ (responseT p) p.vuT := by
    rw [hrespT_eq]; exact not_differentiableAt_tanh_sub_neg55
  have hnd_field : ¬ DifferentiableAt ℝ (gateField p 0) (statState p 0) := by
    intro hdiff
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let c0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -55, -55]
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun v ↦ c0 + v • e0
    have hγ_eq : γ (-55) = statState p 0 := by
      rw [hstat]; ext i; fin_cases i <;> simp [γ, c0, e0]
    have hγ_diff : DifferentiableAt ℝ γ (-55) :=
      (differentiableAt_const c0).add ((differentiableAt_id).smul_const e0)
    let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
    have hcomp : DifferentiableAt ℝ (fun v ↦ proj2 (gateField p 0 (γ v))) (-55) :=
      proj2.differentiableAt.comp (-55) ((hγ_eq ▸ hdiff).comp (-55) hγ_diff)
    have hfun : (fun v ↦ proj2 (gateField p 0 (γ v))) = responseE p := by
      ext v
      have h0 : γ v 0 = v := by simp [γ, c0, e0]
      have h1v : γ v 1 = -55 := by simp [γ, c0, e0]
      have h2v : γ v 2 = -55 := by simp [γ, c0, e0]
      change gateField p 0 (γ v) 2 = responseE p v
      rw [gateField_two, h0, h1v, h2v, hI0, hvT0, hxl, hgST, hgLT, htT]; simp
    rw [hfun] at hcomp
    exact hndE hcomp
  exact ⟨p, hp, hs0, hs1, hs2, hndE, hndI, hndT,
    fun hcd ↦ hndE (hcd.differentiable one_ne_zero _),
    fun hcd ↦ hndI (hcd.differentiable one_ne_zero _),
    fun hcd ↦ hndT (hcd.differentiable one_ne_zero _), hnd_field⟩

private noncomputable def flatSmoothRect (vu x : ℝ) : ℝ :=
  (max (x - vu) 0) ^ 2 / (1 + (max (x - vu) 0) ^ 2)

private lemma hasDerivAt_flatSmoothRect (vu x : ℝ) :
    HasDerivAt (flatSmoothRect vu) (2 * max (x - vu) 0 / (1 + max (x - vu) 0 ^ 2) ^ 2) x := by
  have hz {a y : ℝ} (hy : y ≤ a) : flatSmoothRect a y = 0 := by
    dsimp only [flatSmoothRect]; rw [max_eq_right (sub_nonpos.mpr hy)]; ring
  rcases lt_trichotomy x vu with hlt | rfl | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero, zero_div]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hy ↦ hz hy.le
  · rw [sub_self, max_self, mul_zero, zero_div, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhdsWithin_nhds]; refine fun ε hε ↦ ⟨ε, hε, fun t hne ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht ⊢; rw [show flatSmoothRect x x = 0 from hz le_rfl, sub_zero,
      smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div]
    have hbd : |flatSmoothRect x (x + t)| ≤ |t| ^ 2 := by
      rw [abs_of_nonneg (by dsimp only [flatSmoothRect]; positivity)]
      rcases le_or_gt t 0 with hle | hlt; · rw [hz (by linarith)]; positivity
      dsimp only [flatSmoothRect]; rw [show x + t - x = t by ring, max_eq_left hlt.le]
      exact (div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])).trans (by rw [sq_abs])
    exact ((div_le_div_of_nonneg_right hbd (abs_nonneg _)).trans_eq
      (by rw [sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hne)])).trans_lt ht
  · have hd : HasDerivAt (fun t ↦ (t - vu) ^ 2) (2 * (x - vu)) x := by
      simpa [id_eq] using ((hasDerivAt_id x).sub_const vu).fun_pow 2
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    exact ((hd.div (hd.const_add 1) (by positivity)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦ by
        dsimp only [flatSmoothRect, Pi.div_apply]
        rw [max_eq_left (sub_nonneg.mpr hy.le)]).congr_deriv (by ring)

private lemma contDiff_flatSmoothRect (vu : ℝ) : ContDiff ℝ 1 (flatSmoothRect vu) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_flatSmoothRect vu x).differentiableAt, by
    rw [show deriv (flatSmoothRect vu) = fun x ↦ 2 * max (x - vu) 0 /
        (1 + max (x - vu) 0 ^ 2) ^ 2 from funext fun x ↦ (hasDerivAt_flatSmoothRect vu x).deriv]
    have hc : Continuous (fun x : ℝ ↦ max (x - vu) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact (continuous_const.mul hc).div ((continuous_const.add (hc.pow 2)).pow 2)
      fun _ ↦ by positivity⟩

private lemma isAdmissibleFiringRate_flatSmoothRect (vu : ℝ) :
    IsAdmissibleFiringRate (flatSmoothRect vu) vu where
  continuous := (contDiff_flatSmoothRect vu).continuous
  zero_of_lt _ hs := by dsimp only [flatSmoothRect]; rw [max_eq_right (sub_nonpos.mpr hs.le)]; ring
  nonneg _ := by dsimp only [flatSmoothRect]; positivity
  contDiffOn := (contDiff_flatSmoothRect vu).contDiffOn
  strictMonoOn _ hx _ hy hxy := by
    dsimp only [flatSmoothRect]; rw [max_eq_left (sub_pos.mpr hx).le,
      max_eq_left (sub_pos.mpr hy).le, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sub_pos.mpr hx, sub_pos.mpr hy, sub_lt_sub_right hxy vu]

private noncomputable def flatGateSystem (vu vE0 vI0 vT0 c : ℝ) : GateControlSystem where
  tauE := 1; tauI := 1; tauT := 1
  vuE := vu; vuI := vu; vuT := vu
  vE0 := vE0; vI0 := vI0; vT0 := vT0
  alphaCI := 0; xl := 0
  fE := flatSmoothRect vu; fI := flatSmoothRect vu; fT := flatSmoothRect vu
  gSE := fun x ↦ c * Real.tanh x; gST := fun x ↦ c * Real.tanh x
  gLI := fun x ↦ c * Real.tanh x; gLT := fun x ↦ c * Real.tanh x
  gDI := fun x ↦ c * Real.tanh x; gCI := fun x ↦ c * Real.tanh x
  gET := fun x ↦ c * Real.tanh x; gIT := fun x ↦ c * Real.tanh x
  varphi := id; psi := id

private lemma isAdmissibleGateSystem_flat (vu vE0 vI0 vT0 : ℝ) {c : ℝ} (hc : 0 < c) :
    IsAdmissibleGateSystem (flatGateSystem vu vE0 vI0 vT0 c) :=
  let hf := isAdmissibleFiringRate_flatSmoothRect vu
  let hg := isAdmissibleSynapticGain_mul_tanh hc
  ⟨zero_lt_one, zero_lt_one, zero_lt_one, show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num,
    le_rfl, hf, hf, hf, hg, hg, hg, hg, hg, hg, hg, hg,
    isAdmissibleControlResponse_id, isAdmissibleControlResponse_id⟩

private lemma flatGate_reg (vu vE0 vI0 vT0 : ℝ) {c : ℝ} (hc : 0 < c) :
    let p := flatGateSystem vu vE0 vI0 vT0 c
    let _ := isAdmissibleGateSystem_flat vu vE0 vI0 vT0 hc
    LipschitzWith ⟨c, hc.le⟩ (responseE p) ∧ LipschitzWith ⟨c, hc.le⟩ (responseI p) ∧
    LipschitzWith ⟨c, hc.le⟩ (responseT p) ∧ ContDiff ℝ 1 (responseE p) ∧
    ContDiff ℝ 1 (responseI p) ∧ ContDiff ℝ 1 (responseT p) := by
  intro p _
  have hrect_d (s : ℝ) : ‖deriv (flatSmoothRect vu) s‖ ≤ (1 : ℝ≥0) := by
    change |deriv (flatSmoothRect vu) s| ≤ 1
    rw [(hasDerivAt_flatSmoothRect vu s).deriv]; set u := max (s - vu) 0
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2)]) (by positivity)
  have htanh_d (x : ℝ) : ‖deriv (fun t ↦ c * Real.tanh t) x‖ ≤ (⟨c, hc.le⟩ : ℝ≥0) := by
    change |deriv (fun t ↦ c * Real.tanh t) x| ≤ c
    rw [((hasDerivAt_tanh x).const_mul c).deriv, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hc.le ((div_le_one (by positivity)).mpr
      (by nlinarith [Real.one_le_cosh x]))
  have htanh_cd : ContDiff ℝ 1 (fun t ↦ c * Real.tanh t) := by
    rw [show (fun t ↦ c * Real.tanh t) = fun t ↦ c * (Real.sinh t / Real.cosh t) from
      funext fun t ↦ by rw [Real.tanh_eq_sinh_div_cosh]]
    exact contDiff_const.mul
      (Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne')
  have hE_lip : LipschitzWith ⟨c, hc.le⟩ (responseE p) :=
    (mul_one (⟨c, hc.le⟩ : ℝ≥0)) ▸
      lipschitzWith_responseE_of_bounds p (fun s _ ↦ hrect_d s) fun x _ ↦ htanh_d x
  have hI_lip : LipschitzWith ⟨c, hc.le⟩ (responseI p) :=
    (mul_one (⟨c, hc.le⟩ : ℝ≥0)) ▸
      lipschitzWith_responseI_of_bounds p (fun s _ ↦ hrect_d s) fun x _ ↦ htanh_d x
  have hT_lip : LipschitzWith ⟨c, hc.le⟩ (responseT p) :=
    (show ((⟨c, hc.le⟩ : ℝ≥0) * 1 * 1) = (⟨c, hc.le⟩ : ℝ≥0) by rw [mul_one, mul_one]) ▸
      lipschitzWith_responseT_of_bounds p (fun s _ ↦ hrect_d s) (fun x _ ↦ by
        rw [show p.varphi = id from rfl, (hasDerivAt_id x).deriv, Real.norm_eq_abs, abs_one]
        exact le_rfl) fun x _ ↦ htanh_d x
  exact ⟨hE_lip, hI_lip, hT_lip,
    htanh_cd.comp (contDiff_flatSmoothRect vu),
    htanh_cd.comp (contDiff_flatSmoothRect vu),
    htanh_cd.comp (contDiff_flatSmoothRect vu)⟩

private lemma deriv_eq_zero_of_Iic' {f : ℝ → ℝ} {a x : ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hz : ∀ y ≤ a, f y = 0) (hx : x ≤ a) : deriv f x = 0 := by
  have htend : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd_tend : Tendsto (fun n : ℕ ↦ deriv f (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv f x)) :=
    hf_cd.continuous_deriv_one.continuousAt.tendsto.comp htend
  have hzero : (fun n : ℕ ↦ deriv f (x - 1 / ((n : ℝ) + 1))) = fun _ ↦ (0 : ℝ) := by
    ext n
    have hlt : x - 1 / ((n : ℝ) + 1) < a := lt_of_lt_of_le (sub_lt_self x (by positivity)) hx
    exact ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hy ↦ hz _ hy.le)).deriv
  exact tendsto_nhds_unique (hzero ▸ hd_tend) tendsto_const_nhds

private lemma flat_coord_abs_sub_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) (k : Fin 3) (M c : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      |gateField p (xs s) (controlledTrajectory p hE hI hT obj v₀ xs hxs s) k +
        (controlledTrajectory p hE hI hT obj v₀ xs hxs s k - c)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 obj.tf) :
    |controlledTrajectory p hE hI hT obj v₀ xs hxs t k - c| ≤ |v₀ k - c - M| + M := by
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
  have hV_ac : AbsolutelyContinuousOnInterval (fun s ↦ V s k - c) 0 obj.tf := by
    rw [show V = gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀ from
      controlledTrajectory_def p hE hI hT obj v₀ xs hxs]
    exact (proj.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1
        hxs.ae_nonneg v₀)).sub
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hV_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      HasDerivAt (fun r ↦ V r k - c) (gateField p (xs s) (V s) k) s := by
    have hae := ae_hasDerivAt_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀
    rw [← controlledTrajectory_def p hE hI hT obj v₀ xs hxs] at hae
    exact hae.mono fun s hs ↦ ((proj.hasFDerivAt.comp_hasDerivAt s hs).sub_const c)
  have hres := (abs_le_abs_sub_mul_exp_add_of_deriv_add_le (τ := 1) zero_lt_one hM hobj.tf_pos.le
    hV_ac hV_deriv (hbd.mono fun s hs ↦ by simpa only [one_mul] using hs) t ht).2
  have hy0 := congrArg (· k) (controlledTrajectory_zero p hE hI hT obj v₀ xs hxs)
  exact (by simpa [V, hy0] using hres : |V t k - c| ≤ |v₀ k - c - M| + M)

/-- **Erratum (`eq:variacionconstanteP` sign at `.tex:855`)**: on an actual optimal trajectory and
adjoint pair `(V_star, P)` of a `C^1` admissible `GateControlSystem` satisfying `P' = A(t) P + F(t)`
with `Φ(r) = exp r • 1` (`Φ'(t - tf) = A(t) Φ(t - tf)`), `P(0)` equals the `-∫` variation-of-
constants formula (`adjoint_variation_of_constants`) and strictly violates the literal `+∫` sign in
`eq:variacionconstanteP`. -/
theorem erratum_eq_variacionconstanteP_sign :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
      (hxs_star : IsAdmissibleControl obj xs_star)
      (A Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (F : ℝ → (Fin 3 → ℝ)),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      (∀ t ∈ Icc 0 obj.tf, IsUnit (Φ (t - obj.tf)).det) ∧
      (∀ t ∈ Icc 0 obj.tf, ∀ i j : Fin 3,
        HasDerivAt (fun s ↦ Φ (s - obj.tf) i j) ((A t * Φ (t - obj.tf)) i j) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        HasDerivAt (fun s i ↦ P s i) (Matrix.mulVec (A t) (fun i ↦ P t i) + F t) t) ∧
      (fun i ↦ P 0 i) = Matrix.mulVec (Φ (-(obj.tf - 0)))
        (Matrix.mulVec (Φ 0)⁻¹ (fun i ↦ P obj.tf i) -
          ∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) ∧
      (fun i ↦ P 0 i) ≠ Matrix.mulVec (Φ (-(obj.tf - 0)))
        (Matrix.mulVec (Φ 0)⁻¹ (fun i ↦ P obj.tf i) +
          ∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) := by
  let p := flatGateSystem 0 (-20) (-20) (-10) 1
  have hp := isAdmissibleGateSystem_flat 0 (-20) (-20) (-10) zero_lt_one
  obtain ⟨hE, hI, hT, hE_cd, hI_cd, hT_cd⟩ := flatGate_reg 0 (-20) (-20) (-10) zero_lt_one
  let obj : PainControlObjective := ⟨1, 0, 1, 2, id, 1, 1⟩
  have hobj : IsAdmissiblePainObjective obj := ⟨zero_lt_one, le_rfl, zero_le_one, two_pos,
    contDiff_id, zero_lt_one, fun v ↦ by change (1 : ℝ) ≤ deriv id v ∧ deriv id v ≤ 1; simp⟩
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-20, -20, -10]
  obtain ⟨xs_star, hxs_star, hopt⟩ := exists_optimalControl p hE hI hT obj
    (convex_gainPairImage_of_proportional p obj ⟨1, fun a _ ↦ by simp [p, flatGateSystem]⟩) v₀
  let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
  have hV_cont := continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
    hxs_star.ae_nonneg v₀
  let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star hV_cont
  obtain ⟨hP_ac, _, _, hP_ode, _⟩ :=
    pontryagin_adjoint_and_maximization p hE hI hT hE_cd hI_cd hT_cd obj v₀ xs_star hxs_star hopt
  have hV0_le : ∀ t ∈ Icc 0 obj.tf, V_star t 0 ≤ p.vuE := fun t ht ↦ by
    have hbd := flat_coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 0 1 (-20)
      zero_le_one (Eventually.of_forall fun s ↦ by
        rw [show gateField p (xs_star s) (V_star s) 0 + (V_star s 0 - -20) = Real.tanh (xs_star s)
          by simp [p, flatGateSystem, gateField_zero]; ring]
        exact abs_tanh_le_one' _) ht
    have h0 : v₀ 0 = -20 := rfl
    rw [h0] at hbd; norm_num at hbd; change V_star t 0 ≤ 0; linarith [(abs_le.mp hbd).2]
  have hV1_le : ∀ t ∈ Icc 0 obj.tf, V_star t 1 ≤ p.vuI := fun t ht ↦ by
    have hbd := flat_coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 1 1 (-20)
      zero_le_one (Eventually.of_forall fun s ↦ by
        rw [show gateField p (xs_star s) (V_star s) 1 + (V_star s 1 - -20) =
            responseT p (V_star s 2) by
          simp [p, flatGateSystem, gateField_one, responseT_apply]; ring]
        change |1 * Real.tanh _| ≤ 1; rw [one_mul]; exact abs_tanh_le_one' _) ht
    have h1 : v₀ 1 = -20 := rfl
    rw [h1] at hbd; norm_num at hbd; change V_star t 1 ≤ 0; linarith [(abs_le.mp hbd).2]
  have hV2_bd : ∀ t ∈ Icc 0 obj.tf, V_star t 2 ∈ Icc (-12) (-8) := fun t ht ↦ by
    have hbd := flat_coord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 2 1 (-10)
      zero_le_one ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        have hrE := responseE_eq_zero_of_le p (hV0_le s hs)
        have hrI := responseI_eq_zero_of_le p (hV1_le s hs)
        have hgt : gateField p (xs_star s) (V_star s) 2 + (V_star s 2 - -10) =
            Real.tanh (xs_star s) := by
          rw [gateField_two, hrE, hrI]
          simp [p, flatGateSystem]; ring
        rw [hgt]; exact abs_tanh_le_one' _) ht
    have h2 : v₀ 2 = -10 := rfl
    rw [h2] at hbd; norm_num at hbd
    exact ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
  have hV2_le : ∀ t ∈ Icc 0 obj.tf, V_star t 2 ≤ p.vuT := fun t ht ↦ by
    change V_star t 2 ≤ 0; linarith [(hV2_bd t ht).2]
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun r ↦ Real.exp r • 1
  let F : ℝ → (Fin 3 → ℝ) := fun s ↦ ![0, 0, V_star s 2]
  have hΦ_det : ∀ t ∈ Icc 0 obj.tf, IsUnit (Φ (t - obj.tf)).det := fun t _ ↦ by
    simp only [Φ, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact (pow_ne_zero 3 (Real.exp_pos _).ne').isUnit
  have hΦ_deriv : ∀ t ∈ Icc 0 obj.tf, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ Φ (s - obj.tf) i j) ((A t * Φ (t - obj.tf)) i j) t := fun t _ i j ↦ by
    by_cases hij : i = j
    · subst hij
      simpa only [Φ, A, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, id_eq] using ((hasDerivAt_id t).sub_const obj.tf).exp
    · simp only [Φ, A, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, hasDerivAt_const]
  have hP_ode_mat : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      HasDerivAt (fun s i ↦ P s i) (Matrix.mulVec (A t) (fun i ↦ P t i) + F t) t := by
    rw [isPainAdjointODE_def] at hP_ode
    filter_upwards [hP_ode, ae_restrict_mem measurableSet_Icc] with t ht hm
    rw [hasDerivAt_pi]
    intro i
    have hdE : deriv (responseE p) (V_star t 0) = 0 :=
      deriv_eq_zero_of_Iic' hE_cd (fun _ hv ↦ responseE_eq_zero_of_le p hv) (hV0_le t hm)
    have hdI : deriv (responseI p) (V_star t 1) = 0 :=
      deriv_eq_zero_of_Iic' hI_cd (fun _ hv ↦ responseI_eq_zero_of_le p hv) (hV1_le t hm)
    have hdT : deriv (responseT p) (V_star t 2) = 0 :=
      deriv_eq_zero_of_Iic' hT_cd (fun _ hv ↦ responseT_eq_zero_of_le p hv) (hV2_le t hm)
    fin_cases i
    · have h0 := ht.1; rw [hdE, zero_mul, zero_div, sub_zero] at h0
      refine h0.congr_deriv ?_
      simp [A, F, show p.tauE = 1 from rfl]; rfl
    · have h1 := ht.2.1; rw [hdI, zero_mul, zero_div, add_zero] at h1
      refine h1.congr_deriv ?_
      simp [A, F, show p.tauI = 1 from rfl]; rfl
    · have h2 := ht.2.2; rw [hdT, zero_mul, zero_div, sub_zero] at h2
      refine h2.congr_deriv ?_
      simp [A, F, show p.tauT = 1 from rfl]; rfl
  have hF_cont : ContinuousOn F (Icc 0 obj.tf) := continuousOn_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp
    · exact continuousOn_const
    · exact continuousOn_const
    · exact ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hV_cont)
  have hExp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (t - obj.tf)) 0 obj.tf := by
    have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (t - obj.tf)) :=
      Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  let eqv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hP_voc := adjoint_variation_of_constants hobj.tf_pos.le
    (fun i j ↦ (continuousOn_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).integrableOn_Icc)
    hF_cont.integrableOn_Icc (fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simpa only [Φ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hExp_ac
      · simpa only [Φ, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] using
          (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval)
    hΦ_det ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hΦ_deriv t ht)
    (eqv.lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac) hP_ode_mat 0
    (left_mem_Icc.mpr hobj.tf_pos.le)
  change (fun i ↦ P 0 i) = Matrix.mulVec (Φ (-(obj.tf - 0)))
    (Matrix.mulVec (Φ 0)⁻¹ (fun i ↦ P obj.tf i) -
      ∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) at hP_voc
  have hne : (fun i ↦ P 0 i) ≠ Matrix.mulVec (Φ (-(obj.tf - 0)))
      (Matrix.mulVec (Φ 0)⁻¹ (fun i ↦ P obj.tf i) +
        ∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) := by
    intro heq
    have hdiff := congrArg (· (2 : Fin 3)) (hP_voc.symm.trans heq)
    have hsub_eq : Matrix.mulVec (Φ (-(obj.tf - 0)))
        (Matrix.mulVec (Φ 0)⁻¹ (fun i ↦ P obj.tf i) +
          ∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) 2 -
        Matrix.mulVec (Φ (-(obj.tf - 0))) (Matrix.mulVec (Φ 0)⁻¹ (fun i ↦ P obj.tf i) -
          ∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) 2 =
        2 * Matrix.mulVec (Φ (-(obj.tf - 0)))
          (∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) 2 := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
    rw [sub_eq_zero.mpr hdiff.symm] at hsub_eq
    have hΦ_inv (r : ℝ) : (Φ r)⁻¹ = Real.exp (-r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.inv_eq_right_inv (by simp [Φ, smul_smul, ← Real.exp_add])
    have h2_cont : ContinuousOn (fun s ↦ Real.exp (obj.tf - s) * V_star s 2) (Icc 0 obj.tf) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hV_cont)
    have hG_eq : (fun s ↦ Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) =
        fun s ↦ ![0, 0, Real.exp (obj.tf - s) * V_star s 2] := funext fun s ↦ by
      ext i; fin_cases i <;>
        simp [hΦ_inv, F, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
    have hG_int : IntervalIntegrable (fun s ↦ Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s))
        volume 0 obj.tf := by
      rw [hG_eq]
      refine (continuousOn_pi.mpr fun i ↦ ?_).intervalIntegrable_of_Icc hobj.tf_pos.le
      fin_cases i
      · exact (continuousOn_const (c := (0 : ℝ)))
      · exact (continuousOn_const (c := (0 : ℝ)))
      · exact h2_cont
    have hproj : (∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) 2 =
        ∫ s in (0 : ℝ)..obj.tf, Real.exp (obj.tf - s) * V_star s 2 := by
      let clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
      exact (clm.intervalIntegral_comp_comm hG_int).symm.trans
        (intervalIntegral.integral_congr fun s _ ↦ congrArg (· (2 : Fin 3)) (congrFun hG_eq s))
    have hint_neg : ∫ s in (0 : ℝ)..obj.tf, Real.exp (obj.tf - s) * V_star s 2 < 0 := by
      have hle : ∫ s in (0 : ℝ)..obj.tf, Real.exp (obj.tf - s) * V_star s 2 ≤
          ∫ _ in (0 : ℝ)..obj.tf, (-8 : ℝ) :=
        intervalIntegral.integral_mono_on hobj.tf_pos.le (h2_cont.intervalIntegrable_of_Icc
          hobj.tf_pos.le) intervalIntegrable_const fun s hs ↦ by
            have h1 : 1 ≤ Real.exp (obj.tf - s) := Real.one_le_exp (sub_nonneg.mpr hs.2)
            nlinarith [(hV2_bd s hs).2]
      have hc : (∫ _ in (0 : ℝ)..obj.tf, (-8 : ℝ)) = -8 := by
        simp [show obj.tf = 1 from rfl]
      linarith
    have hmul_eq : Matrix.mulVec (Φ (-(obj.tf - 0)))
        (∫ s in (0 : ℝ)..obj.tf, Matrix.mulVec (Φ (-(obj.tf - s)))⁻¹ (F s)) 2 =
        Real.exp (-obj.tf) * ∫ s in (0 : ℝ)..obj.tf, Real.exp (obj.tf - s) * V_star s 2 := by
      rw [show Φ (-(obj.tf - 0)) = Real.exp (-obj.tf) • (1 : Matrix (Fin 3) (Fin 3) ℝ) by
        simp [Φ], Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hproj]
    rw [hmul_eq] at hsub_eq
    have hneg :
        2 * (Real.exp (-obj.tf) *
          ∫ s in (0 : ℝ)..obj.tf, Real.exp (obj.tf - s) * V_star s 2) < 0 :=
      mul_neg_of_pos_of_neg zero_lt_two (mul_neg_of_pos_of_neg (Real.exp_pos _) hint_neg)
    linarith
  exact ⟨p, hp, ⟨1, zero_le_one⟩, ⟨1, zero_le_one⟩, ⟨1, zero_le_one⟩, hE, hI, hT,
    hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star, A, Φ, F, hopt,
    fun t ht ↦ hΦ_det t ht, fun t ht ↦ hΦ_deriv t ht, hP_ode_mat, hP_voc, hne⟩

end RegularityAndSignErrata

section NonUniquenessErratum

private noncomputable def doubleWellClamp (v : ℝ) : ℝ := min (max (v - 21) 0) (9 / 5)

private lemma doubleWellClamp_mem (v : ℝ) : doubleWellClamp v ∈ Icc (0 : ℝ) (9 / 5) :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

private lemma continuous_doubleWellClamp : Continuous doubleWellClamp :=
  ((continuous_id.sub continuous_const).max continuous_const).min continuous_const

private lemma doubleWellClamp_eq_of_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 9 / 5) :
    doubleWellClamp (21 + w) = w := by
  dsimp only [doubleWellClamp]; rw [show 21 + w - 21 = w by ring, max_eq_left hw0, min_eq_left hw1]

private lemma doubleWellClamp_eq_of_le {w : ℝ} (hw : 9 / 5 ≤ w) :
    doubleWellClamp (21 + w) = 9 / 5 := by
  dsimp only [doubleWellClamp]
  rw [show 21 + w - 21 = w by ring, max_eq_left (by linarith), min_eq_right hw]

private noncomputable def doubleWellDeriv (v : ℝ) : ℝ :=
  let u := doubleWellClamp v
  20 - (2 * u + u ^ 2) / (2 * (2 - u)) + (1 / 10) * (u - 1) * ((u - 1) ^ 2 - 9 / 100)

private lemma continuous_doubleWellDeriv : Continuous doubleWellDeriv := by
  have hc := continuous_doubleWellClamp
  have hden : ∀ v : ℝ, 2 * (2 - doubleWellClamp v) ≠ 0 := fun v ↦ by
    have := (doubleWellClamp_mem v).2; linarith
  exact ((continuous_const.sub (((continuous_const.mul hc).add (hc.pow 2)).div
    (continuous_const.mul (continuous_const.sub hc)) hden)).add
    ((continuous_const.mul (hc.sub continuous_const)).mul
      (((hc.sub continuous_const).pow 2).sub continuous_const)))

private lemma doubleWellDeriv_mem (v : ℝ) : doubleWellDeriv v ∈ Icc (1 : ℝ) (1991 / 100) := by
  dsimp only [doubleWellDeriv]; set u := doubleWellClamp v
  obtain ⟨hu0, hu1⟩ := doubleWellClamp_mem v
  have h2u : 0 < 2 - u := by linarith
  have hupper_frac : (2 * u + u ^ 2) / (2 * (2 - u)) ≤ 171 / 10 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hpoly_ge : -(1 : ℝ) ≤ (u - 1) * ((u - 1) ^ 2 - 9 / 100) := by
    have hsq : (u - 1) ^ 2 ≤ 1 := by nlinarith
    have hneg : 0 ≤ (1 + (u - 1)) * (1 + ((u - 1) ^ 2 - 9 / 100)) :=
      mul_nonneg (by linarith) (by linarith [sq_nonneg (u - 1)])
    have hpos : 0 ≤ (1 - (u - 1)) * (1 - ((u - 1) ^ 2 - 9 / 100)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hlower_frac : u / 2 ≤ (2 * u + u ^ 2) / (2 * (2 - u)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg u]
  have hpoly_le : -u / 2 + (1 / 10) * (u - 1) * ((u - 1) ^ 2 - 9 / 100) ≤ -91 / 1000 := by
    have h1 : u * (u * (u - 3)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu0 (mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith))
    have hid : -u / 2 + (1 / 10) * (u - 1) * ((u - 1) ^ 2 - 9 / 100) =
        (1 / 10) * (u * (u * (u - 3)) - (209 / 100) * u - 91 / 100) := by ring
    linarith
  exact ⟨by linarith, by linarith⟩

private noncomputable def doubleWellS (v : ℝ) : ℝ := ∫ t in (21 : ℝ)..v, doubleWellDeriv t

private lemma hasDerivAt_doubleWellS (v : ℝ) : HasDerivAt doubleWellS (doubleWellDeriv v) v :=
  intervalIntegral.integral_hasDerivAt_right (continuous_doubleWellDeriv.intervalIntegrable 21 v)
    (continuous_doubleWellDeriv.stronglyMeasurableAtFilter volume (𝓝 v))
    continuous_doubleWellDeriv.continuousAt

private lemma contDiff_doubleWellS : ContDiff ℝ 1 doubleWellS :=
  contDiff_one_iff_deriv.mpr ⟨fun v ↦ (hasDerivAt_doubleWellS v).differentiableAt,
    (show deriv doubleWellS = doubleWellDeriv from
      funext fun v ↦ (hasDerivAt_doubleWellS v).deriv) ▸ continuous_doubleWellDeriv⟩

private lemma doubleWellS_deriv_mem (v : ℝ) : deriv doubleWellS v ∈ Icc (1 : ℝ) (1991 / 100) :=
  (hasDerivAt_doubleWellS v).deriv ▸ doubleWellDeriv_mem v

private lemma exp_four_gt_39 : (39 : ℝ) < Real.exp 4 := by
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp4 : (27 / 10 : ℝ) ^ 4 < Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    simpa using pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num : 4 ≠ 0)
  linarith [show (39 : ℝ) < (27 / 10 : ℝ) ^ 4 by norm_num]

private noncomputable def costOfW (w : ℝ) : ℝ :=
  -4 * Real.log (1 - w / 2) - 2 * w - w ^ 2 / 4 + doubleWellS (21 + w) - 20 * w

private lemma hasDerivAt_costOfW {w : ℝ} (hw : w < 2) :
    HasDerivAt costOfW ((2 * w + w ^ 2) / (2 * (2 - w)) + doubleWellDeriv (21 + w) - 20) w := by
  have h1w : 1 - w / 2 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun x ↦ -4 * Real.log (1 - x / 2))
      (-4 * ((0 - 1 / 2) / (1 - w / 2))) w :=
    (((hasDerivAt_const w 1).sub ((hasDerivAt_id' w).div_const 2)).log h1w).const_mul (-4)
  have hS : HasDerivAt (fun x ↦ doubleWellS (21 + x)) (doubleWellDeriv (21 + w) * (0 + 1)) w :=
    (hasDerivAt_doubleWellS (21 + w)).comp w ((hasDerivAt_const w 21).add (hasDerivAt_id' w))
  have htot := (((hlog.sub ((hasDerivAt_id' w).const_mul 2)).sub
    (((hasDerivAt_id' w).fun_pow 2).div_const 4)).add hS).sub ((hasDerivAt_id' w).const_mul 20)
  refine htot.congr_deriv ?_
  have h2w : 2 - w ≠ 0 := by linarith
  field_simp [h1w, h2w]; ring

private lemma continuousOn_costOfW : ContinuousOn costOfW (Iio 2) := by
  have hc1 : ContinuousOn (fun w : ℝ ↦ 1 - w / 2) (Iio 2) :=
    continuousOn_const.sub (continuousOn_id.div_const 2)
  have hcS : Continuous (fun w : ℝ ↦ doubleWellS (21 + w)) :=
    contDiff_doubleWellS.continuous.comp (continuous_const.add continuous_id)
  exact ((((continuousOn_const.mul (hc1.log fun w (hw : w < 2) ↦ by linarith)).sub
    (continuousOn_const.mul continuousOn_id)).sub
    ((continuousOn_id.pow 2).div_const 4)).add hcS.continuousOn).sub
    (continuousOn_const.mul continuousOn_id)

private lemma costOfW_min {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 2 * (1 - Real.exp (-4))) :
    costOfW (7 / 10) ≤ costOfW w ∧ costOfW (13 / 10) = costOfW (7 / 10) := by
  have htop_lt2 : 2 * (1 - Real.exp (-4)) < 2 := by linarith [Real.exp_pos (-4 : ℝ)]
  have hI1_sub : Icc (0 : ℝ) (9 / 5) ⊆ Iio 2 := fun _ hx ↦ lt_of_le_of_lt hx.2 (by norm_num)
  have hI2_sub : Icc (9 / 5) (2 * (1 - Real.exp (-4))) ⊆ Iio 2 :=
    fun _ hx ↦ lt_of_le_of_lt hx.2 htop_lt2
  let phi : ℝ → ℝ := fun x ↦ (1 / 40) * ((x - 1) ^ 2 - 9 / 100) ^ 2
  have hphi_deriv (x : ℝ) : HasDerivAt phi ((1 / 10) * (x - 1) * ((x - 1) ^ 2 - 9 / 100)) x :=
    (((((hasDerivAt_id' x).sub_const 1).fun_pow 2).sub_const (9 / 100)).fun_pow 2
      |>.const_mul (1 / 40)).congr_deriv (by ring)
  have hdiff_deriv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (9 / 5)) :
      HasDerivAt (fun t ↦ costOfW t - phi t) 0 x := by
    refine ((hasDerivAt_costOfW (hI1_sub hx)).sub (hphi_deriv x)).congr_deriv ?_
    have hcl : doubleWellClamp (21 + x) = x := doubleWellClamp_eq_of_mem hx.1 hx.2
    dsimp only [doubleWellDeriv]; rw [hcl]; ring
  have hc_sub : ContinuousOn (fun t ↦ costOfW t - phi t) (Icc (0 : ℝ) (9 / 5)) :=
    (continuousOn_costOfW.mono hI1_sub).sub (by fun_prop)
  have hm1 : MonotoneOn (fun t ↦ costOfW t - phi t) (Icc (0 : ℝ) (9 / 5)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc_sub
      (fun x hx ↦ (hdiff_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hdiff_deriv (interior_subset hx)).deriv]
  have ha1 : AntitoneOn (fun t ↦ costOfW t - phi t) (Icc (0 : ℝ) (9 / 5)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc_sub
      (fun x hx ↦ (hdiff_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hdiff_deriv (interior_subset hx)).deriv]
  have h7 : (7 / 10 : ℝ) ∈ Icc (0 : ℝ) (9 / 5) := by norm_num
  have hconst {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (9 / 5)) :
      costOfW x - phi x = costOfW (7 / 10) - phi (7 / 10) := by
    rcases le_total x (7 / 10) with hle | hge
    · exact le_antisymm (hm1 hx h7 hle) (ha1 hx h7 hle)
    · exact le_antisymm (ha1 h7 hx hge) (hm1 h7 hx hge)
  have hphi7 : phi (7 / 10) = 0 := by dsimp only [phi]; norm_num
  have hphi13 : phi (13 / 10) = 0 := by dsimp only [phi]; norm_num
  have h13_eq : costOfW (13 / 10) = costOfW (7 / 10) := by
    have hc13 := hconst (show (13 / 10 : ℝ) ∈ Icc 0 (9 / 5) by norm_num)
    rw [hphi7, hphi13] at hc13; linarith
  have hle_I1 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (9 / 5)) : costOfW (7 / 10) ≤ costOfW x := by
    have hcx := hconst hx; rw [hphi7] at hcx
    have hnn : 0 ≤ phi x := by dsimp only [phi]; positivity
    linarith
  have hm2 : MonotoneOn costOfW (Icc (9 / 5) (2 * (1 - Real.exp (-4)))) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuousOn_costOfW.mono hI2_sub)
      (fun x hx ↦ (hasDerivAt_costOfW (hI2_sub (interior_subset hx))).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx; have hx2 : x < 2 := hI2_sub hx'
        rw [(hasDerivAt_costOfW hx2).deriv]
        have hcl : doubleWellClamp (21 + x) = 9 / 5 := doubleWellClamp_eq_of_le hx'.1
        have h2x : 0 < 2 - x := sub_pos.mpr hx2
        have hfr : 171 / 10 ≤ (2 * x + x ^ 2) / (2 * (2 - x)) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [hx'.1]
        have hdw : doubleWellDeriv (21 + x) = 368 / 125 := by
          dsimp only [doubleWellDeriv]; rw [hcl]; norm_num
        linarith
  refine ⟨?_, h13_eq⟩
  rcases le_total w (9 / 5) with hle | hge
  · exact hle_I1 ⟨hw0, hle⟩
  · have h95_mem : (9 / 5 : ℝ) ∈ Icc (9 / 5) (2 * (1 - Real.exp (-4))) :=
      ⟨le_rfl, hge.trans hw1⟩
    exact (hle_I1 (by norm_num)).trans (hm2 h95_mem ⟨hge, hw1⟩ hge)

private noncomputable def dwC : ℝ := 2 / Real.tanh 1

private lemma dwC_pos : 0 < dwC :=
  div_pos two_pos (by linarith [tanh_ge_div_five zero_le_one le_rfl])

private lemma tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by rw [(hasDerivAt_tanh x).deriv]; positivity

private noncomputable def dwSys : GateControlSystem := flatGateSystem 0 (-20) (-20) 21 dwC

private noncomputable def dwObj : PainControlObjective := ⟨4, 0, 1, 20, doubleWellS, 1, 1991 / 100⟩

private noncomputable def dwV0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-20, -20, 21]

private instance dwSys_admissible : IsAdmissibleGateSystem dwSys :=
  isAdmissibleGateSystem_flat 0 (-20) (-20) 21 dwC_pos

private instance dwObj_admissible : IsAdmissiblePainObjective dwObj :=
  ⟨show (0 : ℝ) < 4 by norm_num, le_rfl, zero_le_one, show (0 : ℝ) < 20 by norm_num,
    contDiff_doubleWellS, zero_lt_one, doubleWellS_deriv_mem⟩

private lemma dwSys_gST_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ dwSys.gST x ∧ dwSys.gST x ≤ 2 := by
  change 0 ≤ dwC * Real.tanh x ∧ dwC * Real.tanh x ≤ 2
  have h0 : 0 ≤ Real.tanh x := Real.tanh_zero ▸ tanh_strictMono.monotone hx0
  have h1 : Real.tanh x ≤ Real.tanh 1 := tanh_strictMono.monotone hx1
  have hth : Real.tanh 1 ≠ 0 := by linarith [tanh_ge_div_five zero_le_one le_rfl]
  have hmul : dwC * Real.tanh 1 = 2 := by dsimp only [dwC]; field_simp [hth]
  exact ⟨mul_nonneg dwC_pos.le h0, (mul_le_mul_of_nonneg_left h1 dwC_pos.le).trans_eq hmul⟩

private lemma flat_adjoint_one_eq_zero (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    {V P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP_ac : AbsolutelyContinuousOnInterval P 0 obj.tf)
    (hP_tf : P obj.tf 1 = 0) (hP_ode : IsPainAdjointODE p obj V P)
    (hI0 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseI p) (V t 1) = 0) :
    ∀ t ∈ Icc 0 obj.tf, P t 1 = 0 := by
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let e : ℝ → ℝ := fun t ↦ Real.exp (-t / p.tauI)
  let w : ℝ → ℝ := fun t ↦ P t 1 * e t
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_id.neg.div_const p.tauI)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 obj.tf :=
    (proj1.lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac).mul
      he_cd.contDiffOn.absolutelyContinuousOnInterval
  have hw_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv w t = 0 := by
    rw [isPainAdjointODE_def] at hP_ode
    filter_upwards [hP_ode, hI0] with t ht hIt
    have he_d : HasDerivAt e (-(1 / p.tauI) * e t) t :=
      ((hasDerivAt_id t).fun_neg.div_const p.tauI).exp.congr_deriv (by dsimp [e]; ring)
    have hP1 : HasDerivAt (fun s ↦ P s 1) (P t 1 / p.tauI) t := by simpa [hIt] using ht.2.1
    exact ((hP1.fun_mul he_d).congr_deriv
      (by dsimp [e]; field_simp [hp.tauI_pos.ne']; ring)).deriv
  intro t ht
  have hw_sub : AbsolutelyContinuousOnInterval w t obj.tf := hw_ac.mono (by
    rw [uIcc_of_le ht.2, uIcc_of_le hobj.tf_pos.le]; exact Icc_subset_Icc_left ht.1)
  have hint0 : (∫ s in t..obj.tf, deriv w s) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw_deriv] with s hs hsm
    rw [uIoc_of_le ht.2] at hsm; exact hs ⟨ht.1.trans hsm.1.le, hsm.2⟩
  have hsub := hw_sub.integral_deriv_eq_sub; rw [hint0] at hsub
  have hwtf : w obj.tf = 0 := by dsimp [w]; rw [hP_tf, zero_mul]
  have hwt : w t = 0 := by linarith
  exact mul_eq_zero.mp hwt |>.resolve_right (Real.exp_pos _).ne'

private lemma dw_traj_props {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE dwSys)) (hI : LipschitzWith KI (responseI dwSys))
    (hT : LipschitzWith KT (responseT dwSys)) (hE_cd : ContDiff ℝ 1 (responseE dwSys))
    (hI_cd : ContDiff ℝ 1 (responseI dwSys)) (hT_cd : ContDiff ℝ 1 (responseT dwSys))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl dwObj xs) :
    let V := controlledTrajectory dwSys hE hI hT dwObj dwV0 xs hxs
    let P := painAdjoint dwSys hE_cd hI_cd hT_cd dwObj V
      (continuousOn_gateTrajectory dwSys hE hI hT dwObj_admissible.tf_pos.le xs hxs.1
        hxs.ae_nonneg dwV0)
    let u : ℝ → ℝ := fun t ↦ V t 2 - 21
    (∀ t ∈ Icc 0 4, V t 0 ≤ -16) ∧ (∀ t ∈ Icc 0 4, P t 1 = 0) ∧ (∀ t ∈ Icc 0 4, 21 ≤ V t 2) ∧
    u 0 = 0 ∧ AbsolutelyContinuousOnInterval u 0 4 ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 →
      IntervalIntegrable (fun s ↦ dwSys.gST (xs s) * Real.exp s) volume a b) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 →
      u b * Real.exp b - u a * Real.exp a = ∫ s in a..b, dwSys.gST (xs s) * Real.exp s) ∧
    u 4 ∈ Icc 0 (2 * (1 - Real.exp (-4))) ∧
    painCost dwSys hE hI hT dwObj dwV0 xs hxs =
      (∫ σ in (0 : ℝ)..4, (441 / 2 + u σ + (1 / 2) * u σ ^ 2)) +
        doubleWellS (21 + u 4) - 20 * u 4 := by
  let V := controlledTrajectory dwSys hE hI hT dwObj dwV0 xs hxs
  have htf : (0 : ℝ) ≤ dwObj.tf := dwObj_admissible.tf_pos.le
  have hV_cont : ContinuousOn V (Icc 0 dwObj.tf) :=
    continuousOn_gateTrajectory dwSys hE hI hT htf xs hxs.1 hxs.ae_nonneg dwV0
  let P := painAdjoint dwSys hE_cd hI_cd hT_cd dwObj V hV_cont
  let u : ℝ → ℝ := fun t ↦ V t 2 - 21
  have hV0_le : ∀ t ∈ Icc 0 4, V t 0 ≤ -16 := fun t ht ↦ by
    have hbd := flat_coord_abs_sub_le dwSys hE hI hT dwObj dwV0 xs hxs 0 2 (-20) zero_le_two
      (hxs.2.mono fun s hs ↦ by
        rw [show gateField dwSys (xs s) (V s) 0 + (V s 0 - -20) = dwSys.gST (xs s) by
          simp [dwSys, flatGateSystem, gateField_zero]; ring]
        have hg := dwSys_gST_bounds hs.1 hs.2; exact abs_le.mpr ⟨by linarith, hg.2⟩) ht
    have h0 : dwV0 0 = -20 := rfl; rw [h0] at hbd; norm_num at hbd
    dsimp only [V]; linarith [(abs_le.mp hbd).2]
  have hV1_le : ∀ t ∈ Icc 0 4, V t 1 ≤ -16 := fun t ht ↦ by
    have hbd := flat_coord_abs_sub_le dwSys hE hI hT dwObj dwV0 xs hxs 1 2 (-20) zero_le_two
      (Eventually.of_forall fun s ↦ by
        rw [show gateField dwSys (xs s) (V s) 1 + (V s 1 - -20) = responseT dwSys (V s 2) by
          simp [dwSys, flatGateSystem, gateField_one, responseT_apply]; ring]
        have hr_mem : flatSmoothRect 0 (V s 2) ∈ Icc (0 : ℝ) 1 := by
          dsimp only [flatSmoothRect]; set z := max (V s 2 - 0) 0
          exact ⟨by positivity, div_le_one_of_le₀ (by linarith [sq_nonneg z]) (by positivity)⟩
        have hg := dwSys_gST_bounds hr_mem.1 hr_mem.2
        change |dwSys.gST (flatSmoothRect 0 (V s 2))| ≤ 2
        exact abs_le.mpr ⟨by linarith, hg.2⟩) ht
    have h1 : dwV0 1 = -20 := rfl; rw [h1] at hbd; norm_num at hbd
    dsimp only [V]; linarith [(abs_le.mp hbd).2]
  obtain ⟨hP_ac, hP_pb, _, hP_ode, _⟩ := painAdjoint_spec dwSys hE_cd hI_cd hT_cd dwObj V hV_cont
  have hP1_zero : ∀ t ∈ Icc 0 4, P t 1 = 0 :=
    flat_adjoint_one_eq_zero dwSys dwObj hP_ac ((congrArg (· (1 : Fin 3)) hP_pb).trans (by simp))
      hP_ode ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        deriv_eq_zero_of_Iic' hI_cd (fun _ hv ↦ responseI_eq_zero_of_le dwSys hv)
          (by change V t 1 ≤ 0; linarith [hV1_le t ht]))
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hu_zero : u 0 = 0 := by
    dsimp only [u]; rw [congrArg (· (2 : Fin 3)) (controlledTrajectory_zero dwSys hE hI hT
      dwObj dwV0 xs hxs)]; simp [dwV0]
  have hu_ac : AbsolutelyContinuousOnInterval u 0 4 := by
    have hVac : AbsolutelyContinuousOnInterval V 0 4 := by
      change AbsolutelyContinuousOnInterval V 0 dwObj.tf
      rw [show V = gateTrajectory dwSys hE hI hT htf xs hxs.1 hxs.ae_nonneg dwV0 from
        controlledTrajectory_def dwSys hE hI hT dwObj dwV0 xs hxs]
      exact absolutelyContinuousOnInterval_gateTrajectory dwSys hE hI hT htf xs hxs.1
        hxs.ae_nonneg dwV0
    exact (proj2.lipschitzWith.comp_absolutelyContinuousOnInterval hVac).sub
      (LipschitzWith.const 21).lipschitzOnWith.absolutelyContinuousOnInterval
  have hu_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 4), HasDerivAt u (-u s + dwSys.gST (xs s)) s := by
    have hae := ae_hasDerivAt_gateTrajectory dwSys hE hI hT htf xs hxs.1 hxs.ae_nonneg dwV0
    rw [← controlledTrajectory_def dwSys hE hI hT dwObj dwV0 xs hxs] at hae
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsm
    have hrE := responseE_eq_zero_of_le dwSys (by change V s 0 ≤ 0; linarith [hV0_le s hsm])
    have hrI := responseI_eq_zero_of_le dwSys (by change V s 1 ≤ 0; linarith [hV1_le s hsm])
    refine ((proj2.hasFDerivAt.comp_hasDerivAt s hs).sub_const 21).congr_deriv ?_
    change gateField dwSys (xs s) (V s) 2 = -(V s 2 - 21) + dwSys.gST (xs s)
    rw [gateField_two, hrE, hrI]; simp [dwSys, flatGateSystem]
  let m : ℝ → ℝ := fun t ↦ u t * Real.exp t
  have hm_ac : AbsolutelyContinuousOnInterval m 0 4 :=
    hu_ac.mul Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval
  have hm_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 4), HasDerivAt m (dwSys.gST (xs s) * Real.exp s) s :=
    hu_deriv.mono fun s hs ↦ ((hs.fun_mul (Real.hasDerivAt_exp s)).congr_deriv (by ring))
  have hm_deriv_ae : ∀ᵐ s : ℝ, s ∈ Icc 0 4 → HasDerivAt m (dwSys.gST (xs s) * Real.exp s) s :=
    (ae_restrict_iff' measurableSet_Icc).mp hm_deriv
  have hm_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 →
      u b * Real.exp b - u a * Real.exp a = ∫ s in a..b, dwSys.gST (xs s) * Real.exp s :=
    fun a b ha hab hb ↦ by
      have hm_ab := hm_ac.mono (by
        rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]; exact Icc_subset_Icc ha hb)
      rw [← hm_ab.integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hm_deriv_ae] with s hs hsm
      rw [uIoc_of_le hab] at hsm; exact (hs ⟨ha.trans hsm.1.le, hsm.2.trans hb⟩).deriv
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 →
      IntervalIntegrable (fun s ↦ dwSys.gST (xs s) * Real.exp s) volume a b :=
    fun a b ha hab hb ↦ by
      have hm_ab := hm_ac.mono (by
        rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]; exact Icc_subset_Icc ha hb)
      refine hm_ab.intervalIntegrable_deriv.congr_ae ?_
      filter_upwards [ae_restrict_of_ae hm_deriv_ae, ae_restrict_mem measurableSet_uIoc] with
        s hs hsm
      rw [uIoc_of_le hab] at hsm; exact (hs ⟨ha.trans hsm.1.le, hsm.2.trans hb⟩).deriv
  have hm_nn {t : ℝ} (ht : t ∈ Icc 0 4) : 0 ≤ u t * Real.exp t := by
    have hi : 0 ≤ ∫ s in Ioc 0 t, dwSys.gST (xs s) * Real.exp s :=
      setIntegral_nonneg_ae measurableSet_Ioc
        (((ae_restrict_iff' measurableSet_Icc).mp hxs.2).mono fun s hs hsm ↦
          have hss := hs ⟨hsm.1.le, hsm.2.trans ht.2⟩
          mul_nonneg (dwSys_gST_bounds hss.1 hss.2).1 (Real.exp_pos _).le)
    rw [← intervalIntegral.integral_of_le ht.1, ← hm_sub 0 t le_rfl ht.1 ht.2, hu_zero, zero_mul,
      sub_zero] at hi
    exact hi
  have hu4_le : u 4 ≤ 2 * (1 - Real.exp (-4)) := by
    have h4 := hm_sub 0 4 le_rfl (by norm_num) le_rfl; rw [hu_zero, zero_mul, sub_zero] at h4
    have hle : ∫ s in (0 : ℝ)..4, dwSys.gST (xs s) * Real.exp s ≤
        ∫ s in (0 : ℝ)..4, 2 * Real.exp s := by
      refine intervalIntegral.integral_mono_ae_restrict (by norm_num) (hg_int 0 4 le_rfl
        (by norm_num) le_rfl) (Continuous.intervalIntegrable (by fun_prop) 0 4) ?_
      filter_upwards [hxs.2] with s hs
      exact mul_le_mul_of_nonneg_right (dwSys_gST_bounds hs.1 hs.2).2 (Real.exp_pos _).le
    have hint2 : (∫ s in (0 : ℝ)..4, 2 * Real.exp s) = 2 * (Real.exp 4 - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (Real.hasDerivAt_exp s).const_mul 2)
        (Continuous.intervalIntegrable (by fun_prop) 0 4), Real.exp_zero]; ring
    have hmul : u 4 * Real.exp 4 ≤ 2 * (Real.exp 4 - 1) := by linarith
    have hdiv := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-4 : ℝ)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hdiv
    have hrhs : 2 * (Real.exp 4 - 1) * Real.exp (-4) = 2 * (1 - Real.exp (-4)) := by
      rw [mul_assoc, sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hu_cont : ContinuousOn u (Icc 0 4) :=
    hu_ac.continuousOn.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)])
  have hquad_int : IntervalIntegrable (fun σ ↦ 441 / 2 + u σ + (1 / 2) * u σ ^ 2) volume 0 4 :=
    ((continuousOn_const.add hu_cont).add (continuousOn_const.mul
      (hu_cont.pow 2))).intervalIntegrable_of_Icc (by norm_num)
  have hcost_eq : ∫ σ in (0 : ℝ)..4, ((1 / 2 : ℝ) * (V σ 2) ^ 2 - 20 * dwSys.gST (xs σ)) =
      (∫ σ in (0 : ℝ)..4, (441 / 2 + u σ + (1 / 2) * u σ ^ 2)) - 20 * u 4 := by
    have hae_eq : ∀ᵐ σ ∂volume, σ ∈ uIoc 0 4 →
        (1 / 2 : ℝ) * (V σ 2) ^ 2 - 20 * dwSys.gST (xs σ) =
          (441 / 2 + u σ + (1 / 2) * u σ ^ 2) - 20 * deriv u σ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_deriv] with σ hσ hσm
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hσm
      have hd := (hσ ⟨hσm.1.le, hσm.2⟩).deriv
      have hv : V σ 2 = 21 + u σ := by dsimp only [u]; ring
      have hg : dwSys.gST (xs σ) = deriv u σ + u σ := by linarith
      rw [hv, hg]; ring
    rw [intervalIntegral.integral_congr_ae hae_eq,
      intervalIntegral.integral_sub hquad_int (hu_ac.intervalIntegrable_deriv.const_mul 20),
      intervalIntegral.integral_const_mul, hu_ac.integral_deriv_eq_sub, hu_zero, sub_zero]
  have hpain : painCost dwSys hE hI hT dwObj dwV0 xs hxs =
      (∫ σ in (0 : ℝ)..4, (441 / 2 + u σ + (1 / 2) * u σ ^ 2)) +
        doubleWellS (21 + u 4) - 20 * u 4 := by
    rw [painCost_def, painCostFromTraj_def]
    change (∫ σ in (0 : ℝ)..4, ((1 / 2 : ℝ) * (V σ 2) ^ 2 - 20 * dwSys.gST (xs σ))) +
      doubleWellS (V 4 2) = _
    rw [hcost_eq, show V 4 2 = 21 + u 4 by dsimp only [u]; ring]; ring
  refine ⟨hV0_le, hP1_zero, fun t ht ↦ ?_, hu_zero, hu_ac, hg_int, hm_sub, ⟨?_, hu4_le⟩, hpain⟩
  · have : 0 ≤ u t := nonneg_of_mul_nonneg_left (hm_nn ht) (Real.exp_pos _)
    dsimp only [u] at this; linarith
  · exact nonneg_of_mul_nonneg_left (hm_nn ⟨by norm_num, le_rfl⟩) (Real.exp_pos _)

private lemma dw_bang_u_eq {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE dwSys)) (hI : LipschitzWith KI (responseI dwSys))
    (hT : LipschitzWith KT (responseT dwSys)) (hE_cd : ContDiff ℝ 1 (responseE dwSys))
    (hI_cd : ContDiff ℝ 1 (responseI dwSys)) (hT_cd : ContDiff ℝ 1 (responseT dwSys))
    {s t : ℝ} (hs : s ∈ Icc 0 4) (ht : t ∈ Icc 0 4) :
    (t ≤ s → bangBangTrajectory dwSys hE hI hT dwObj dwV0 s t 2 - 21 = 0) ∧
    (s ≤ t → bangBangTrajectory dwSys hE hI hT dwObj dwV0 s t 2 - 21 =
      2 * (1 - Real.exp (s - t))) := by
  have hxs := isAdmissibleControl_bangBangControl dwObj s
  obtain ⟨_, _, _, hu0, _, _, hm_sub, _, _⟩ :=
    dw_traj_props hE hI hT hE_cd hI_cd hT_cd (bangBangControl dwObj s) hxs
  have hg0 : dwSys.gST dwObj.xsMin = 0 := by
    change dwC * Real.tanh 0 = 0; rw [Real.tanh_zero, mul_zero]
  have hg1 : dwSys.gST dwObj.xsMax = 2 := by
    change dwC * Real.tanh 1 = 2
    have hth : Real.tanh 1 ≠ 0 := by linarith [tanh_ge_div_five zero_le_one le_rfl]
    dsimp only [dwC]; field_simp [hth]
  have hne : ∀ᵐ σ : ℝ, σ ≠ s := by simp [ae_iff, measure_singleton]
  have hu_le (r : ℝ) (hr0 : 0 ≤ r) (hrs : r ≤ s) (hr4 : r ≤ 4) :
      controlledTrajectory dwSys hE hI hT dwObj dwV0 (bangBangControl dwObj s) hxs r 2 - 21 =
        0 := by
    have hsub := hm_sub 0 r le_rfl hr0 hr4
    dsimp only at hsub hu0; rw [hu0, zero_mul, sub_zero] at hsub
    have hint0 : ∫ σ in (0 : ℝ)..r, dwSys.gST (bangBangControl dwObj s σ) * Real.exp σ = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans
        intervalIntegral.integral_zero
      filter_upwards [hne] with σ hneσ hσm
      rw [uIoc_of_le hr0] at hσm
      rw [bangBangControl_of_lt dwObj (lt_of_le_of_ne (hσm.2.trans hrs) hneσ), hg0, zero_mul]
    rw [hint0] at hsub; exact mul_eq_zero.mp hsub |>.resolve_right (Real.exp_pos _).ne'
  refine ⟨fun hts ↦ ?_, fun hst ↦ ?_⟩
  · rw [bangBangTrajectory_def]; exact hu_le t ht.1 hts ht.2
  · rw [bangBangTrajectory_def]
    have hsub := hm_sub s t hs.1 hst ht.2
    dsimp only at hsub; rw [hu_le s hs.1 le_rfl hs.2, zero_mul, sub_zero] at hsub
    have hint2 : ∫ σ in s..t, dwSys.gST (bangBangControl dwObj s σ) * Real.exp σ =
        2 * (Real.exp t - Real.exp s) := by
      have hcongr : ∫ σ in s..t, dwSys.gST (bangBangControl dwObj s σ) * Real.exp σ =
          ∫ σ in s..t, 2 * Real.exp σ :=
        intervalIntegral.integral_congr fun σ hσm ↦ by
          rw [uIcc_of_le hst] at hσm; rw [bangBangControl_of_le dwObj hσm.1, hg1]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ ↦ (Real.hasDerivAt_exp σ).const_mul 2)
        (Continuous.intervalIntegrable (by fun_prop) s t)]
      ring
    rw [hint2] at hsub; have hmul := congrArg (· * Real.exp (-t)) hsub
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    rw [hmul, mul_assoc, sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ← sub_eq_add_neg]

private lemma dw_cost_ge_bang {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE dwSys)) (hI : LipschitzWith KI (responseI dwSys))
    (hT : LipschitzWith KT (responseT dwSys)) (hE_cd : ContDiff ℝ 1 (responseE dwSys))
    (hI_cd : ContDiff ℝ 1 (responseI dwSys)) (hT_cd : ContDiff ℝ 1 (responseT dwSys))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl dwObj xs) :
    let w := controlledTrajectory dwSys hE hI hT dwObj dwV0 xs hxs 4 2 - 21
    let s := 4 + Real.log (1 - w / 2)
    s ∈ Icc 0 4 ∧
      painCost dwSys hE hI hT dwObj dwV0 (bangBangControl dwObj s)
        (isAdmissibleControl_bangBangControl dwObj s) ≤
      painCost dwSys hE hI hT dwObj dwV0 xs hxs := by
  let u : ℝ → ℝ := fun r ↦ controlledTrajectory dwSys hE hI hT dwObj dwV0 xs hxs r 2 - 21
  obtain ⟨_, _, hu_ge, _, hu_ac, hg_int, hm_sub, ⟨hw0, hw1⟩, hcost⟩ :=
    dw_traj_props hE hI hT hE_cd hI_cd hT_cd xs hxs
  set w : ℝ := u 4; let s := 4 + Real.log (1 - w / 2)
  have h1w_ge : Real.exp (-4) ≤ 1 - w / 2 := by linarith
  have h1w_pos : 0 < 1 - w / 2 := lt_of_lt_of_le (Real.exp_pos _) h1w_ge
  have hs0 : 0 ≤ s := by
    have hlog := Real.log_le_log (Real.exp_pos _) h1w_ge; rw [Real.log_exp] at hlog
    dsimp only [s]; linarith
  have hs4 : s ≤ 4 := by
    have hlog := Real.log_nonpos h1w_pos.le (by linarith); dsimp only [s]; linarith
  have hs : s ∈ Icc 0 4 := ⟨hs0, hs4⟩
  let hb := isAdmissibleControl_bangBangControl dwObj s
  let ub : ℝ → ℝ := fun r ↦
    controlledTrajectory dwSys hE hI hT dwObj dwV0 (bangBangControl dwObj s) hb r 2 - 21
  have hb_traj (r : ℝ) : ub r = bangBangTrajectory dwSys hE hI hT dwObj dwV0 s r 2 - 21 := by
    dsimp only [ub, hb]; rw [bangBangTrajectory_def]
  obtain ⟨_, _, _, _, hub_ac, _, _, _, hb_cost⟩ :=
    dw_traj_props hE hI hT hE_cd hI_cd hT_cd (bangBangControl dwObj s) hb
  have hub4 : ub 4 = w := by
    have h4 := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ⟨by norm_num, le_rfl⟩).2 hs4
    rw [hb_traj 4, h4, show s - 4 = Real.log (1 - w / 2) by dsimp only [s]; ring,
      Real.exp_log h1w_pos]; ring
  have hub_le : ∀ t ∈ Icc 0 4, 0 ≤ ub t ∧ ub t ≤ u t := fun t ht ↦ by
    rcases le_total t s with hle | hge
    · have h0 := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ht).1 hle
      rw [hb_traj t, h0]; exact ⟨le_rfl, by dsimp only [u]; linarith [hu_ge t ht]⟩
    · have hbt := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ht).2 hge
      have hb4 := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ⟨by norm_num, le_rfl⟩).2 hs4
      have hbt_nn : 0 ≤ ub t := by
        rw [hb_traj t, hbt]
        have : Real.exp (s - t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith
      have hle_int : ∫ r in t..4, dwSys.gST (xs r) * Real.exp r ≤
          ∫ r in t..4, 2 * Real.exp r := by
        refine intervalIntegral.integral_mono_ae_restrict ht.2 (hg_int t 4 ht.1 ht.2 le_rfl)
          (Continuous.intervalIntegrable (by fun_prop) t 4) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht.1 le_rfl) hxs.2]
          with r hr
        exact mul_le_mul_of_nonneg_right (dwSys_gST_bounds hr.1 hr.2).2 (Real.exp_pos _).le
      have hint2 : (∫ r in t..4, 2 * Real.exp r) = 2 * (Real.exp 4 - Real.exp t) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ (Real.hasDerivAt_exp r).const_mul 2)
          (Continuous.intervalIntegrable (by fun_prop) t 4)]; ring
      have hdiff_ub : ub 4 * Real.exp 4 - ub t * Real.exp t = 2 * (Real.exp 4 - Real.exp t) := by
        rw [hb_traj 4, hb_traj t, hb4, hbt, mul_assoc, mul_assoc, sub_mul, sub_mul, one_mul,
          one_mul, ← Real.exp_add, ← Real.exp_add, sub_add_cancel, sub_add_cancel]; ring
      have hm4 := hm_sub t 4 ht.1 ht.2 le_rfl
      dsimp only at hm4; change u 4 * Real.exp 4 - u t * Real.exp t = _ at hm4
      dsimp only [w] at hub4; rw [hub4] at hdiff_ub
      have hexp_le : ub t * Real.exp t ≤ u t * Real.exp t := by linarith
      exact ⟨hbt_nn, le_of_mul_le_mul_right hexp_le (Real.exp_pos _)⟩
  have hu_cont : ContinuousOn u (Icc 0 4) :=
    hu_ac.continuousOn.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)])
  have hub_cont : ContinuousOn ub (Icc 0 4) :=
    hub_ac.continuousOn.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)])
  have hmono : ∫ σ in (0 : ℝ)..4, (441 / 2 + ub σ + (1 / 2) * ub σ ^ 2) ≤
      ∫ σ in (0 : ℝ)..4, (441 / 2 + u σ + (1 / 2) * u σ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((continuousOn_const.add hub_cont).add (continuousOn_const.mul
        (hub_cont.pow 2))).intervalIntegrable_of_Icc (by norm_num))
      (((continuousOn_const.add hu_cont).add (continuousOn_const.mul
        (hu_cont.pow 2))).intervalIntegrable_of_Icc (by norm_num)) fun σ hσm ↦ ?_
    obtain ⟨h0, hle⟩ := hub_le σ hσm
    have hsq : ub σ ^ 2 ≤ u σ ^ 2 := by nlinarith
    linarith
  refine ⟨hs, ?_⟩
  change painCost dwSys hE hI hT dwObj dwV0 (bangBangControl dwObj s) hb ≤ _
  dsimp only at hcost hb_cost; dsimp only [u, ub] at hmono hub4
  rw [hb_cost, hcost, hub4]; linarith

private lemma dw_bang_cost_eq {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE dwSys)) (hI : LipschitzWith KI (responseI dwSys))
    (hT : LipschitzWith KT (responseT dwSys)) (hE_cd : ContDiff ℝ 1 (responseE dwSys))
    (hI_cd : ContDiff ℝ 1 (responseI dwSys)) (hT_cd : ContDiff ℝ 1 (responseT dwSys))
    {s : ℝ} (hs : s ∈ Icc 0 4) :
    let w := 2 * (1 - Real.exp (-(4 - s)))
    painCost dwSys hE hI hT dwObj dwV0 (bangBangControl dwObj s)
        (isAdmissibleControl_bangBangControl dwObj s) =
      882 + costOfW w := by
  let hb := isAdmissibleControl_bangBangControl dwObj s
  let u : ℝ → ℝ := fun r ↦
    controlledTrajectory dwSys hE hI hT dwObj dwV0 (bangBangControl dwObj s) hb r 2 - 21
  have hu_traj (r : ℝ) : u r = bangBangTrajectory dwSys hE hI hT dwObj dwV0 s r 2 - 21 := by
    dsimp only [u, hb]; rw [bangBangTrajectory_def]
  obtain ⟨_, _, _, _, hu_ac, _, _, _, hcost⟩ :=
    dw_traj_props hE hI hT hE_cd hI_cd hT_cd (bangBangControl dwObj s) hb
  have hu_cont : ContinuousOn u (Icc 0 4) :=
    hu_ac.continuousOn.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)])
  have hquad_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb4 : b ≤ 4) :
      IntervalIntegrable (fun σ ↦ 441 / 2 + u σ + (1 / 2) * u σ ^ 2) volume a b :=
    (((continuousOn_const.add hu_cont).add (continuousOn_const.mul
      (hu_cont.pow 2))).mono (Icc_subset_Icc ha hb4)).intervalIntegrable_of_Icc hab
  have hint1 : ∫ σ in (0 : ℝ)..s, (441 / 2 + u σ + (1 / 2) * u σ ^ 2) = s * (441 / 2) := by
    have hcongr : ∫ σ in (0 : ℝ)..s, (441 / 2 + u σ + (1 / 2) * u σ ^ 2) =
        ∫ _ in (0 : ℝ)..s, (441 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun σ hσm ↦ by
        rw [uIcc_of_le hs.1] at hσm
        have h0 := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ⟨hσm.1, hσm.2.trans hs.2⟩).1 hσm.2
        rw [hu_traj σ, h0]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  let G : ℝ → ℝ := fun r ↦ (441 / 2 + 4) * r + 6 * Real.exp (-r) - Real.exp (-2 * r)
  have hG_deriv (r : ℝ) :
      HasDerivAt G (441 / 2 + 4 - 6 * Real.exp (-r) + 2 * Real.exp (-2 * r)) r := by
    have hd1 : HasDerivAt (fun t ↦ (441 / 2 + 4) * t) (441 / 2 + 4) r := by
      simpa using (hasDerivAt_id' r).const_mul (441 / 2 + 4)
    have hd2 : HasDerivAt (fun t ↦ 6 * Real.exp (-t)) (6 * (Real.exp (-r) * -1)) r :=
      ((hasDerivAt_id' r).neg.exp).const_mul 6
    have hd3 : HasDerivAt (fun t ↦ Real.exp (-2 * t)) (Real.exp (-2 * r) * -2) r :=
      (((hasDerivAt_id' r).const_mul (-2)).exp).congr_deriv (by ring)
    exact ((hd1.add hd2).sub hd3).congr_deriv (by ring)
  have hint2 : ∫ σ in s..4, (441 / 2 + u σ + (1 / 2) * u σ ^ 2) = G (4 - s) - G 0 := by
    let f : ℝ → ℝ := fun σ ↦
      441 / 2 + 4 - 6 * Real.exp (-(σ - s)) + 2 * Real.exp (-2 * (σ - s))
    have hcongr : ∫ σ in s..4, (441 / 2 + u σ + (1 / 2) * u σ ^ 2) = ∫ σ in s..4, f σ :=
      intervalIntegral.integral_congr fun σ hσm ↦ by
        rw [uIcc_of_le hs.2] at hσm
        have hst := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ⟨hs.1.trans hσm.1, hσm.2⟩).2 hσm.1
        rw [hu_traj σ, hst]; dsimp only [f]
        have hexp2 : Real.exp (s - σ) ^ 2 = Real.exp (-2 * (σ - s)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [show s - σ = -(σ - s) by ring] at hexp2 ⊢
        calc 441 / 2 + 2 * (1 - Real.exp (-(σ - s))) +
              1 / 2 * (2 * (1 - Real.exp (-(σ - s)))) ^ 2
          _ = 441 / 2 + 4 - 6 * Real.exp (-(σ - s)) + 2 * Real.exp (-(σ - s)) ^ 2 := by ring
          _ = _ := by rw [hexp2]
    have hshift : ∫ σ in s..4, f σ =
        ∫ r in (0 : ℝ)..(4 - s), 441 / 2 + 4 - 6 * Real.exp (-r) + 2 * Real.exp (-2 * r) := by
      have hc := (intervalIntegral.integral_comp_add_left f s (a := 0) (b := 4 - s)).symm
      simp only [add_zero, add_sub_cancel, f, add_sub_cancel_left] at hc; exact hc
    rw [hcongr, hshift, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hG_deriv r)
      (Continuous.intervalIntegrable (by fun_prop) 0 (4 - s))]
  have hu4 : u 4 = 2 * (1 - Real.exp (-(4 - s))) := by
    have h4 := (dw_bang_u_eq hE hI hT hE_cd hI_cd hT_cd hs ⟨by norm_num, le_rfl⟩).2 hs.2
    rw [hu_traj 4, h4, neg_sub]
  set w := 2 * (1 - Real.exp (-(4 - s)))
  have hexp_eq : Real.exp (-(4 - s)) = 1 - w / 2 := by dsimp only [w]; ring
  have hlog_eq : Real.log (1 - w / 2) = -(4 - s) := by rw [← hexp_eq, Real.log_exp]
  have hexp2_eq : Real.exp (-2 * (4 - s)) = (1 - w / 2) ^ 2 := by
    rw [show -2 * (4 - s) = -(4 - s) + -(4 - s) by ring, Real.exp_add, hexp_eq, sq]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hquad_int le_rfl hs.1 hs.2) (hquad_int hs.1 hs.2 le_rfl)
  dsimp only at hcost; dsimp only [u] at hsplit hint1 hint2 hu4
  rw [hcost, ← hsplit, hint1, hint2, hu4]; dsimp only [G, costOfW]
  simp only [neg_zero, mul_zero, Real.exp_zero]; rw [hexp_eq, hexp2_eq, hlog_eq]; ring

/-- **Erratum (Theorem 5 `theo:PTdecre` optimal-control non-uniqueness)**: under all assumptions
of Theorem 5 (global `ContDiff ℝ 1` responses, global optimality, `S'_+ < \tau_T Q`,
`P_E* \equiv 0`, and the repaired two-sided sandwich bounds on `K` as well as `eq:Klarge`),
there exist two optimal controls `x_{s,1}^*, x_{s,2}^*` that disagree on a positive-measure
subinterval (`¬ x_{s,1}^* =ᵐ x_{s,2}^*` on `[0, t_f]`). Thus Theorem 5 establishes switching-time
uniqueness per optimal trajectory rather than uniqueness across distinct global minimizers. -/
theorem erratum_theo_PTdecre_nonunique_control :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (K : ℝ)
      (xs₁ xs₂ : ℝ → ℝ) (hxs₁ : IsAdmissibleControl obj xs₁) (hxs₂ : IsAdmissibleControl obj xs₂)
      (t₁ t₂ : ℝ),
      let V₁ := controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁
      let V₂ := controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂
      let P₁ := painAdjoint p hE_cd hI_cd hT_cd obj V₁
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs₁ hxs₁.1
          hxs₁.ae_nonneg v₀)
      let P₂ := painAdjoint p hE_cd hI_cd hT_cd obj V₂
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs₂ hxs₂.1
          hxs₂.ae_nonneg v₀)
      obj.xsMin < obj.xsMax ∧
      obj.dSMax < p.tauT * obj.Q ∧ p.tauT * obj.Q < K ∧
      (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
        (Real.exp (obj.tf / p.tauT) - 1) < K ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        K < p.tauT * V₁ t 2 - (p.tauT / p.tauI) * deriv (responseT p) (V₁ t 2) * P₁ t 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        K < p.tauT * V₂ t 2 - (p.tauT / p.tauI) * deriv (responseT p) (V₂ t 2) * P₂ t 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V₁ t 0) = 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V₂ t 0) = 0) ∧
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs₁ hxs₁ ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs₂ hxs₂ ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      t₁ ∈ Set.Ioo 0 obj.tf ∧ t₂ ∈ Set.Ioo 0 obj.tf ∧ t₁ < t₂ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs₁ t = bangBangControl obj t₁ t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs₂ t = bangBangControl obj t₂ t) ∧
      ¬ (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs₁ t = xs₂ t) := by
  let p := dwSys; have hp : IsAdmissibleGateSystem p := dwSys_admissible
  obtain ⟨hE, hI, hT, hE_cd, hI_cd, hT_cd⟩ := flatGate_reg 0 (-20) (-20) 21 dwC_pos
  let obj := dwObj; have hobj : IsAdmissiblePainObjective obj := dwObj_admissible; let v₀ := dwV0
  let s₁ : ℝ := 4 + Real.log (7 / 20); let s₂ : ℝ := 4 + Real.log (13 / 20)
  have hexp_neg : Real.exp (-4) < 7 / 20 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]; linarith [exp_four_gt_39]
  have hs1_pos : 0 < s₁ := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_neg; rw [Real.log_exp] at hlog
    dsimp only [s₁]; linarith
  have hs1_lt_s2 : s₁ < s₂ := by
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 7 / 20)
      (by norm_num : (7 : ℝ) / 20 < 13 / 20)
    dsimp only [s₁, s₂]; linarith
  have hs2_lt4 : s₂ < 4 := by
    have hlog := Real.log_neg (by norm_num : (0 : ℝ) < 13 / 20) (by norm_num : (13 : ℝ) / 20 < 1)
    dsimp only [s₂]; linarith
  have hs1_mem : s₁ ∈ Icc 0 4 := ⟨hs1_pos.le, (hs1_lt_s2.trans hs2_lt4).le⟩
  have hs2_mem : s₂ ∈ Icc 0 4 := ⟨(hs1_pos.trans hs1_lt_s2).le, hs2_lt4.le⟩
  let xs₁ := bangBangControl obj s₁; let xs₂ := bangBangControl obj s₂
  have hxs₁ := isAdmissibleControl_bangBangControl obj s₁
  have hxs₂ := isAdmissibleControl_bangBangControl obj s₂
  have hw1 : 2 * (1 - Real.exp (-(4 - s₁))) = 13 / 10 := by
    rw [show -(4 - s₁) = Real.log (7 / 20) by dsimp only [s₁]; ring, Real.exp_log (by norm_num)]
    norm_num
  have hw2 : 2 * (1 - Real.exp (-(4 - s₂))) = 7 / 10 := by
    rw [show -(4 - s₂) = Real.log (13 / 20) by dsimp only [s₂]; ring, Real.exp_log (by norm_num)]
    norm_num
  have hcost1_eq : painCost p hE hI hT obj v₀ xs₁ hxs₁ = 882 + costOfW (13 / 10) := by
    simpa only [hw1] using dw_bang_cost_eq hE hI hT hE_cd hI_cd hT_cd hs1_mem
  have hcost2_eq : painCost p hE hI hT obj v₀ xs₂ hxs₂ = 882 + costOfW (7 / 10) := by
    simpa only [hw2] using dw_bang_cost_eq hE hI hT hE_cd hI_cd hT_cd hs2_mem
  have hopt_gen {xs : ℝ → ℝ} (hxs : IsAdmissibleControl obj xs) :
      882 + costOfW (7 / 10) ≤ painCost p hE hI hT obj v₀ xs hxs := by
    obtain ⟨_, _, _, _, _, _, _, hw_mem, _⟩ := dw_traj_props hE hI hT hE_cd hI_cd hT_cd xs hxs
    obtain ⟨hs_w, hle⟩ := dw_cost_ge_bang hE hI hT hE_cd hI_cd hT_cd xs hxs
    let w : ℝ := controlledTrajectory p hE hI hT obj v₀ xs hxs 4 2 - 21
    let sw : ℝ := 4 + Real.log (1 - w / 2)
    have h1w : 0 < 1 - w / 2 := by linarith [hw_mem.2, Real.exp_pos (-4 : ℝ)]
    have hw_back : 2 * (1 - Real.exp (-(4 - sw))) = w := by
      rw [show -(4 - sw) = Real.log (1 - w / 2) by dsimp only [sw]; ring, Real.exp_log h1w]; ring
    have hsw_cost := dw_bang_cost_eq hE hI hT hE_cd hI_cd hT_cd hs_w
    rw [hw_back] at hsw_cost; have hmin := (costOfW_min hw_mem.1 hw_mem.2).1
    change 882 + costOfW (7 / 10) ≤ painCost dwSys hE hI hT dwObj dwV0 xs hxs
    linarith [hle, hsw_cost]
  have h13_eq : costOfW (13 / 10) = costOfW (7 / 10) :=
    (costOfW_min le_rfl (by linarith [Real.exp_pos (-4 : ℝ)])).2
  have hopt1 : ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      painCost p hE hI hT obj v₀ xs₁ hxs₁ ≤ painCost p hE hI hT obj v₀ xs hxs :=
    fun xs hxs ↦ by rw [hcost1_eq, h13_eq]; exact hopt_gen hxs
  have hopt2 : ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      painCost p hE hI hT obj v₀ xs₂ hxs₂ ≤ painCost p hE hI hT obj v₀ xs hxs :=
    fun xs hxs ↦ by rw [hcost2_eq]; exact hopt_gen hxs
  obtain ⟨hV1_0, hP1_1, hV1_2, _, _, _, _, _, _⟩ :=
    dw_traj_props hE hI hT hE_cd hI_cd hT_cd xs₁ hxs₁
  obtain ⟨hV2_0, hP2_1, hV2_2, _, _, _, _, _, _⟩ :=
    dw_traj_props hE hI hT hE_cd hI_cd hT_cd xs₂ hxs₂
  have hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < (41 / 2 : ℝ) := by
    change ((1 : ℝ) * 20 * Real.exp (4 / 1) - 1) / (Real.exp (4 / 1) - 1) < 41 / 2
    rw [div_one, div_lt_iff₀ (by linarith [exp_four_gt_39])]; linarith [exp_four_gt_39]
  have hK_upper1 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      (41 / 2 : ℝ) < p.tauT * controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁ t 2 -
        (p.tauT / p.tauI) * deriv (responseT p)
          (controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁ t 2) *
          painAdjoint p hE_cd hI_cd hT_cd obj (controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁)
            (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs₁ hxs₁.1 hxs₁.ae_nonneg v₀)
            t 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      rw [hP1_1 t ht, mul_zero, sub_zero]
      change (41 / 2 : ℝ) < 1 * controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁ t 2
      linarith [hV1_2 t ht]
  have hK_upper2 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      (41 / 2 : ℝ) < p.tauT * controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂ t 2 -
        (p.tauT / p.tauI) * deriv (responseT p)
          (controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂ t 2) *
          painAdjoint p hE_cd hI_cd hT_cd obj (controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂)
            (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs₂ hxs₂.1 hxs₂.ae_nonneg v₀)
            t 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      rw [hP2_1 t ht, mul_zero, sub_zero]
      change (41 / 2 : ℝ) < 1 * controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂ t 2
      linarith [hV2_2 t ht]
  have hE1 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      deriv (responseE p) (controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁ t 0) = 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      deriv_eq_zero_of_Iic' hE_cd (fun _ hv ↦ responseE_eq_zero_of_le p hv)
        (by change controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁ t 0 ≤ 0; linarith [hV1_0 t ht])
  have hE2 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      deriv (responseE p) (controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂ t 0) = 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      deriv_eq_zero_of_Iic' hE_cd (fun _ hv ↦ responseE_eq_zero_of_le p hv)
        (by change controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂ t 0 ≤ 0; linarith [hV2_0 t ht])
  have hneq : ¬ (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs₁ t = xs₂ t) := fun hae ↦ by
    have hsub_oo : Ioo s₁ s₂ ⊆ {t | xs₁ t ≠ xs₂ t} := fun t ht ↦ by
      have h1 : xs₁ t = 1 := bangBangControl_of_le obj ht.1.le
      have h2 : xs₂ t = 0 := bangBangControl_of_lt obj ht.2
      change xs₁ t ≠ xs₂ t; rw [h1, h2]; norm_num
    have hnull_r := measure_mono_null hsub_oo (ae_iff.mp hae)
    have hsub_icc : Ioo s₁ s₂ ⊆ Icc 0 obj.tf :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc hs1_pos.le hs2_lt4.le)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub_icc,
      Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull_r
    linarith
  exact ⟨p, hp, ⟨dwC, dwC_pos.le⟩, ⟨dwC, dwC_pos.le⟩, ⟨dwC, dwC_pos.le⟩, hE, hI, hT,
    hE_cd, hI_cd, hT_cd, obj, hobj, v₀, 41 / 2, xs₁, xs₂, hxs₁, hxs₂, s₁, s₂,
    by norm_num [obj, dwObj], by norm_num [obj, dwObj, p, dwSys, flatGateSystem],
    by norm_num [obj, dwObj, p, dwSys, flatGateSystem], hKexp, hK_upper1, hK_upper2,
    hE1, hE2, hopt1, hopt2, ⟨hs1_pos, hs1_lt_s2.trans hs2_lt4⟩,
    ⟨hs1_pos.trans hs1_lt_s2, hs2_lt4⟩, hs1_lt_s2, Eventually.of_forall fun _ ↦ rfl,
    Eventually.of_forall fun _ ↦ rfl, hneq⟩

end NonUniquenessErratum

end Papers.arxiv_2501_14821
