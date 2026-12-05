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

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2501_14821.Model

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Global Carathéodory Well-Posedness and A Priori Bounds

This module formalizes Section 3 (`teo:existenciaunicidad`, `eq:Ve`, `eq:Veinfinito`, and
`eq:Veinfinitovariable`) of Gregorio Díaz and Jesús Ildefonso Díaz, *"A bang-bang optimal control
for a nonlinear system modeling the Gate Control Theory of Pain"* (`arXiv:2501.14821`), in Lean
under standard Lean axioms.

## Main declarations

* `isCaratheodoryLipschitzOn_gateField`, `gateTrajectory`, `existsUnique_gateTrajectory`: global
  $L^1$-Carathéodory-Lipschitz well-posedness and uniqueness on `[0, t_f]`.
* `abs_le_abs_sub_mul_exp_add_of_deriv_add_le`, `gateTrajectory_abs_E_le`,
  `gateTrajectory_abs_I_le`, `gateTrajectory_abs_T_le`: componentwise exponential a priori
  estimates on `[0, t_f]`.
* `eq_add_integral_of_deriv_excitatory`, `eq_const_excitatory_of_deriv`,
  `tendsto_excitatory_of_tendsto_control`: explicit variation-of-constants representation for the
  uncoupled excitatory potential `V_E(t)` and convergence `V_E(t) → V_{E0} + g_{sE}(x_s)` as
  `t → ∞` when `x_s(t) → x_s`.

## Source correspondence

* Theorem 1 (`teo:existenciaunicidad`): `isCaratheodoryLipschitzOn_gateField`, `gateTrajectory`,
  `existsUnique_gateTrajectory`, `abs_le_abs_sub_mul_exp_add_of_deriv_add_le`,
  `gateTrajectory_abs_E_le`, `gateTrajectory_abs_I_le`, `gateTrajectory_abs_T_le`.
* Equations `eq:Ve`, `eq:Veinfinito` & Remark `eq:Veinfinitovariable`:
  `eq_add_integral_of_deriv_excitatory`, `eq_const_excitatory_of_deriv`,
  `tendsto_excitatory_of_tendsto_control`.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` regarding explicit global `LipschitzWith` hypotheses on
`responseE`, `responseI`, and `responseT` (since `(F)`–`(H)` permit unbounded derivatives near
thresholds; see `erratum_teo_existenciaunicidad_nonLipschitz`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

section WellPosedness

private lemma abs_div_le_div {a τ C : ℝ} (hτ : 0 < τ) (h : |a| ≤ C) : |a / τ| ≤ C / τ := by
  rw [abs_div, abs_of_pos hτ]; exact div_le_div_of_nonneg_right h hτ.le

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma euclideanSpace_three_norm_le_sum_abs (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs (w 0), ← sq_abs (w 1),
      ← sq_abs (w 2)]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
  exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq

private lemma continuous_toLp_three :
    Continuous (fun z : ℝ × ℝ × ℝ ↦ (WithLp.toLp 2 ![z.1, z.2.1, z.2.2] :
      EuclideanSpace ℝ (Fin 3))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma aestronglyMeasurable_gateField (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {tf : ℝ} (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t)
    (v : EuclideanSpace ℝ (Fin 3)) :
    AEStronglyMeasurable (fun t ↦ gateField p (xs t) v) (volume.restrict (Icc 0 tf)) := by
  have hgSE_cont : Continuous (fun x ↦ p.gSE (max x 0)) :=
    hp.gSE_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  have hgST_cont : Continuous (fun x ↦ p.gST (max x 0)) :=
    hp.gST_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) := fun x ↦ WithLp.toLp 2
    ![ (-(v 0 - p.vE0) + p.gSE (max x 0)) / p.tauE,
       (-(v 1 - p.vI0) + p.gLI p.xl + responseT p (v 2) + p.alphaCI * p.gCI (p.psi p.xl)) /
         p.tauI,
       (-(v 2 - p.vT0) + p.gST (max x 0) + p.gLT p.xl + responseE p (v 0) - responseI p (v 1)) /
         p.tauT ]
  have hΦ_cont : Continuous Φ := by
    refine continuous_toLp_three.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) <;> fun_prop
  refine (hΦ_cont.comp_aestronglyMeasurable hxs_m).congr ?_
  filter_upwards [hxs_nn] with t ht
  simp only [Φ, max_eq_left ht, gateField_def]

/-- **Carathéodory-Lipschitz regularity of the Gate Control vector field.** -/
theorem isCaratheodoryLipschitzOn_gateField (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) :
    ODE.IsCaratheodoryLipschitzOn (fun t v ↦ gateField p (xs t) v) 0 tf
      (fun _ ↦ (gateLipschitzConst p KE KI KT : ℝ)) := by
  refine ⟨htf, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _,
    fun v ↦ aestronglyMeasurable_gateField p xs hxs_m hxs_nn v, ?_,
    Eventually.of_forall fun t u v ↦ ?_⟩
  · obtain ⟨MSE, _, hMSE⟩ := hp.gSE_adm.exists_nonneg_bound
    obtain ⟨MST, _, hMST⟩ := hp.gST_adm.exists_nonneg_bound
    let C₀ : ℝ := (|p.vE0| + MSE) / p.tauE +
      (|p.vI0| + |p.gLI p.xl| + |responseT p 0| + |p.alphaCI * p.gCI (p.psi p.xl)|) / p.tauI +
      (|p.vT0| + MST + |p.gLT p.xl| + |responseE p 0| + |responseI p 0|) / p.tauT
    refine (integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_gateField p xs hxs_m hxs_nn 0) ?_
    filter_upwards [hxs_nn] with t ht
    have h0 : |gateField p (xs t) 0 0| ≤ (|p.vE0| + MSE) / p.tauE := by
      simp only [gateField_zero, PiLp.zero_apply, zero_sub, neg_neg]
      have ha := abs_add_le p.vE0 (p.gSE (xs t))
      rw [abs_of_nonneg (hp.gSE_adm.nonneg _ ht)] at ha
      exact abs_div_le_div hp.tauE_pos (by linarith [hMSE _ ht])
    have h1 : |gateField p (xs t) 0 1| ≤ (|p.vI0| + |p.gLI p.xl| + |responseT p 0| +
        |p.alphaCI * p.gCI (p.psi p.xl)|) / p.tauI := by
      simp only [gateField_one, PiLp.zero_apply, zero_sub, neg_neg]
      exact abs_div_le_div hp.tauI_pos (abs_add4_le _ _ _ _)
    have h2 : |gateField p (xs t) 0 2| ≤ (|p.vT0| + MST + |p.gLT p.xl| +
        |responseE p 0| + |responseI p 0|) / p.tauT := by
      simp only [gateField_two, PiLp.zero_apply, zero_sub, neg_neg]
      have ha := abs_sub (p.vT0 + p.gST (xs t) + p.gLT p.xl + responseE p 0) (responseI p 0)
      have hb := abs_add4_le p.vT0 (p.gST (xs t)) (p.gLT p.xl) (responseE p 0)
      rw [abs_of_nonneg (hp.gST_adm.nonneg _ ht)] at hb
      exact abs_div_le_div hp.tauT_pos (by linarith [hMST _ ht])
    exact (euclideanSpace_three_norm_le_sum_abs (gateField p (xs t) 0)).trans (by linarith)
  · simpa only [dist_eq_norm] using (lipschitzWith_gateField p hE hI hT (xs t)).dist_le_mul u v

/-- Unique global Carathéodory trajectory on `[0, t_f]` for the Gate Control Theory initial
value problem starting at `v₀ : EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def gateTrajectory (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m hxs_nn).forwardSol v₀

/-- Definitional unfolding of `gateTrajectory`. -/
theorem gateTrajectory_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ =
      (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m hxs_nn).forwardSol v₀ := rfl

/-- Initial condition `gateTrajectory ... 0 = v₀`. -/
@[simp, grind =]
theorem gateTrajectory_zero (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ 0 = v₀ :=
  (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m hxs_nn).forwardSol_initial v₀

/-- Continuity of `gateTrajectory` on `[0, t_f]`. -/
theorem continuousOn_gateTrajectory (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀) (Icc 0 tf) :=
  (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m hxs_nn).continuousOn_forwardSol v₀

/-- Absolute continuity of `gateTrajectory` on `[0, t_f]`. -/
theorem absolutelyContinuousOnInterval_gateTrajectory (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    AbsolutelyContinuousOnInterval (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀) 0 tf :=
  (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m
    hxs_nn).absolutelyContinuousOnInterval_forwardSol v₀

/-- Integral equation satisfied by `gateTrajectory` on `[0, t_f]`. -/
theorem gateTrajectory_eq_add_intervalIntegral (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t =
      v₀ + ∫ s in (0 : ℝ)..t,
        gateField p (xs s) (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ s) := by
  simpa only [gateTrajectory_def, gateTrajectory_zero] using
    (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m
      hxs_nn).forwardSol_eq_add_intervalIntegral v₀ t ht

/-- Almost-everywhere differential equation satisfied by `gateTrajectory` on `[0, t_f]`. -/
theorem ae_hasDerivAt_gateTrajectory (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀)
        (gateField p (xs t) (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t)) t :=
  (isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m hxs_nn).ae_hasDerivAt_forwardSol v₀

/-- **Global existence and uniqueness of Carathéodory solutions** (`teo:existenciaunicidad`). -/
theorem existsUnique_gateTrajectory (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ V : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval V 0 tf ∧ V 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt V (gateField p (xs t) (V t)) t) ∧
      ∀ W : ℝ → EuclideanSpace ℝ (Fin 3),
        AbsolutelyContinuousOnInterval W 0 tf → W 0 = v₀ →
        (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt W (gateField p (xs t) (W t)) t) →
        EqOn W V (Icc 0 tf) := by
  have hcar := isCaratheodoryLipschitzOn_gateField p hE hI hT htf xs hxs_m hxs_nn
  refine ⟨gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀,
    hcar.absolutelyContinuousOnInterval_forwardSol v₀, hcar.forwardSol_initial v₀,
    hcar.ae_hasDerivAt_forwardSol v₀, fun W hW_ac hW₀ hW_deriv ↦ ?_⟩
  have hW_cont : ContinuousOn W (Icc 0 tf) := uIcc_of_le htf ▸ hW_ac.continuousOn
  exact hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hW_cont fun t ht ↦ by
    rw [← hW₀]
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htf
      (hcar.integrableOn_comp hW_cont)).mp ⟨hW_ac, hW_deriv⟩ t ht

/-- **Scalar linear differential inequality estimate**: if `y` is absolutely continuous on
`[0, t_f]` with a.e. derivative `y'` satisfying `|τ * y'(t) + y(t)| ≤ M` for `τ > 0` and
`M ≥ 0`, then for every `t ∈ [0, t_f]`,
`|y(t)| ≤ |y(0) - M| * exp(-t / τ) + M ≤ |y(0) - M| + M`. -/
theorem abs_le_abs_sub_mul_exp_add_of_deriv_add_le {y y' : ℝ → ℝ} {τ M tf : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M) (htf : 0 ≤ tf)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 tf)
    (hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt y (y' t) t)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 tf), |τ * y' t + y t| ≤ M) :
    ∀ t ∈ Icc 0 tf,
      |y t| ≤ |y 0 - M| * Real.exp (-t / τ) + M ∧ |y t| ≤ |y 0 - M| + M := by
  let e : ℝ → ℝ := fun t ↦ Real.exp (t / τ)
  let z : ℝ → ℝ := fun t ↦ e t * y t
  let g : ℝ → ℝ := fun t ↦ (e t / τ) * (τ * y' t + y t)
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_id.div_const τ)
  have hz_ac := he_cd.contDiffOn.absolutelyContinuousOnInterval.mul hy_ac
  have hz_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt z (g t) t := by
    filter_upwards [hy_deriv] with t ht
    refine (((hasDerivAt_id t).div_const τ).exp.mul ht).congr_deriv ?_
    simp only [g, e, id_eq]; field_simp [hτ.ne']; ring
  have hg_int : IntegrableOn g (Icc 0 tf) := by
    have hy_cont : ContinuousOn y (Icc 0 tf) := uIcc_of_le htf ▸ hy_ac.continuousOn
    have hy'_meas : AEStronglyMeasurable y' (volume.restrict (Icc 0 tf)) :=
      (measurable_deriv y).aestronglyMeasurable.congr
        (Eventually.mono hy_deriv fun _ ht ↦ ht.deriv)
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 tf)) :=
      ((he_cd.continuous.div_const τ).aestronglyMeasurable).mul
        ((hy'_meas.const_mul τ).add (hy_cont.aestronglyMeasurable measurableSet_Icc))
    refine (integrableOn_const (C := (Real.exp (tf / τ) / τ) * M)
      (hs := measure_Icc_lt_top.ne)).mono' hg_meas ?_
    filter_upwards [hbound, ae_restrict_mem measurableSet_Icc] with t hbt ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hτ)]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hτ.le)) hτ.le)
      hbt (abs_nonneg _) (div_pos (Real.exp_pos _) hτ).le
  have hz_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htf hg_int).mp ⟨hz_ac, hz_deriv⟩
  intro t ht
  have h_e_int : (∫ s in 0..t, e s / τ) = e t - 1 := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt e (e s / τ) s := fun s _ ↦ by
      simpa only [e, id_eq, mul_one_div] using ((hasDerivAt_id s).div_const τ).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((he_cd.continuous.div_const τ).intervalIntegrable 0 t)]; simp [e]
  have hg_it := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg_int.mono_set (Icc_subset_Icc_right ht.2))
  have hz0 : z 0 = y 0 := by simp [z, e]
  have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hbound
  have he_it : IntervalIntegrable (fun s ↦ (e s / τ) * M) volume 0 t :=
    ((he_cd.continuous.div_const τ).mul continuous_const).intervalIntegrable (μ := volume) 0 t
  have he_neg_it : IntervalIntegrable (fun s ↦ (e s / τ) * (-M)) volume 0 t :=
    ((he_cd.continuous.div_const τ).mul continuous_const).intervalIntegrable (μ := volume) 0 t
  have hzt : z t = y 0 + ∫ s in (0 : ℝ)..t, g s := by
    have h := hz_eq t ht
    simp only [Pi.mul_apply, show e 0 = 1 by simp [e], one_mul] at h
    exact h
  have hz_upper : z t ≤ y 0 + M * (e t - 1) := by
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 hg_it he_it
      (Eventually.mono hsub_ae fun s hs ↦
        mul_le_mul_of_nonneg_left (abs_le.mp hs).2 (div_pos (Real.exp_pos _) hτ).le)
    have hint_M : (∫ s in (0 : ℝ)..t, (e s / τ) * M) = M * (e t - 1) := by
      rw [intervalIntegral.integral_mul_const (f := fun s ↦ e s / τ), h_e_int, mul_comm]
    linarith [hzt, hmono, hint_M]
  have hz_lower : y 0 - M * (e t - 1) ≤ z t := by
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 he_neg_it hg_it
      (Eventually.mono hsub_ae fun s hs ↦
        mul_le_mul_of_nonneg_left (abs_le.mp hs).1 (div_pos (Real.exp_pos _) hτ).le)
    have hint_negM : (∫ s in (0 : ℝ)..t, (e s / τ) * (-M)) = -M * (e t - 1) := by
      rw [intervalIntegral.integral_mul_const (f := fun s ↦ e s / τ), h_e_int]; ring
    linarith [hzt, hmono, hint_negM]
  have hexp_pos : 0 ≤ Real.exp (-t / τ) := (Real.exp_pos _).le
  have hexp_cancel : Real.exp (-t / τ) * e t = 1 := by
    simp only [e, ← Real.exp_add]; rw [show -t / τ + t / τ = 0 by ring, Real.exp_zero]
  have hexp_lin (a b : ℝ) :
      Real.exp (-t / τ) * (a + b * (e t - 1)) = (a - b) * Real.exp (-t / τ) + b := by
    calc Real.exp (-t / τ) * (a + b * (e t - 1))
      _ = (a - b) * Real.exp (-t / τ) + b * (Real.exp (-t / τ) * e t) := by ring
      _ = (a - b) * Real.exp (-t / τ) + b := by rw [hexp_cancel, mul_one]
  have hy_eq : y t = Real.exp (-t / τ) * z t := by simp only [z, ← mul_assoc, hexp_cancel, one_mul]
  have hy_upper : y t ≤ |y 0 - M| * Real.exp (-t / τ) + M := by
    have h1 := (mul_le_mul_of_nonneg_left hz_upper hexp_pos).trans_eq (hexp_lin (y 0) M)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (y 0 - M)) hexp_pos; linarith
  have hy_lower : -(|y 0 - M| * Real.exp (-t / τ) + M) ≤ y t := by
    have hneg_le : -y 0 - M ≤ |y 0 - M| := by linarith [le_abs_self (M - y 0), abs_sub_comm M (y 0)]
    have h1 : Real.exp (-t / τ) * (-z t) ≤ (-y 0 - M) * Real.exp (-t / τ) + M :=
      (mul_le_mul_of_nonneg_left (neg_le_neg hz_lower) hexp_pos).trans_eq
        (by rw [show -(y 0 - M * (e t - 1)) = -y 0 + M * (e t - 1) by ring, hexp_lin (-y 0) M])
    have h2 := mul_le_mul_of_nonneg_right hneg_le hexp_pos
    have hneg_y : -y t = Real.exp (-t / τ) * (-z t) := by rw [hy_eq]; ring
    linarith
  have habs_exp : |y t| ≤ |y 0 - M| * Real.exp (-t / τ) + M := abs_le.mpr ⟨hy_lower, hy_upper⟩
  have hexp_le1 : Real.exp (-t / τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hτ.le)
  exact ⟨habs_exp, by linarith [mul_le_of_le_one_right (abs_nonneg (y 0 - M)) hexp_le1]⟩

private lemma gateTrajectory_coord_abs_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      |τ * gateField p (xs t) (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t) i +
        gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t i| ≤ M) :
    ∀ t ∈ Icc 0 tf,
      |gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t i| ≤
        |gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ 0 i - M| * Real.exp (-t / τ) + M ∧
      |gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t i| ≤
        |gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ 0 i - M| + M := by
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  exact abs_le_abs_sub_mul_exp_add_of_deriv_add_le hτ hM htf
    (proj.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀))
    (Eventually.mono (ae_hasDerivAt_gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀)
      fun t ht ↦ proj.hasFDerivAt.comp_hasDerivAt t ht) hbound

/-- **Exponential a priori bound for the excitatory potential `V_E`** (`teo:existenciaunicidad`). -/
theorem gateTrajectory_abs_E_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let V := gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀
    ∃ ME : ℝ, 0 < ME ∧ ∀ t ∈ Icc 0 tf,
      |V t 0| ≤ |V 0 0 - ME| * Real.exp (-t / p.tauE) + ME ∧ |V t 0| ≤ |V 0 0 - ME| + ME := by
  obtain ⟨MSE, _, hMSE⟩ := hp.gSE_adm.exists_nonneg_bound
  refine ⟨|p.vE0| + MSE + 1, by positivity,
    gateTrajectory_coord_abs_le p hE hI hT htf xs hxs_m hxs_nn v₀ 0 hp.tauE_pos (by positivity) ?_⟩
  filter_upwards [hxs_nn] with t ht
  rw [show p.tauE * gateField p (xs t) (gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t) 0 +
    gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀ t 0 = p.vE0 + p.gSE (xs t) by
    simp only [gateField_zero]; field_simp [hp.tauE_pos.ne']; ring]
  have ha := abs_add_le p.vE0 (p.gSE (xs t))
  rw [abs_of_nonneg (hp.gSE_adm.nonneg _ ht)] at ha; linarith [hMSE _ ht]

/-- **Exponential a priori bound for the inhibitory potential `V_I`** (`teo:existenciaunicidad`). -/
theorem gateTrajectory_abs_I_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let V := gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀
    ∃ MI : ℝ, 0 < MI ∧ ∀ t ∈ Icc 0 tf,
      |V t 1| ≤ |V 0 1 - MI| * Real.exp (-t / p.tauI) + MI ∧ |V t 1| ≤ |V 0 1 - MI| + MI := by
  intro V
  obtain ⟨MT_resp, _, hMT_resp⟩ := exists_nonneg_bound_responseT p
  refine ⟨|p.vI0| + |p.gLI p.xl| + MT_resp + |p.alphaCI * p.gCI (p.psi p.xl)| + 1, by positivity,
    gateTrajectory_coord_abs_le p hE hI hT htf xs hxs_m hxs_nn v₀ 1 hp.tauI_pos
      (by positivity) (Eventually.of_forall fun t ↦ ?_)⟩
  rw [show p.tauI * gateField p (xs t) (V t) 1 + V t 1 =
    p.vI0 + p.gLI p.xl + responseT p (V t 2) + p.alphaCI * p.gCI (p.psi p.xl) by
    simp only [gateField_one]; field_simp [hp.tauI_pos.ne']; ring]
  have ha := abs_add4_le p.vI0 (p.gLI p.xl) (responseT p (V t 2))
    (p.alphaCI * p.gCI (p.psi p.xl))
  rw [abs_of_nonneg (responseT_nonneg p (V t 2))] at ha; linarith [hMT_resp (V t 2)]

/-- **Exponential a priori bound for the T-cell potential `V_T`** (`teo:existenciaunicidad`). -/
theorem gateTrajectory_abs_T_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let V := gateTrajectory p hE hI hT htf xs hxs_m hxs_nn v₀
    ∃ MT : ℝ, 0 < MT ∧ ∀ t ∈ Icc 0 tf,
      |V t 2| ≤ |V 0 2 - MT| * Real.exp (-t / p.tauT) + MT ∧ |V t 2| ≤ |V 0 2 - MT| + MT := by
  intro V
  obtain ⟨MST, _, hMST⟩ := hp.gST_adm.exists_nonneg_bound
  obtain ⟨ME_resp, _, hME_resp⟩ := exists_nonneg_bound_responseE p
  obtain ⟨MI_resp, _, hMI_resp⟩ := exists_nonneg_bound_responseI p
  refine ⟨|p.vT0| + MST + |p.gLT p.xl| + ME_resp + MI_resp + 1, by positivity,
    gateTrajectory_coord_abs_le p hE hI hT htf xs hxs_m hxs_nn v₀ 2 hp.tauT_pos
      (by positivity) ?_⟩
  filter_upwards [hxs_nn] with t ht
  rw [show p.tauT * gateField p (xs t) (V t) 2 + V t 2 =
    p.vT0 + p.gST (xs t) + p.gLT p.xl + responseE p (V t 0) - responseI p (V t 1) by
    simp only [gateField_two]; field_simp [hp.tauT_pos.ne']; ring]
  have ha := abs_sub (p.vT0 + p.gST (xs t) + p.gLT p.xl + responseE p (V t 0))
    (responseI p (V t 1))
  have hb := abs_add4_le p.vT0 (p.gST (xs t)) (p.gLT p.xl) (responseE p (V t 0))
  rw [abs_of_nonneg (hp.gST_adm.nonneg _ ht), abs_of_nonneg (responseE_nonneg p (V t 0))] at hb
  rw [abs_of_nonneg (responseI_nonneg p (V t 1))] at ha
  linarith [hMST _ ht, hME_resp (V t 0), hMI_resp (V t 1)]

/-- Variation-of-constants integral representation for any absolutely continuous solution of the
uncoupled excitatory equation `\tau_E \dot{V}_E = -(V_E - V_{E0}) + g_{sE}(x_s(t))`
(`eq:Veinfinitovariable`). -/
theorem eq_add_integral_of_deriv_excitatory {VE : ℝ → ℝ} {τE vE0 : ℝ} (hτE : 0 < τE)
    {drive : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (hVE_ac : AbsolutelyContinuousOnInterval VE 0 tf)
    (hdr_int : IntegrableOn drive (Icc 0 tf))
    (hVE_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt VE ((-(VE t - vE0) + drive t) / τE) t) :
    ∀ t ∈ Icc 0 tf,
      VE t = (VE 0 - vE0) * Real.exp (-t / τE) + vE0 +
        (1 / τE) * ∫ r in (0 : ℝ)..t, drive r * Real.exp (-(t - r) / τE) := by
  let e : ℝ → ℝ := fun s ↦ Real.exp (s / τE)
  let z : ℝ → ℝ := fun s ↦ e s * (VE s - vE0)
  let g : ℝ → ℝ := fun s ↦ e s * (drive s / τE)
  have he_cd : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_id.div_const τE)
  have hz_ac : AbsolutelyContinuousOnInterval z 0 tf :=
    he_cd.contDiffOn.absolutelyContinuousOnInterval.mul
      (hVE_ac.sub (LipschitzWith.const vE0).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 tf), HasDerivAt z (g s) s := by
    filter_upwards [hVE_deriv] with s hs
    have hd_sub : HasDerivAt (fun r ↦ VE r - vE0) ((-(VE s - vE0) + drive s) / τE) s :=
      (hs.sub (hasDerivAt_const s vE0)).congr_deriv (by simp)
    refine (((hasDerivAt_id s).div_const τE).exp.mul hd_sub).congr_deriv ?_
    simp only [g, e, id_eq]; field_simp [hτE.ne']; ring
  have hg_int : IntegrableOn g (Icc 0 tf) := by
    have he_cont : ContinuousOn e (Icc 0 tf) := he_cd.continuous.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn he_cont
    refine ((hdr_int.div_const τE).norm.mul_const (max M 0)).mono'
      (he_cont.aestronglyMeasurable measurableSet_Icc |>.mul
        (hdr_int.div_const τE).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  have hz_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htf hg_int).mp ⟨hz_ac, hz_deriv⟩
  intro t ht
  have hz0 : z 0 = VE 0 - vE0 := by simp [z, e]
  have hexp_cancel : Real.exp (-t / τE) * e t = 1 := by
    simp only [e, ← Real.exp_add]; rw [show -t / τE + t / τE = 0 by ring, Real.exp_zero]
  have hint_eq : Real.exp (-t / τE) * (∫ s in (0 : ℝ)..t, g s) =
      (1 / τE) * ∫ r in (0 : ℝ)..t, drive r * Real.exp (-(t - r) / τE) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hexp_split : Real.exp (-t / τE) * e r = Real.exp (-(t - r) / τE) := by
      simp only [e, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-t / τE) * g r
      _ = (Real.exp (-t / τE) * e r) * (drive r / τE) := by dsimp [g]; ring
      _ = Real.exp (-(t - r) / τE) * (drive r / τE) := by rw [hexp_split]
      _ = (1 / τE) * (drive r * Real.exp (-(t - r) / τE)) := by ring
  have hzt := hz_eq t ht
  rw [hz0] at hzt
  have hmul := congrArg (Real.exp (-t / τE) * ·) hzt
  rw [mul_add, hint_eq] at hmul
  have hlhs : Real.exp (-t / τE) * z t = VE t - vE0 := by
    calc Real.exp (-t / τE) * z t
      _ = (Real.exp (-t / τE) * e t) * (VE t - vE0) := by dsimp [z]; ring
      _ = VE t - vE0 := by rw [hexp_cancel, one_mul]
  linarith

/-- Explicit closed-form solution for the excitatory potential `V_E(t)` under a constant
short-fiber frequency `x_s` (`eq:Ve`, `eq:Veinfinito`). -/
theorem eq_const_excitatory_of_deriv {VE : ℝ → ℝ} {τE vE0 drive₀ : ℝ} (hτE : 0 < τE)
    {tf : ℝ} (htf : 0 ≤ tf) (hVE_ac : AbsolutelyContinuousOnInterval VE 0 tf)
    (hVE_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt VE ((-(VE t - vE0) + drive₀) / τE) t) :
    ∀ t ∈ Icc 0 tf,
      VE t = (VE 0 - (vE0 + drive₀)) * Real.exp (-t / τE) + (vE0 + drive₀) := by
  have hrep := eq_add_integral_of_deriv_excitatory hτE htf hVE_ac
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hVE_deriv
  intro t ht
  have hint_exp : (∫ r in (0 : ℝ)..t, drive₀ * Real.exp (-(t - r) / τE)) =
      drive₀ * (τE * (1 - Real.exp (-t / τE))) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    let F : ℝ → ℝ := fun r ↦ τE * Real.exp (-(t - r) / τE)
    have hF_deriv : ∀ r ∈ uIcc 0 t, HasDerivAt F (Real.exp (-(t - r) / τE)) r := fun r _ ↦ by
      have hlin : HasDerivAt (fun s ↦ -(t - s) / τE) (1 / τE) r := by
        simpa only [id_eq, Pi.sub_apply, Pi.neg_apply, zero_sub, neg_neg] using
          ((hasDerivAt_const r t).sub (hasDerivAt_id r)).neg.div_const τE
      refine (hlin.exp.const_mul τE).congr_deriv ?_
      field_simp [hτE.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const
        τE)).intervalIntegrable 0 t)]
    simp only [F, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
    ring
  rw [hrep t ht, hint_exp]
  have hcancel : (1 / τE) * (drive₀ * (τE * (1 - Real.exp (-t / τE)))) =
      drive₀ * (1 - Real.exp (-t / τE)) := by field_simp [hτE.ne']
  rw [hcancel]; ring

/-- **Asymptotic convergence of `V_E(t)` for time-dependent frequencies**
(`eq:Veinfinitovariable`, Remark on lines 693–725): if `x_s(t) ≥ 0` and `x_s(t) → x_s` as
`t → ∞`, then any global solution `V_E` of `\tau_E \dot{V}_E = -(V_E - V_{E0}) + g_{sE}(x_s(t))`
converges to `V_E(∞) = V_{E0} + g_{sE}(x_s)` as `t → ∞`. -/
theorem tendsto_excitatory_of_tendsto_control (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {VE xs : ℝ → ℝ} {xs_lim : ℝ}
    (hxs_nn : ∀ t ≥ 0, 0 ≤ xs t) (hxs_lim : Tendsto xs atTop (𝓝 xs_lim))
    (hVE_ac : ∀ tf ≥ 0, AbsolutelyContinuousOnInterval VE 0 tf)
    (hxs_int : ∀ tf ≥ 0, IntegrableOn (fun t ↦ p.gSE (xs t)) (Icc 0 tf))
    (hVE_deriv : ∀ tf ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt VE ((-(VE t - p.vE0) + p.gSE (xs t)) / p.tauE) t) :
    Tendsto VE atTop (𝓝 (p.vE0 + p.gSE xs_lim)) := by
  have hxs_lim_nn : 0 ≤ xs_lim := ge_of_tendsto hxs_lim (eventually_atTop.mpr ⟨0, hxs_nn⟩)
  have hg_tend : Tendsto (fun t ↦ p.gSE (xs t)) atTop (𝓝 (p.gSE xs_lim)) :=
    (hp.gSE_adm.contDiffOn.continuousOn.continuousWithinAt hxs_lim_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xs hxs_lim
        (eventually_atTop.mpr ⟨0, hxs_nn⟩))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 4) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have hT_bound : ∀ r ≥ T, |p.gSE (xs r) - p.gSE xs_lim| ≤ ε / 4 := fun r hr ↦
    (Real.dist_eq _ _ ▸ (hT₀ r ((le_max_left T₀ 0).trans hr)).le)
  let M_head : ℝ := |VE 0 - p.vE0| +
    (Real.exp (T / p.tauE) / p.tauE) * (∫ r in (0 : ℝ)..T, |p.gSE (xs r) - p.gSE xs_lim|) +
    |p.gSE xs_lim|
  have hM_head_nn : 0 ≤ M_head := by
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..T, |p.gSE (xs r) - p.gSE xs_lim| :=
      intervalIntegral.integral_nonneg hT_nn fun _ _ ↦ abs_nonneg _
    have hdiv_nn : 0 ≤ (Real.exp (T / p.tauE) / p.tauE) *
        ∫ r in (0 : ℝ)..T, |p.gSE (xs r) - p.gSE xs_lim| :=
      mul_nonneg (div_nonneg (Real.exp_pos _).le hp.tauE_pos.le) hint_nn
    dsimp only [M_head]
    positivity
  have hexp_tend : Tendsto (fun t ↦ M_head * Real.exp (-t / p.tauE)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t ↦ -t / p.tauE) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const hp.tauE_pos
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_tend (ε / 4) (by positivity)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have ht0 : 0 ≤ t := hT_nn.trans htT
  have hrep := eq_add_integral_of_deriv_excitatory hp.tauE_pos ht0 (hVE_ac t ht0) (hxs_int t ht0)
    (hVE_deriv t ht0) t (right_mem_Icc.mpr ht0)
  have hint_g_it : IntervalIntegrable (fun r ↦ p.gSE (xs r) * Real.exp (-(t - r) / p.tauE))
      volume 0 t := by
    have hcont : ContinuousOn (fun r ↦ Real.exp (-(t - r) / p.tauE)) (Icc 0 t) :=
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const
        p.tauE)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr ?_
    refine ((hxs_int t ht0).norm.mul_const (max M 0)).mono'
      ((hxs_int t ht0).aestronglyMeasurable.mul
        (hcont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _)
  have hint_c_it : IntervalIntegrable (fun r ↦ p.gSE xs_lim * Real.exp (-(t - r) / p.tauE))
      volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).neg.div_const p.tauE))).intervalIntegrable 0 t
  have hint_c_val : (1 / p.tauE) * ∫ r in (0 : ℝ)..t, p.gSE xs_lim * Real.exp (-(t - r) / p.tauE) =
      p.gSE xs_lim * (1 - Real.exp (-t / p.tauE)) := by
    rw [intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun r ↦ p.tauE * Real.exp (-(t - r) / p.tauE)
    have hF_deriv : ∀ r ∈ uIcc 0 t, HasDerivAt F (Real.exp (-(t - r) / p.tauE)) r := fun r _ ↦ by
      have hlin : HasDerivAt (fun s ↦ -(t - s) / p.tauE) (1 / p.tauE) r :=
        (((hasDerivAt_const r t).sub (hasDerivAt_id r)).neg.div_const p.tauE).congr_deriv
          (by ring)
      refine (hlin.exp.const_mul p.tauE).congr_deriv ?_
      field_simp [hp.tauE_pos.ne']
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const
        p.tauE)).intervalIntegrable 0 t)
    simp only [F, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero] at hi
    rw [hi]; field_simp [hp.tauE_pos.ne']
  have hdiff_eq : VE t - (p.vE0 + p.gSE xs_lim) =
      (VE 0 - p.vE0 - p.gSE xs_lim) * Real.exp (-t / p.tauE) +
        (1 / p.tauE) * ∫ r in (0 : ℝ)..t,
          (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE) := by
    have hsub : (∫ r in (0 : ℝ)..t, (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)) =
        (∫ r in (0 : ℝ)..t, p.gSE (xs r) * Real.exp (-(t - r) / p.tauE)) -
        (∫ r in (0 : ℝ)..t, p.gSE xs_lim * Real.exp (-(t - r) / p.tauE)) := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub hint_g_it hint_c_it
    rw [hrep, hsub, mul_sub, hint_c_val]; ring
  have hint_diff_it : IntervalIntegrable
      (fun r ↦ (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)) volume 0 t := by
    simpa only [sub_mul] using hint_g_it.sub hint_c_it
  have hT_mem : T ∈ uIcc 0 t := uIcc_of_le ht0 ▸ ⟨hT_nn, htT⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_diff_it.mono_set (uIcc_subset_uIcc left_mem_uIcc hT_mem))
    (hint_diff_it.mono_set (uIcc_subset_uIcc hT_mem right_mem_uIcc))
  have hhead_int : |∫ r in (0 : ℝ)..T,
      (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| ≤
      Real.exp (T / p.tauE) * Real.exp (-t / p.tauE) *
        ∫ r in (0 : ℝ)..T, |p.gSE (xs r) - p.gSE xs_lim| := by
    have h_it1 : IntervalIntegrable
        (fun r ↦ |(p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)|) volume 0 T :=
      (hint_diff_it.mono_set (uIcc_subset_uIcc left_mem_uIcc hT_mem)).abs
    have h_it2 : IntervalIntegrable
        (fun r ↦ (Real.exp (T / p.tauE) * Real.exp (-t / p.tauE)) *
          |p.gSE (xs r) - p.gSE xs_lim|) volume 0 T :=
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hT_nn).mpr
        ((hxs_int T hT_nn).sub (integrableOn_const (hs := measure_Icc_lt_top.ne)))).abs).const_mul _
    have hmono := intervalIntegral.integral_mono_ae_restrict hT_nn h_it1 h_it2
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun r hr ↦ ?_))
    · rw [intervalIntegral.integral_const_mul] at hmono
      exact (intervalIntegral.abs_integral_le_integral_abs hT_nn).trans hmono
    · dsimp only
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(t - r) / p.tauE) ≤
          Real.exp (T / p.tauE) * Real.exp (-t / p.tauE) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          rw [show T / p.tauE + -t / p.tauE = -(t - T) / p.tauE by ring]
          exact div_le_div_of_nonneg_right (by linarith [hr.2]) hp.tauE_pos.le)
      rw [mul_comm (Real.exp (T / p.tauE) * Real.exp (-t / p.tauE))]
      exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
  have htail_exp_it : IntervalIntegrable (fun r ↦ (ε / 4) * Real.exp (-(t - r) / p.tauE))
      volume T t :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).neg.div_const p.tauE))).intervalIntegrable T t
  have htail_int : |∫ r in T..t,
      (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| ≤
      (ε / 4) * p.tauE * (1 - Real.exp (-(t - T) / p.tauE)) := by
    have h_it1 : IntervalIntegrable
        (fun r ↦ |(p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)|) volume T t :=
      (hint_diff_it.mono_set (uIcc_subset_uIcc hT_mem right_mem_uIcc)).abs
    have hmono := intervalIntegral.integral_mono_ae_restrict htT h_it1 htail_exp_it
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun r hr ↦ ?_))
    · rw [intervalIntegral.integral_const_mul] at hmono
      let F : ℝ → ℝ := fun r ↦ p.tauE * Real.exp (-(t - r) / p.tauE)
      have hF_deriv : ∀ r ∈ uIcc T t, HasDerivAt F (Real.exp (-(t - r) / p.tauE)) r := fun r _ ↦ by
        have hlin : HasDerivAt (fun s ↦ -(t - s) / p.tauE) (1 / p.tauE) r :=
          (((hasDerivAt_const r t).sub (hasDerivAt_id r)).neg.div_const p.tauE).congr_deriv
            (by ring)
        refine (hlin.exp.const_mul p.tauE).congr_deriv ?_
        field_simp [hp.tauE_pos.ne']
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const
          p.tauE)).intervalIntegrable T t)
      simp only [F, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one] at hi
      rw [hi] at hmono
      exact (intervalIntegral.abs_integral_le_integral_abs htT).trans
        (hmono.trans_eq (by ring))
    · dsimp only
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hT_bound r hr.1) (Real.exp_pos _).le
  have htail_scaled : (1 / p.tauE) * |∫ r in T..t,
      (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| ≤ ε / 4 := by
    have h1 := mul_le_mul_of_nonneg_left htail_int (div_nonneg zero_le_one hp.tauE_pos.le)
    have h2 : (1 / p.tauE) * ((ε / 4) * p.tauE * (1 - Real.exp (-(t - T) / p.tauE))) ≤ ε / 4 := by
      rw [show (1 / p.tauE) * ((ε / 4) * p.tauE * (1 - Real.exp (-(t - T) / p.tauE))) =
        (ε / 4) * (1 - Real.exp (-(t - T) / p.tauE)) by field_simp [hp.tauE_pos.ne']]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [Real.exp_pos (-(t - T) / p.tauE)])
    exact h1.trans h2
  have hM_bound : M_head * Real.exp (-t / p.tauE) < ε / 4 := by
    have h := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_head_nn (Real.exp_pos _).le)] at h
    exact h
  rw [Real.dist_eq, hdiff_eq, ← hsplit]
  have htri1 := abs_add_le ((VE 0 - p.vE0 - p.gSE xs_lim) * Real.exp (-t / p.tauE))
    ((1 / p.tauE) * ((∫ r in (0 : ℝ)..T,
      (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)) +
      (∫ r in T..t, (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE))))
  rw [abs_mul, abs_of_pos (Real.exp_pos (-t / p.tauE))] at htri1
  have htri2 := abs_add_le
    (∫ r in (0 : ℝ)..T, (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE))
    (∫ r in T..t, (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE))
  have hterm2 : |(1 / p.tauE) * ((∫ r in (0 : ℝ)..T,
      (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)) +
      (∫ r in T..t, (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)))| ≤
      (1 / p.tauE) * |∫ r in (0 : ℝ)..T,
        (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| +
      (1 / p.tauE) * |∫ r in T..t,
        (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| := by
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one hp.tauE_pos)]
    linarith [mul_le_mul_of_nonneg_left htri2 (div_nonneg zero_le_one hp.tauE_pos.le)]
  have hve0_tri : |VE 0 - p.vE0 - p.gSE xs_lim| ≤ |VE 0 - p.vE0| + |p.gSE xs_lim| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (VE 0 - p.vE0) (-p.gSE xs_lim)
  have hhead_scaled : (1 / p.tauE) * |∫ r in (0 : ℝ)..T,
      (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| ≤
      ((Real.exp (T / p.tauE) / p.tauE) * ∫ r in (0 : ℝ)..T, |p.gSE (xs r) - p.gSE xs_lim|) *
        Real.exp (-t / p.tauE) := by
    refine (mul_le_mul_of_nonneg_left hhead_int (div_nonneg zero_le_one hp.tauE_pos.le)).trans_eq ?_
    ring
  have hcomb : |VE 0 - p.vE0 - p.gSE xs_lim| * Real.exp (-t / p.tauE) +
      (1 / p.tauE) * |∫ r in (0 : ℝ)..T,
        (p.gSE (xs r) - p.gSE xs_lim) * Real.exp (-(t - r) / p.tauE)| ≤
      M_head * Real.exp (-t / p.tauE) := by
    have h1 := mul_le_mul_of_nonneg_right hve0_tri (Real.exp_pos (-t / p.tauE)).le
    have h2 : (|VE 0 - p.vE0| + |p.gSE xs_lim|) * Real.exp (-t / p.tauE) +
        ((Real.exp (T / p.tauE) / p.tauE) * ∫ r in (0 : ℝ)..T, |p.gSE (xs r) - p.gSE xs_lim|) *
          Real.exp (-t / p.tauE) = M_head * Real.exp (-t / p.tauE) := by
      dsimp only [M_head]
      rw [add_right_comm (|VE 0 - p.vE0|)]
      simp only [add_mul]
    linarith
  linarith

end WellPosedness

end Papers.arxiv_2501_14821
