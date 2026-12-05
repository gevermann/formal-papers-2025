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

public import Papers.arxiv_2501_14821.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Four-Potential Wind-Up Model and BCS Concrete Witness

This module formalizes Remark `obser:cuatropotenciales` (`eq:system4`–`eq:ecuacionVt4`) and
Remark `Rm:Special case` of Gregorio Díaz and Jesús Ildefonso Díaz, *"A bang-bang optimal control
for a nonlinear system modeling the Gate Control Theory of Pain"* (`arXiv:2501.14821`), in Lean
under standard Lean axioms.

## Main declarations

* `WindUpGateSystem`, `IsAdmissibleWindUpSystem`, `windUpField`, `windUpLipschitzConst`,
  `lipschitzWith_windUpField`, `isCaratheodoryLipschitzOn_windUpField`, `windUpTrajectory`,
  `existsUnique_windUpTrajectory`: four-potential NMDA wind-up extension on
  `EuclideanSpace ℝ (Fin 4)`.
* `bcsTanhSystem`, `bcsTanhSystemOfRatio`, `bcsTanhWindUpSystem`: concrete intended-domain
  instantiations with rectified linear firing rates `L_k * max (x - V_{uk}) 0` (including the
  BCS slope `-K / V_{k0}` for `V_{k0} < 0 < K`), hyperbolic-tangent synaptic gains
  `c_{jk} * tanh x`, and identity control responses, together with full admissibility, Lipschitz,
  and global trajectory proofs for both the three-potential and four-potential systems.

## Source correspondence

* Remark `obser:cuatropotenciales` (`eq:system4`–`eq:ecuacionVt4`):
  `WindUpGateSystem`, `IsAdmissibleWindUpSystem`, `windUpField`, `windUpLipschitzConst`,
  `lipschitzWith_windUpField`, `isCaratheodoryLipschitzOn_windUpField`, `windUpTrajectory`,
  `existsUnique_windUpTrajectory`, `bcsTanhWindUpSystem`,
  `isAdmissibleWindUpSystem_bcsTanhWindUpSystem`, `existsUnique_windUpTrajectory_bcsTanh_benchmark`.
* Remark `Rm:Special case` (`obser:ejemplo`):
  `bcsTanhSystem`, `bcsTanhSystemOfRatio`, `isAdmissibleFiringRate_linearRect`,
  `isAdmissibleSynapticGain_mul_tanh`, `isAdmissibleControlResponse_id`,
  `isAdmissibleGateSystem_bcsTanhSystem`, `lipschitzWith_responseE_bcsTanhSystem`,
  `lipschitzWith_responseI_bcsTanhSystem`, `lipschitzWith_responseT_bcsTanhSystem`,
  `existsUnique_gateTrajectory_bcsTanh_benchmark`.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` regarding explicit `LipschitzWith` hypotheses on the five
wind-up nonlinearities matching `eq:ecuacionVt4` (normalizing `eq:system4` subscript typos
`g_{mT}`/`g_{lT}`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Four-potential wind-up system (Remark obser:cuatropotenciales, eq:system4) -/

section WindUpSystem

/-- Parameter and response-function bundle for the four-potential Gate Control Theory system
incorporating the NMDA mid-brain wind-up potential `V_m` (`eq:system4`). -/
@[ext]
structure WindUpGateSystem where
  /-- Excitatory SG cell membrane time constant `\tau_E > 0`. -/
  tauE : ℝ
  /-- Mid-brain wind-up potential membrane time constant `\tau_m > 0`. -/
  tauM : ℝ
  /-- Inhibitory SG cell membrane time constant `\tau_I > 0`. -/
  tauI : ℝ
  /-- T-cell membrane time constant `\tau_T > 0`. -/
  tauT : ℝ
  /-- Firing threshold potential `V_{uE}` of the excitatory SG cell. -/
  vuE : ℝ
  /-- Firing threshold potential `V_{um}` of the mid-brain population. -/
  vuM : ℝ
  /-- Firing threshold potential `V_{uI}` of the inhibitory SG cell. -/
  vuI : ℝ
  /-- Firing threshold potential `V_{uT}` of the T-cell. -/
  vuT : ℝ
  /-- Resting potential `V_{E0}` of the excitatory SG cell. -/
  vE0 : ℝ
  /-- Resting potential `V_{m0}` of the mid-brain population. -/
  vM0 : ℝ
  /-- Resting potential `V_{I0}` of the inhibitory SG cell. -/
  vI0 : ℝ
  /-- Resting potential `V_{T0}` of the T-cell. -/
  vT0 : ℝ
  /-- Constant large-fiber firing frequency `x_l \ge 0`. -/
  xl : ℝ
  /-- Firing-rate response `f_E` of the excitatory SG cell. -/
  fE : ℝ → ℝ
  /-- Firing-rate response `f_m` of the mid-brain population. -/
  fM : ℝ → ℝ
  /-- Firing-rate response `f_I` of the inhibitory SG cell. -/
  fI : ℝ → ℝ
  /-- Firing-rate response `f_T` of the T-cell. -/
  fT : ℝ → ℝ
  /-- Synaptic gain `g_{sE}` from small fibers to the excitatory SG cell. -/
  gSE : ℝ → ℝ
  /-- Synaptic gain `g_{Tm}` from the T-cell to the mid-brain population. -/
  gTm : ℝ → ℝ
  /-- Synaptic gain `g_{lI}` from large fibers to the inhibitory SG cell. -/
  gLI : ℝ → ℝ
  /-- Synaptic gain `g_{mI}` from the mid-brain population to the inhibitory SG cell. -/
  gMI : ℝ → ℝ
  /-- Synaptic gain `g_{sT}` from small fibers to the T-cell. -/
  gST : ℝ → ℝ
  /-- Synaptic gain `g_{lT}` from large fibers to the T-cell. -/
  gLT : ℝ → ℝ
  /-- Synaptic gain `g_{ET}` from the excitatory SG cell to the T-cell. -/
  gET : ℝ → ℝ
  /-- Synaptic gain `g_{IT}` from the inhibitory SG cell to the T-cell. -/
  gIT : ℝ → ℝ
  /-- Synaptic gain `g_{mT}` from the mid-brain population to the T-cell. -/
  gMT : ℝ → ℝ

/-- Structural admissibility predicate for a four-potential wind-up system `WindUpGateSystem`. -/
class IsAdmissibleWindUpSystem (p : WindUpGateSystem) : Prop where
  /-- Positivity of `\tau_E`. -/
  tauE_pos : 0 < p.tauE
  /-- Positivity of `\tau_m`. -/
  tauM_pos : 0 < p.tauM
  /-- Positivity of `\tau_I`. -/
  tauI_pos : 0 < p.tauI
  /-- Positivity of `\tau_T`. -/
  tauT_pos : 0 < p.tauT
  /-- Nonnegativity of `x_l`. -/
  xl_nonneg : 0 ≤ p.xl
  /-- Admissibility of `f_E`. -/
  fE_adm : IsAdmissibleFiringRate p.fE p.vuE
  /-- Admissibility of `f_m`. -/
  fM_adm : IsAdmissibleFiringRate p.fM p.vuM
  /-- Admissibility of `f_I`. -/
  fI_adm : IsAdmissibleFiringRate p.fI p.vuI
  /-- Admissibility of `f_T`. -/
  fT_adm : IsAdmissibleFiringRate p.fT p.vuT
  /-- Admissibility of `g_{sE}`. -/
  gSE_adm : IsAdmissibleSynapticGain p.gSE
  /-- Admissibility of `g_{Tm}`. -/
  gTm_adm : IsAdmissibleSynapticGain p.gTm
  /-- Admissibility of `g_{lI}`. -/
  gLI_adm : IsAdmissibleSynapticGain p.gLI
  /-- Admissibility of `g_{mI}`. -/
  gMI_adm : IsAdmissibleSynapticGain p.gMI
  /-- Admissibility of `g_{sT}`. -/
  gST_adm : IsAdmissibleSynapticGain p.gST
  /-- Admissibility of `g_{lT}`. -/
  gLT_adm : IsAdmissibleSynapticGain p.gLT
  /-- Admissibility of `g_{ET}`. -/
  gET_adm : IsAdmissibleSynapticGain p.gET
  /-- Admissibility of `g_{IT}`. -/
  gIT_adm : IsAdmissibleSynapticGain p.gIT
  /-- Admissibility of `g_{mT}`. -/
  gMT_adm : IsAdmissibleSynapticGain p.gMT

attribute [scoped instance] IsAdmissibleWindUpSystem.fE_adm IsAdmissibleWindUpSystem.fM_adm
  IsAdmissibleWindUpSystem.fI_adm IsAdmissibleWindUpSystem.fT_adm
  IsAdmissibleWindUpSystem.gSE_adm IsAdmissibleWindUpSystem.gTm_adm
  IsAdmissibleWindUpSystem.gLI_adm IsAdmissibleWindUpSystem.gMI_adm
  IsAdmissibleWindUpSystem.gST_adm IsAdmissibleWindUpSystem.gLT_adm
  IsAdmissibleWindUpSystem.gET_adm IsAdmissibleWindUpSystem.gIT_adm
  IsAdmissibleWindUpSystem.gMT_adm

/-- Four-potential wind-up vector field (`eq:system4`, `eq:ecuacionVt4`) on
`EuclideanSpace ℝ (Fin 4)`, where `v 0 = V_E`, `v 1 = V_m`, `v 2 = V_I`, and `v 3 = V_T`. -/
@[expose] noncomputable def windUpField (p : WindUpGateSystem) (xs : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![ (-(v 0 - p.vE0) + p.gSE xs) / p.tauE,
       (-(v 1 - p.vM0) + p.gTm (p.fT (v 3))) / p.tauM,
       (-(v 2 - p.vI0) + p.gLI p.xl + p.gMI (p.fM (v 1))) / p.tauI,
       (-(v 3 - p.vT0) + p.gST xs + p.gLT p.xl + p.gET (p.fE (v 0)) -
          p.gIT (p.fI (v 2)) - p.gMT (p.fM (v 1))) / p.tauT ]

/-- Definitional unfolding of `windUpField`. -/
theorem windUpField_def (p : WindUpGateSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    windUpField p xs v = WithLp.toLp 2
      ![ (-(v 0 - p.vE0) + p.gSE xs) / p.tauE,
         (-(v 1 - p.vM0) + p.gTm (p.fT (v 3))) / p.tauM,
         (-(v 2 - p.vI0) + p.gLI p.xl + p.gMI (p.fM (v 1))) / p.tauI,
         (-(v 3 - p.vT0) + p.gST xs + p.gLT p.xl + p.gET (p.fE (v 0)) -
            p.gIT (p.fI (v 2)) - p.gMT (p.fM (v 1))) / p.tauT ] := rfl

/-- Evaluation formula for `windUpField` on explicit four-tuples. -/
@[simp, grind =]
theorem windUpField_apply (p : WindUpGateSystem) (xs vE vM vI vT : ℝ) :
    windUpField p xs (WithLp.toLp 2 ![vE, vM, vI, vT]) = WithLp.toLp 2
      ![ (-(vE - p.vE0) + p.gSE xs) / p.tauE,
         (-(vM - p.vM0) + p.gTm (p.fT vT)) / p.tauM,
         (-(vI - p.vI0) + p.gLI p.xl + p.gMI (p.fM vM)) / p.tauI,
         (-(vT - p.vT0) + p.gST xs + p.gLT p.xl + p.gET (p.fE vE) -
            p.gIT (p.fI vI) - p.gMT (p.fM vM)) / p.tauT ] := rfl

/-- Coordinate 0 (`V_E`) of `windUpField p xs v`. -/
@[simp]
theorem windUpField_zero (p : WindUpGateSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    windUpField p xs v 0 = (-(v 0 - p.vE0) + p.gSE xs) / p.tauE := rfl

/-- Coordinate 1 (`V_m`) of `windUpField p xs v`. -/
@[simp]
theorem windUpField_one (p : WindUpGateSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    windUpField p xs v 1 = (-(v 1 - p.vM0) + p.gTm (p.fT (v 3))) / p.tauM := rfl

/-- Coordinate 2 (`V_I`) of `windUpField p xs v`. -/
@[simp]
theorem windUpField_two (p : WindUpGateSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    windUpField p xs v 2 = (-(v 2 - p.vI0) + p.gLI p.xl + p.gMI (p.fM (v 1))) / p.tauI := rfl

/-- Coordinate 3 (`V_T`) of `windUpField p xs v`. -/
@[simp]
theorem windUpField_three (p : WindUpGateSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    windUpField p xs v 3 = (-(v 3 - p.vT0) + p.gST xs + p.gLT p.xl +
      p.gET (p.fE (v 0)) - p.gIT (p.fI (v 2)) - p.gMT (p.fM (v 1))) / p.tauT := rfl

/-- Global state-variable Lipschitz constant for `windUpField p xs`. -/
@[expose] noncomputable def windUpLipschitzConst (p : WindUpGateSystem)
    (KTm KMI KET KIT KMT : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (1 / p.tauE + (1 + (KTm : ℝ)) / p.tauM + (1 + (KMI : ℝ)) / p.tauI +
    (1 + (KET : ℝ) + (KIT : ℝ) + (KMT : ℝ)) / p.tauT)

private lemma abs_coord_sub_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |u i - v i| ≤ ‖u - v‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i

private lemma lip_coord_sub_le {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |f (u i) - f (v i)| ≤ (K : ℝ) * ‖u - v‖ := by
  simpa only [Real.dist_eq] using
    (hf.dist_le_mul (u i) (v i)).trans
      (mul_le_mul_of_nonneg_left (abs_coord_sub_le u v i) (NNReal.coe_nonneg K))

private lemma abs_div_le_div {a τ C : ℝ} (hτ : 0 < τ) (h : |a| ≤ C) : |a / τ| ≤ C / τ := by
  rw [abs_div, abs_of_pos hτ]; exact div_le_div_of_nonneg_right h hτ.le

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add3_le a b c]

private lemma euclideanSpace_four_norm_le_sum_abs (w : EuclideanSpace ℝ (Fin 4)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| + |w 3| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2| + |w 3|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, ← sq_abs (w 0), ← sq_abs (w 1),
      ← sq_abs (w 2), ← sq_abs (w 3)]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2), abs_nonneg (w 3)]
  exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq

/-- Global Lipschitz continuity of `windUpField p xs` in the state vector `v`. -/
theorem lipschitzWith_windUpField (p : WindUpGateSystem) [hp : IsAdmissibleWindUpSystem p]
    {KTm KMI KET KIT KMT : ℝ≥0} (hTm : LipschitzWith KTm (fun vT ↦ p.gTm (p.fT vT)))
    (hMI : LipschitzWith KMI (fun vM ↦ p.gMI (p.fM vM)))
    (hET : LipschitzWith KET (fun vE ↦ p.gET (p.fE vE)))
    (hIT : LipschitzWith KIT (fun vI ↦ p.gIT (p.fI vI)))
    (hMT : LipschitzWith KMT (fun vM ↦ p.gMT (p.fM vM))) (xs : ℝ) :
    LipschitzWith (windUpLipschitzConst p KTm KMI KET KIT KMT) (windUpField p xs) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  have hE0 := div_nonneg zero_le_one hp.tauE_pos.le
  have hM0 := div_nonneg (add_nonneg zero_le_one (NNReal.coe_nonneg KTm)) hp.tauM_pos.le
  have hI0 := div_nonneg (add_nonneg zero_le_one (NNReal.coe_nonneg KMI)) hp.tauI_pos.le
  have hT0 := div_nonneg (add_nonneg (add_nonneg (add_nonneg zero_le_one
    (NNReal.coe_nonneg KET)) (NNReal.coe_nonneg KIT)) (NNReal.coe_nonneg KMT)) hp.tauT_pos.le
  rw [dist_eq_norm, dist_eq_norm, windUpLipschitzConst, Real.coe_toNNReal _ (by linarith)]
  set w := windUpField p xs u - windUpField p xs v
  have hw0 : |w 0| ≤ (1 / p.tauE) * ‖u - v‖ := by
    rw [show w 0 = -(u 0 - v 0) / p.tauE by simp only [w, PiLp.sub_apply, windUpField_zero]; ring,
      one_div_mul_eq_div]
    exact abs_div_le_div hp.tauE_pos (by rw [abs_neg]; exact abs_coord_sub_le u v 0)
  have hw1 : |w 1| ≤ ((1 + (KTm : ℝ)) / p.tauM) * ‖u - v‖ := by
    rw [show w 1 = (-(u 1 - v 1) + (p.gTm (p.fT (u 3)) - p.gTm (p.fT (v 3)))) / p.tauM by
      simp only [w, PiLp.sub_apply, windUpField_one]; ring, div_mul_eq_mul_div]
    refine abs_div_le_div hp.tauM_pos ((abs_add_le _ _).trans ?_)
    rw [abs_neg]; linarith [abs_coord_sub_le u v 1, lip_coord_sub_le hTm u v 3]
  have hw2 : |w 2| ≤ ((1 + (KMI : ℝ)) / p.tauI) * ‖u - v‖ := by
    rw [show w 2 = (-(u 2 - v 2) + (p.gMI (p.fM (u 1)) - p.gMI (p.fM (v 1)))) / p.tauI by
      simp only [w, PiLp.sub_apply, windUpField_two]; ring, div_mul_eq_mul_div]
    refine abs_div_le_div hp.tauI_pos ((abs_add_le _ _).trans ?_)
    rw [abs_neg]; linarith [abs_coord_sub_le u v 2, lip_coord_sub_le hMI u v 1]
  have hw3 : |w 3| ≤ ((1 + (KET : ℝ) + (KIT : ℝ) + (KMT : ℝ)) / p.tauT) * ‖u - v‖ := by
    rw [show w 3 = (-(u 3 - v 3) + (p.gET (p.fE (u 0)) - p.gET (p.fE (v 0))) -
      (p.gIT (p.fI (u 2)) - p.gIT (p.fI (v 2))) -
      (p.gMT (p.fM (u 1)) - p.gMT (p.fM (v 1)))) / p.tauT by
      simp only [w, PiLp.sub_apply, windUpField_three]; ring, div_mul_eq_mul_div]
    have ha := abs_sub (-(u 3 - v 3) + (p.gET (p.fE (u 0)) - p.gET (p.fE (v 0))) -
      (p.gIT (p.fI (u 2)) - p.gIT (p.fI (v 2)))) (p.gMT (p.fM (u 1)) - p.gMT (p.fM (v 1)))
    have hb := abs_sub (-(u 3 - v 3) + (p.gET (p.fE (u 0)) - p.gET (p.fE (v 0))))
      (p.gIT (p.fI (u 2)) - p.gIT (p.fI (v 2)))
    have hc := abs_add_le (-(u 3 - v 3)) (p.gET (p.fE (u 0)) - p.gET (p.fE (v 0)))
    rw [abs_neg] at hc
    exact abs_div_le_div hp.tauT_pos (by
      linarith [abs_coord_sub_le u v 3, lip_coord_sub_le hET u v 0,
        lip_coord_sub_le hIT u v 2, lip_coord_sub_le hMT u v 1])
  calc ‖w‖ ≤ |w 0| + |w 1| + |w 2| + |w 3| := euclideanSpace_four_norm_le_sum_abs w
    _ ≤ (1 / p.tauE + (1 + (KTm : ℝ)) / p.tauM + (1 + (KMI : ℝ)) / p.tauI +
          (1 + (KET : ℝ) + (KIT : ℝ) + (KMT : ℝ)) / p.tauT) * ‖u - v‖ := by linarith

private lemma continuous_toLp_four :
    Continuous (fun z : ℝ × ℝ × ℝ × ℝ ↦ (WithLp.toLp 2 ![z.1, z.2.1, z.2.2.1, z.2.2.2] :
      EuclideanSpace ℝ (Fin 4))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

private lemma aestronglyMeasurable_windUpField (p : WindUpGateSystem)
    [hp : IsAdmissibleWindUpSystem p] {tf : ℝ} (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t)
    (v : EuclideanSpace ℝ (Fin 4)) :
    AEStronglyMeasurable (fun t ↦ windUpField p (xs t) v) (volume.restrict (Icc 0 tf)) := by
  have hgSE_cont : Continuous (fun x ↦ p.gSE (max x 0)) :=
    hp.gSE_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  have hgST_cont : Continuous (fun x ↦ p.gST (max x 0)) :=
    hp.gST_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
  let Φ : ℝ → EuclideanSpace ℝ (Fin 4) := fun x ↦ WithLp.toLp 2
    ![ (-(v 0 - p.vE0) + p.gSE (max x 0)) / p.tauE, (-(v 1 - p.vM0) + p.gTm (p.fT (v 3))) / p.tauM,
       (-(v 2 - p.vI0) + p.gLI p.xl + p.gMI (p.fM (v 1))) / p.tauI,
       (-(v 3 - p.vT0) + p.gST (max x 0) + p.gLT p.xl + p.gET (p.fE (v 0)) -
          p.gIT (p.fI (v 2)) - p.gMT (p.fM (v 1))) / p.tauT ]
  have hΦ_cont : Continuous Φ := by
    refine continuous_toLp_four.comp
      (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))) <;> fun_prop
  refine (hΦ_cont.comp_aestronglyMeasurable hxs_m).congr ?_
  filter_upwards [hxs_nn] with t ht
  simp only [Φ, max_eq_left ht, windUpField_def]

/-- Carathéodory-Lipschitz regularity of the four-potential wind-up vector field (`eq:system4`) on
`[0, t_f]`. -/
theorem isCaratheodoryLipschitzOn_windUpField (p : WindUpGateSystem)
    [hp : IsAdmissibleWindUpSystem p] {KTm KMI KET KIT KMT : ℝ≥0}
    (hTm : LipschitzWith KTm (fun vT ↦ p.gTm (p.fT vT)))
    (hMI : LipschitzWith KMI (fun vM ↦ p.gMI (p.fM vM)))
    (hET : LipschitzWith KET (fun vE ↦ p.gET (p.fE vE)))
    (hIT : LipschitzWith KIT (fun vI ↦ p.gIT (p.fI vI)))
    (hMT : LipschitzWith KMT (fun vM ↦ p.gMT (p.fM vM))) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) :
    ODE.IsCaratheodoryLipschitzOn (fun t v ↦ windUpField p (xs t) v) 0 tf
      (fun _ ↦ (windUpLipschitzConst p KTm KMI KET KIT KMT : ℝ)) := by
  refine ⟨htf, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _,
    fun v ↦ aestronglyMeasurable_windUpField p xs hxs_m hxs_nn v, ?_,
    Eventually.of_forall fun t u v ↦ ?_⟩
  · obtain ⟨MSE, _, hMSE⟩ := hp.gSE_adm.exists_nonneg_bound
    obtain ⟨MST, _, hMST⟩ := hp.gST_adm.exists_nonneg_bound
    let C₀ : ℝ := (|p.vE0| + MSE) / p.tauE + (|p.vM0| + |p.gTm (p.fT 0)|) / p.tauM +
      (|p.vI0| + |p.gLI p.xl| + |p.gMI (p.fM 0)|) / p.tauI +
      (|p.vT0| + MST + |p.gLT p.xl| + |p.gET (p.fE 0)| + |p.gIT (p.fI 0)| +
        |p.gMT (p.fM 0)|) / p.tauT
    refine (integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_windUpField p xs hxs_m hxs_nn 0) ?_
    filter_upwards [hxs_nn] with t ht
    have h0 : |windUpField p (xs t) 0 0| ≤ (|p.vE0| + MSE) / p.tauE := by
      simp only [windUpField_zero, PiLp.zero_apply, zero_sub, neg_neg]
      have ha := abs_add_le p.vE0 (p.gSE (xs t))
      rw [abs_of_nonneg (hp.gSE_adm.nonneg _ ht)] at ha
      exact abs_div_le_div hp.tauE_pos (by linarith [hMSE _ ht])
    have h1 : |windUpField p (xs t) 0 1| ≤ (|p.vM0| + |p.gTm (p.fT 0)|) / p.tauM := by
      simp only [windUpField_one, PiLp.zero_apply, zero_sub, neg_neg]
      exact abs_div_le_div hp.tauM_pos (abs_add_le _ _)
    have h2 : |windUpField p (xs t) 0 2| ≤
        (|p.vI0| + |p.gLI p.xl| + |p.gMI (p.fM 0)|) / p.tauI := by
      simp only [windUpField_two, PiLp.zero_apply, zero_sub, neg_neg]
      exact abs_div_le_div hp.tauI_pos (abs_add3_le _ _ _)
    have h3 : |windUpField p (xs t) 0 3| ≤ (|p.vT0| + MST + |p.gLT p.xl| +
        |p.gET (p.fE 0)| + |p.gIT (p.fI 0)| + |p.gMT (p.fM 0)|) / p.tauT := by
      simp only [windUpField_three, PiLp.zero_apply, zero_sub, neg_neg]
      have ha := abs_sub (p.vT0 + p.gST (xs t) + p.gLT p.xl + p.gET (p.fE 0) -
        p.gIT (p.fI 0)) (p.gMT (p.fM 0))
      have hb := abs_sub (p.vT0 + p.gST (xs t) + p.gLT p.xl + p.gET (p.fE 0)) (p.gIT (p.fI 0))
      have hc := abs_add4_le p.vT0 (p.gST (xs t)) (p.gLT p.xl) (p.gET (p.fE 0))
      rw [abs_of_nonneg (hp.gST_adm.nonneg _ ht)] at hc
      exact abs_div_le_div hp.tauT_pos (by linarith [hMST _ ht])
    exact (euclideanSpace_four_norm_le_sum_abs (windUpField p (xs t) 0)).trans (by linarith)
  · simpa only [dist_eq_norm] using
      (lipschitzWith_windUpField p hTm hMI hET hIT hMT (xs t)).dist_le_mul u v

/-- Global Carathéodory trajectory on `[0, t_f]` for the four-potential wind-up system. -/
@[expose] noncomputable def windUpTrajectory (p : WindUpGateSystem)
    [hp : IsAdmissibleWindUpSystem p] {KTm KMI KET KIT KMT : ℝ≥0}
    (hTm : LipschitzWith KTm (fun vT ↦ p.gTm (p.fT vT)))
    (hMI : LipschitzWith KMI (fun vM ↦ p.gMI (p.fM vM)))
    (hET : LipschitzWith KET (fun vE ↦ p.gET (p.fE vE)))
    (hIT : LipschitzWith KIT (fun vI ↦ p.gIT (p.fI vI)))
    (hMT : LipschitzWith KMT (fun vM ↦ p.gMT (p.fM vM))) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 4)) :
    ℝ → EuclideanSpace ℝ (Fin 4) :=
  (isCaratheodoryLipschitzOn_windUpField p hTm hMI hET hIT hMT htf xs hxs_m hxs_nn).forwardSol v₀

/-- Initial condition `windUpTrajectory ... 0 = v₀`. -/
@[simp, grind =]
theorem windUpTrajectory_zero (p : WindUpGateSystem) [hp : IsAdmissibleWindUpSystem p]
    {KTm KMI KET KIT KMT : ℝ≥0} (hTm : LipschitzWith KTm (fun vT ↦ p.gTm (p.fT vT)))
    (hMI : LipschitzWith KMI (fun vM ↦ p.gMI (p.fM vM)))
    (hET : LipschitzWith KET (fun vE ↦ p.gET (p.fE vE)))
    (hIT : LipschitzWith KIT (fun vI ↦ p.gIT (p.fI vI)))
    (hMT : LipschitzWith KMT (fun vM ↦ p.gMT (p.fM vM))) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 4)) :
    windUpTrajectory p hTm hMI hET hIT hMT htf xs hxs_m hxs_nn v₀ 0 = v₀ :=
  (isCaratheodoryLipschitzOn_windUpField p hTm hMI hET hIT hMT htf xs
    hxs_m hxs_nn).forwardSol_initial v₀

/-- Global existence and uniqueness of Carathéodory solutions for the four-potential wind-up
system (`obser:cuatropotenciales`, `eq:system4`) on `[0, t_f]`. -/
theorem existsUnique_windUpTrajectory (p : WindUpGateSystem) [hp : IsAdmissibleWindUpSystem p]
    {KTm KMI KET KIT KMT : ℝ≥0} (hTm : LipschitzWith KTm (fun vT ↦ p.gTm (p.fT vT)))
    (hMI : LipschitzWith KMI (fun vM ↦ p.gMI (p.fM vM)))
    (hET : LipschitzWith KET (fun vE ↦ p.gET (p.fE vE)))
    (hIT : LipschitzWith KIT (fun vI ↦ p.gIT (p.fI vI)))
    (hMT : LipschitzWith KMT (fun vM ↦ p.gMT (p.fM vM))) {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 4)) :
    ∃ V : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval V 0 tf ∧ V 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt V (windUpField p (xs t) (V t)) t) ∧
      ∀ W : ℝ → EuclideanSpace ℝ (Fin 4),
        AbsolutelyContinuousOnInterval W 0 tf → W 0 = v₀ →
        (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt W (windUpField p (xs t) (W t)) t) →
        EqOn W V (Icc 0 tf) := by
  have hcar := isCaratheodoryLipschitzOn_windUpField p hTm hMI hET hIT hMT htf xs hxs_m hxs_nn
  refine ⟨windUpTrajectory p hTm hMI hET hIT hMT htf xs hxs_m hxs_nn v₀,
    hcar.absolutelyContinuousOnInterval_forwardSol v₀, hcar.forwardSol_initial v₀,
    hcar.ae_hasDerivAt_forwardSol v₀, fun W hW_ac hW₀ hW_deriv ↦ ?_⟩
  have hW_cont : ContinuousOn W (Icc 0 tf) := uIcc_of_le htf ▸ hW_ac.continuousOn
  exact hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hW_cont fun t ht ↦ by
    rw [← hW₀]
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htf
      (hcar.integrableOn_comp hW_cont)).mp ⟨hW_ac, hW_deriv⟩ t ht

end WindUpSystem

/-! ### 2. Concrete intended-domain BCS witness (Remark Rm:Special case) -/

section ConcreteWitness

/-- Concrete Gate Control Theory parameter bundle from Remark 2 (`Rm:Special case`), with
rectified linear firing rates `f_k x = L_k * max (x - V_{uk}) 0`, hyperbolic-tangent synaptic
gains `g_{jk} x = c_{jk} * tanh x`, and identity control responses `\varphi x = x` and
`\psi x = x`. -/
@[expose] noncomputable def bcsTanhSystem (tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    LE LI LT cSE cST cLI cLT cDI cCI cET cIT : ℝ) : GateControlSystem where
  tauE := tauE; tauI := tauI; tauT := tauT
  vuE := vuE; vuI := vuI; vuT := vuT
  vE0 := vE0; vI0 := vI0; vT0 := vT0
  alphaCI := alphaCI; xl := xl
  fE := fun x ↦ LE * max (x - vuE) 0
  fI := fun x ↦ LI * max (x - vuI) 0
  fT := fun x ↦ LT * max (x - vuT) 0
  gSE := fun x ↦ cSE * Real.tanh x; gST := fun x ↦ cST * Real.tanh x
  gLI := fun x ↦ cLI * Real.tanh x; gLT := fun x ↦ cLT * Real.tanh x
  gDI := fun x ↦ cDI * Real.tanh x; gCI := fun x ↦ cCI * Real.tanh x
  gET := fun x ↦ cET * Real.tanh x; gIT := fun x ↦ cIT * Real.tanh x
  varphi := id; psi := id

/-- BCS parameterization from Remark 2 (`Rm:Special case`) using gain constant `K > 0` and
negative resting potentials `V_{k0} < 0`, setting `L_k = -K / V_{k0}`. -/
@[expose] noncomputable def bcsTanhSystemOfRatio (tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    K cSE cST cLI cLT cDI cCI cET cIT : ℝ) : GateControlSystem :=
  bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    (-K / vE0) (-K / vI0) (-K / vT0) cSE cST cLI cLT cDI cCI cET cIT

/-- Scalar parameter projection identities for `bcsTanhSystem`. -/
theorem bcsTanhSystem_scalars (tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    LE LI LT cSE cST cLI cLT cDI cCI cET cIT : ℝ) :
    let p := bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT
    p.tauE = tauE ∧ p.tauI = tauI ∧ p.tauT = tauT ∧
    p.vuE = vuE ∧ p.vuI = vuI ∧ p.vuT = vuT ∧
    p.vE0 = vE0 ∧ p.vI0 = vI0 ∧ p.vT0 = vT0 ∧
    p.alphaCI = alphaCI ∧ p.xl = xl :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Function-field projection identities for `bcsTanhSystem`. -/
theorem bcsTanhSystem_maps (tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
    LE LI LT cSE cST cLI cLT cDI cCI cET cIT : ℝ) :
    let p := bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT
    p.fE = (fun x ↦ LE * max (x - vuE) 0) ∧
    p.fI = (fun x ↦ LI * max (x - vuI) 0) ∧
    p.fT = (fun x ↦ LT * max (x - vuT) 0) ∧
    p.gSE = (fun x ↦ cSE * Real.tanh x) ∧ p.gST = (fun x ↦ cST * Real.tanh x) ∧
    p.gLI = (fun x ↦ cLI * Real.tanh x) ∧ p.gLT = (fun x ↦ cLT * Real.tanh x) ∧
    p.gDI = (fun x ↦ cDI * Real.tanh x) ∧ p.gCI = (fun x ↦ cCI * Real.tanh x) ∧
    p.gET = (fun x ↦ cET * Real.tanh x) ∧ p.gIT = (fun x ↦ cIT * Real.tanh x) ∧
    p.varphi = id ∧ p.psi = id :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh from
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm] at hdiv
  exact hdiv.congr_deriv (by
    have hsq := Real.cosh_sq_sub_sinh_sq x; linear_combination hsq / Real.cosh x ^ 2)

/-- Rectified linear firing rates `x ↦ L * max (x - vu) 0` with `0 < L` satisfy assumption `(F)`. -/
theorem isAdmissibleFiringRate_linearRect {L : ℝ} (hL : 0 < L) (vu : ℝ) :
    IsAdmissibleFiringRate (fun x ↦ L * max (x - vu) 0) vu where
  continuous := continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  zero_of_lt s hs := by simp [max_eq_right (sub_neg.mpr hs).le]
  nonneg s := mul_nonneg hL.le (le_max_right _ _)
  contDiffOn := ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn :
    ContDiffOn ℝ 1 (fun x ↦ L * (x - vu)) (Set.Ioi vu)).congr
      fun x hx ↦ by simp [max_eq_left (sub_pos.mpr hx).le]
  strictMonoOn x hx y hy hxy := by
    dsimp only; rw [max_eq_left (sub_pos.mpr hx).le, max_eq_left (sub_pos.mpr hy).le]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy vu) hL

/-- Hyperbolic-tangent synaptic gains `x ↦ c * tanh x` with `0 < c` satisfy assumption `(G)`. -/
theorem isAdmissibleSynapticGain_mul_tanh {c : ℝ} (hc : 0 < c) :
    IsAdmissibleSynapticGain (fun x ↦ c * Real.tanh x) where
  contDiffOn := by
    have htanh : ContDiff ℝ 1 Real.tanh := by
      rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from
        funext Real.tanh_eq_sinh_div_cosh]
      exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
    exact (contDiff_const.mul htanh).contDiffOn
  zero_at_zero := by simp
  strictMonoOn x _ y _ hxy := mul_lt_mul_of_pos_left
    (strictMono_of_deriv_pos (fun z ↦ by rw [(hasDerivAt_tanh z).deriv]; positivity) hxy) hc
  nonneg x hx := mul_nonneg hc.le <| by
    rw [← Real.tanh_zero]
    exact (strictMono_of_deriv_pos
      (fun z ↦ by rw [(hasDerivAt_tanh z).deriv]; positivity)).monotone hx
  bounded := ⟨c, fun x _ ↦ by
    have hle : Real.tanh x ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (div_le_one (Real.cosh_pos x)).mpr (Real.sinh_lt_cosh x).le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hc.le⟩

/-- The identity control response `id` satisfies assumption `(H)`. -/
theorem isAdmissibleControlResponse_id : IsAdmissibleControlResponse id where
  contDiff := contDiff_id; zero_at_zero := rfl; strictMono := strictMono_id

/-- Admissibility of `bcsTanhSystem` under positive time constants, positive firing-rate slopes,
positive synaptic-gain amplitudes, `alphaCI ∈ [-1, 1]`, and `xl ≥ 0`. -/
theorem isAdmissibleGateSystem_bcsTanhSystem {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT vE0 vI0 vT0 alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1)
    {xl : ℝ} (hxl : 0 ≤ xl) {LE LI LT : ℝ} (hLE : 0 < LE) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cST cLI cLT cDI cCI cET cIT : ℝ} (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI)
    (hcLT : 0 < cLT) (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT) :
    IsAdmissibleGateSystem (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      LE LI LT cSE cST cLI cLT cDI cCI cET cIT) :=
  ⟨htauE, htauI, htauT, halpha, hxl, isAdmissibleFiringRate_linearRect hLE vuE,
    isAdmissibleFiringRate_linearRect hLI vuI, isAdmissibleFiringRate_linearRect hLT vuT,
    isAdmissibleSynapticGain_mul_tanh hcSE, isAdmissibleSynapticGain_mul_tanh hcST,
    isAdmissibleSynapticGain_mul_tanh hcLI, isAdmissibleSynapticGain_mul_tanh hcLT,
    isAdmissibleSynapticGain_mul_tanh hcDI, isAdmissibleSynapticGain_mul_tanh hcCI,
    isAdmissibleSynapticGain_mul_tanh hcET, isAdmissibleSynapticGain_mul_tanh hcIT,
    isAdmissibleControlResponse_id, isAdmissibleControlResponse_id⟩

/-- Admissibility of `bcsTanhSystemOfRatio` when `K > 0` and resting potentials
`vE0, vI0, vT0 < 0`. -/
theorem isAdmissibleGateSystem_bcsTanhSystemOfRatio {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT : ℝ) {vE0 vI0 vT0 : ℝ} (hvE0 : vE0 < 0) (hvI0 : vI0 < 0) (hvT0 : vT0 < 0)
    (alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1) {xl : ℝ} (hxl : 0 ≤ xl)
    {K : ℝ} (hK : 0 < K) {cSE cST cLI cLT cDI cCI cET cIT : ℝ}
    (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI) (hcLT : 0 < cLT)
    (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT) :
    IsAdmissibleGateSystem (bcsTanhSystemOfRatio tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
      K cSE cST cLI cLT cDI cCI cET cIT) :=
  isAdmissibleGateSystem_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0 alphaCI halpha hxl
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr hK) hvE0)
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr hK) hvI0)
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr hK) hvT0)
    hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT

private lemma norm_deriv_linearRect_le {L : ℝ} (hL : 0 < L) (vu : ℝ) :
    ∀ s ∈ Set.Ioi vu, ‖deriv (fun x ↦ L * max (x - vu) 0) s‖ ≤ (⟨L, hL.le⟩ : ℝ≥0) := by
  intro s hs
  have hev : (fun x ↦ L * max (x - vu) 0) =ᶠ[𝓝 s] fun x ↦ L * (x - vu) :=
    Eventually.mono (isOpen_Ioi.mem_nhds hs) fun x hx ↦ by simp [max_eq_left (sub_pos.mpr hx).le]
  have hd : HasDerivAt (fun x ↦ L * (x - vu)) L s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const vu).const_mul L
  rw [hev.deriv_eq, hd.deriv, Real.norm_eq_abs, abs_of_pos hL]

private lemma norm_deriv_mul_tanh_le {c : ℝ} (hc : 0 < c) :
    ∀ x ∈ Set.Ioi 0, ‖deriv (fun t ↦ c * Real.tanh t) x‖ ≤ (⟨c, hc.le⟩ : ℝ≥0) := by
  intro x _
  rw [((hasDerivAt_tanh x).const_mul c).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right hc.le ((div_le_one (by positivity)).mpr
    (by nlinarith [Real.one_le_cosh x]))

/-- Global Lipschitz continuity of `responseE` for `bcsTanhSystem`. -/
theorem lipschitzWith_responseE_bcsTanhSystem {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT vE0 vI0 vT0 alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1)
    {xl : ℝ} (hxl : 0 ≤ xl) {LE LI LT : ℝ} (hLE : 0 < LE) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cST cLI cLT cDI cCI cET cIT : ℝ} (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI)
    (hcLT : 0 < cLT) (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT) :
    LipschitzWith (⟨cET, hcET.le⟩ * ⟨LE, hLE.le⟩)
      (responseE (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
        LE LI LT cSE cST cLI cLT cDI cCI cET cIT)) :=
  let _ := isAdmissibleGateSystem_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
    alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT
  lipschitzWith_responseE_of_bounds _ (norm_deriv_linearRect_le hLE vuE)
    (norm_deriv_mul_tanh_le hcET)

/-- Global Lipschitz continuity of `responseI` for `bcsTanhSystem`. -/
theorem lipschitzWith_responseI_bcsTanhSystem {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT vE0 vI0 vT0 alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1)
    {xl : ℝ} (hxl : 0 ≤ xl) {LE LI LT : ℝ} (hLE : 0 < LE) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cST cLI cLT cDI cCI cET cIT : ℝ} (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI)
    (hcLT : 0 < cLT) (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT) :
    LipschitzWith (⟨cIT, hcIT.le⟩ * ⟨LI, hLI.le⟩)
      (responseI (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
        LE LI LT cSE cST cLI cLT cDI cCI cET cIT)) :=
  let _ := isAdmissibleGateSystem_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
    alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT
  lipschitzWith_responseI_of_bounds _ (norm_deriv_linearRect_le hLI vuI)
    (norm_deriv_mul_tanh_le hcIT)

/-- Global Lipschitz continuity of `responseT` for `bcsTanhSystem`. -/
theorem lipschitzWith_responseT_bcsTanhSystem {tauE tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuI vuT vE0 vI0 vT0 alphaCI : ℝ) (halpha : alphaCI ∈ Set.Icc (-1 : ℝ) 1)
    {xl : ℝ} (hxl : 0 ≤ xl) {LE LI LT : ℝ} (hLE : 0 < LE) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cST cLI cLT cDI cCI cET cIT : ℝ} (hcSE : 0 < cSE) (hcST : 0 < cST) (hcLI : 0 < cLI)
    (hcLT : 0 < cLT) (hcDI : 0 < cDI) (hcCI : 0 < cCI) (hcET : 0 < cET) (hcIT : 0 < cIT) :
    LipschitzWith (⟨cDI, hcDI.le⟩ * 1 * ⟨LT, hLT.le⟩)
      (responseT (bcsTanhSystem tauE tauI tauT vuE vuI vuT vE0 vI0 vT0 alphaCI xl
        LE LI LT cSE cST cLI cLT cDI cCI cET cIT)) :=
  let _ := isAdmissibleGateSystem_bcsTanhSystem htauE htauI htauT vuE vuI vuT vE0 vI0 vT0
    alphaCI halpha hxl hLE hLI hLT hcSE hcST hcLI hcLT hcDI hcCI hcET hcIT
  lipschitzWith_responseT_of_bounds _ (norm_deriv_linearRect_le hLT vuT)
    (fun x _ ↦ by simp [bcsTanhSystem]) (norm_deriv_mul_tanh_le hcDI)

/-- Non-vacuity benchmark: the concrete `bcsTanhSystem` with physiological threshold `V_u = -55`
admits a unique global Carathéodory solution on `[0, t_f]` for any nonnegative `L^1` control. -/
theorem existsUnique_gateTrajectory_bcsTanh_benchmark {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let p := bcsTanhSystem 1 1 1 (-55) (-55) (-55) (-60) (-60) (-60) 0 1
      1 1 1 1 1 1 1 1 1 1 1
    ∃ V : ℝ → EuclideanSpace ℝ (Fin 3), AbsolutelyContinuousOnInterval V 0 tf ∧ V 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt V (gateField p (xs t) (V t)) t) ∧
      ∀ W : ℝ → EuclideanSpace ℝ (Fin 3), AbsolutelyContinuousOnInterval W 0 tf → W 0 = v₀ →
        (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt W (gateField p (xs t) (W t)) t) →
        EqOn W V (Icc 0 tf) := by
  have h1 := zero_lt_one (α := ℝ); have ha : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have h0 := zero_le_one (α := ℝ)
  let _ := isAdmissibleGateSystem_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-60) (-60) (-60)
    0 ha h0 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  exact existsUnique_gateTrajectory _
    (lipschitzWith_responseE_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-60) (-60) (-60)
      0 ha h0 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1)
    (lipschitzWith_responseI_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-60) (-60) (-60)
      0 ha h0 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1)
    (lipschitzWith_responseT_bcsTanhSystem h1 h1 h1 (-55) (-55) (-55) (-60) (-60) (-60)
      0 ha h0 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1)
    htf xs hxs_m hxs_nn v₀

/-- Concrete four-potential NMDA wind-up parameter bundle (`obser:cuatropotenciales`,
`Rm:Special case`), using rectified linear firing rates `L_k * max (x - V_{uk}) 0` and
hyperbolic-tangent synaptic gains `c_{jk} * tanh x`. -/
@[expose] noncomputable def bcsTanhWindUpSystem (tauE tauM tauI tauT vuE vuM vuI vuT
    vE0 vM0 vI0 vT0 xl LE LM LI LT cSE cTm cLI cMI cST cLT cET cIT cMT : ℝ) :
    WindUpGateSystem where
  tauE := tauE; tauM := tauM; tauI := tauI; tauT := tauT
  vuE := vuE; vuM := vuM; vuI := vuI; vuT := vuT
  vE0 := vE0; vM0 := vM0; vI0 := vI0; vT0 := vT0
  xl := xl
  fE := fun x ↦ LE * max (x - vuE) 0
  fM := fun x ↦ LM * max (x - vuM) 0
  fI := fun x ↦ LI * max (x - vuI) 0
  fT := fun x ↦ LT * max (x - vuT) 0
  gSE := fun x ↦ cSE * Real.tanh x
  gTm := fun x ↦ cTm * Real.tanh x
  gLI := fun x ↦ cLI * Real.tanh x
  gMI := fun x ↦ cMI * Real.tanh x
  gST := fun x ↦ cST * Real.tanh x
  gLT := fun x ↦ cLT * Real.tanh x
  gET := fun x ↦ cET * Real.tanh x
  gIT := fun x ↦ cIT * Real.tanh x
  gMT := fun x ↦ cMT * Real.tanh x

/-- Admissibility of `bcsTanhWindUpSystem` under positive time constants, positive firing-rate
slopes, positive synaptic-gain amplitudes, and `xl ≥ 0`. -/
theorem isAdmissibleWindUpSystem_bcsTanhWindUpSystem {tauE tauM tauI tauT : ℝ}
    (htauE : 0 < tauE) (htauM : 0 < tauM) (htauI : 0 < tauI) (htauT : 0 < tauT)
    (vuE vuM vuI vuT vE0 vM0 vI0 vT0 : ℝ) {xl : ℝ} (hxl : 0 ≤ xl)
    {LE LM LI LT : ℝ} (hLE : 0 < LE) (hLM : 0 < LM) (hLI : 0 < LI) (hLT : 0 < LT)
    {cSE cTm cLI cMI cST cLT cET cIT cMT : ℝ} (hcSE : 0 < cSE) (hcTm : 0 < cTm)
    (hcLI : 0 < cLI) (hcMI : 0 < cMI) (hcST : 0 < cST) (hcLT : 0 < cLT)
    (hcET : 0 < cET) (hcIT : 0 < cIT) (hcMT : 0 < cMT) :
    IsAdmissibleWindUpSystem (bcsTanhWindUpSystem tauE tauM tauI tauT vuE vuM vuI vuT
      vE0 vM0 vI0 vT0 xl LE LM LI LT cSE cTm cLI cMI cST cLT cET cIT cMT) :=
  ⟨htauE, htauM, htauI, htauT, hxl, isAdmissibleFiringRate_linearRect hLE vuE,
    isAdmissibleFiringRate_linearRect hLM vuM, isAdmissibleFiringRate_linearRect hLI vuI,
    isAdmissibleFiringRate_linearRect hLT vuT, isAdmissibleSynapticGain_mul_tanh hcSE,
    isAdmissibleSynapticGain_mul_tanh hcTm, isAdmissibleSynapticGain_mul_tanh hcLI,
    isAdmissibleSynapticGain_mul_tanh hcMI, isAdmissibleSynapticGain_mul_tanh hcST,
    isAdmissibleSynapticGain_mul_tanh hcLT, isAdmissibleSynapticGain_mul_tanh hcET,
    isAdmissibleSynapticGain_mul_tanh hcIT, isAdmissibleSynapticGain_mul_tanh hcMT⟩

private lemma lipschitzWith_comp_mul_tanh_linearRect {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (vu : ℝ) :
    LipschitzWith (⟨c, hc.le⟩ * ⟨L, hL.le⟩) (fun v ↦ c * Real.tanh (L * max (v - vu) 0)) := by
  have hf : LipschitzWith (⟨L, hL.le⟩ : ℝ≥0) (fun v ↦ L * max (v - vu) 0) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    rcases le_total (x - vu) 0 with hx | hx <;> rcases le_total (y - vu) 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      linarith [neg_le_abs (x - y)]
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      linarith [le_abs_self (x - y)]
    · rw [max_eq_left hx, max_eq_left hy]
      exact (by simp : |(x - vu) - (y - vu)| = |x - y|).le
  have hg : LipschitzWith (⟨c, hc.le⟩ : ℝ≥0) (fun x ↦ c * Real.tanh x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have htanh_cont : Continuous (fun t ↦ c * Real.tanh t) := by
        rw [show (fun t ↦ c * Real.tanh t) = fun t ↦ c * (Real.sinh t / Real.cosh t) from
          funext fun t ↦ by rw [Real.tanh_eq_sinh_div_cosh]]
        exact continuous_const.mul (Real.continuous_sinh.div Real.continuous_cosh
          fun t ↦ (Real.cosh_pos t).ne')
      obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope (fun t ↦ c * Real.tanh t)
        (fun t ↦ c * (1 / Real.cosh t ^ 2)) hlt htanh_cont.continuousOn
        fun t _ ↦ (hasDerivAt_tanh t).const_mul c
      have hyx : 0 < y - x := sub_pos.mpr hlt
      rw [Real.dist_eq, abs_sub_comm,
        show c * Real.tanh y - c * Real.tanh x = c * (1 / Real.cosh z ^ 2) * (y - x) by
          rw [hz, div_mul_cancel₀ _ hyx.ne'],
        abs_mul, abs_of_pos hyx, Real.dist_eq, abs_sub_comm, abs_of_pos hyx]
      refine mul_le_mul_of_nonneg_right ?_ hyx.le
      rw [abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right hc.le ((div_le_one (by positivity)).mpr
        (by nlinarith [Real.one_le_cosh z]))
  exact hg.comp hf

/-- Non-vacuity benchmark: the concrete four-potential `bcsTanhWindUpSystem` with physiological
threshold `V_u = -55` admits a unique global Carathéodory solution on `[0, t_f]` for any
nonnegative `L^1` control. -/
theorem existsUnique_windUpTrajectory_bcsTanh_benchmark {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ → ℝ)
    (hxs_m : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t) (v₀ : EuclideanSpace ℝ (Fin 4)) :
    let p := bcsTanhWindUpSystem 1 1 1 1 (-55) (-55) (-55) (-55) (-60) (-60) (-60) (-60) 1
      1 1 1 1 1 1 1 1 1 1 1 1 1
    ∃ V : ℝ → EuclideanSpace ℝ (Fin 4), AbsolutelyContinuousOnInterval V 0 tf ∧ V 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt V (windUpField p (xs t) (V t)) t) ∧
      ∀ W : ℝ → EuclideanSpace ℝ (Fin 4), AbsolutelyContinuousOnInterval W 0 tf → W 0 = v₀ →
        (∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt W (windUpField p (xs t) (W t)) t) →
        EqOn W V (Icc 0 tf) := by
  have h1 := zero_lt_one (α := ℝ); have h0 := zero_le_one (α := ℝ)
  let _ := isAdmissibleWindUpSystem_bcsTanhWindUpSystem h1 h1 h1 h1 (-55) (-55) (-55) (-55)
    (-60) (-60) (-60) (-60) h0 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1
  have hL := lipschitzWith_comp_mul_tanh_linearRect h1 h1 (-55)
  exact existsUnique_windUpTrajectory _ hL hL hL hL hL htf xs hxs_m hxs_nn v₀

end ConcreteWitness

end Papers.arxiv_2501_14821
