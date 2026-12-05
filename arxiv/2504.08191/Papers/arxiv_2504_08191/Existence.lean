module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmee Maitra, Ashish R. Hota, Rohit Gupta,
   Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk",
   arXiv:2504.08191, https://arxiv.org/abs/2504.08191. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08191.Invariance
public import Papers.arxiv_2504_08191.Model
public import Papers.arxiv_2504_08191.OptimalControl
public import Papers.arxiv_2504_08191.Singularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Existence of Optimal Controls and Joint Non-Vacuity Witnesses

Combines the well-posedness and simplex invariance results of `Invariance.lean` with the
Filippov reachable-set compactness and Pontryagin Maximum Principle framework of
`OptimalControl.lean` and `Singularity.lean` for Urmee Maitra, Ashish R. Hota, Rohit Gupta,
and Alfred O. Hero, *Optimal protection and vaccination against epidemics with reinfection risk*
(`arXiv:2504.08191`):

1. **Unconditional existence of Mayer trajectories and optimal controls (`Theorem 3.2`)**:
   `exists_mayerTrajectory_of_simplex`, `mayerReachableSet_nonempty_of_simplex`, and
   `exists_optimal_mayer_control_of_simplex` prove that for every positive horizon `T > 0` and
   initial simplex state `x₀ ∈ siriSimplex`, an optimal admissible control `u*` and optimal Mayer
   trajectory `z*` minimizing `z_C(z(T))` exist unconditionally.
2. **Joint non-vacuity witnesses**:
   `exists_pmp_extremal_dfe` and `exists_endemic_trajectory_with_assumptions` construct explicit
   domain trajectories and parameter tuples jointly satisfying `CompromisedImmunity`,
   `VaccinationNonsingularityAssumptions`, `IsPMPExtremal`, and strict endemic simplex
   positivity.

## Main declarations

* `Papers.arxiv_2504_08191.exists_mayerTrajectory_of_simplex`
* `Papers.arxiv_2504_08191.mayerReachableSet_nonempty_of_simplex`
* `Papers.arxiv_2504_08191.exists_optimal_mayer_control_of_simplex`
* `Papers.arxiv_2504_08191.exists_pmp_extremal_dfe`
* `Papers.arxiv_2504_08191.exists_endemic_trajectory_with_assumptions`

## Source correspondence

- `main.tex` (`arXiv:2504.08191`, Sections 3 & 4):
  - Theorem 3.2 (`main.tex:383-388`): `exists_optimal_mayer_control_of_simplex`.
  - PMP extremal and endemic parameter regime (`main.tex:407-423, 665-682`):
    `exists_pmp_extremal_dfe`, `exists_endemic_trajectory_with_assumptions`.
-/

namespace Papers.arxiv_2504_08191

open Filter Topology Metric Set MeasureTheory

public section

private noncomputable def xSCLM' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := xS, map_add' := xS_add, map_smul' := xS_smul }

private noncomputable def xICLM' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := xI, map_add' := xI_add, map_smul' := xI_smul }

private noncomputable def xRCLM' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := xR, map_add' := xR_add, map_smul' := xR_smul }

private noncomputable def zCCLM' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := zC, map_add' := zC_add, map_smul' := zC_smul }

private noncomputable def zSCLM' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := zS, map_add' := zS_add, map_smul' := zS_smul }

private noncomputable def zRCLM' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := zR, map_add' := zR_add, map_smul' := zR_smul }

private noncomputable def mkMayerCLM : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : ℝ × ℝ × ℝ ↦ mkMayerState q.1 q.2.1 q.2.2
      map_add' := fun a b ↦ by
        rw [← mkMayerState_eta (mkMayerState a.1 a.2.1 a.2.2 + mkMayerState b.1 b.2.1 b.2.2)]
        congr 1 <;> simp [zC_add, zS_add, zR_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply]
        rw [← mkMayerState_eta (c • mkMayerState a.1 a.2.1 a.2.2)]
        congr 1 <;> simp [zC_smul, zS_smul, zR_smul] }

private lemma continuous_mkMayerTriple :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ mkMayerState q.1 q.2.1 q.2.2) :=
  mkMayerCLM.continuous

private noncomputable def mkStateCLM : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : ℝ × ℝ × ℝ ↦ mkState q.1 q.2.1 q.2.2
      map_add' := fun a b ↦ by
        rw [← mkState_eta (mkState a.1 a.2.1 a.2.2 + mkState b.1 b.2.1 b.2.2)]
        congr 1 <;> simp [xS_add, xI_add, xR_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply]
        rw [← mkState_eta (c • mkState a.1 a.2.1 a.2.2)]
        congr 1 <;> simp [xS_smul, xI_smul, xR_smul] }

private lemma continuous_mkStateTriple :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ mkState q.1 q.2.1 q.2.2) :=
  mkStateCLM.continuous

private lemma norm_state_le_of_coords {v : EuclideanSpace ℝ (Fin 3)} {B : ℝ}
    (hsum : |xS v| + |xI v| + |xR v| ≤ B) :
    ‖v‖ ≤ ‖mkStateCLM‖ * B := by
  have h1 : ‖(xS v, xI v, xR v)‖ ≤ B := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 := abs_nonneg (xS v); have h2 := abs_nonneg (xI v); have h3 := abs_nonneg (xR v)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  calc ‖v‖ = ‖mkStateCLM (xS v, xI v, xR v)‖ := by
        change ‖v‖ = ‖mkState (xS v) (xI v) (xR v)‖
        rw [mkState_eta]
    _ ≤ ‖mkStateCLM‖ * ‖(xS v, xI v, xR v)‖ := mkStateCLM.le_opNorm _
    _ ≤ ‖mkStateCLM‖ * B := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

private lemma norm_mayer_le_of_coords {v : EuclideanSpace ℝ (Fin 3)} {B : ℝ}
    (hsum : |zC v| + |zS v| + |zR v| ≤ B) :
    ‖v‖ ≤ ‖mkMayerCLM‖ * B := by
  have h1 : ‖(zC v, zS v, zR v)‖ ≤ B := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 := abs_nonneg (zC v); have h2 := abs_nonneg (zS v); have h3 := abs_nonneg (zR v)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  calc ‖v‖ = ‖mkMayerCLM (zC v, zS v, zR v)‖ := by
        change ‖v‖ = ‖mkMayerState (zC v) (zS v) (zR v)‖
        rw [mkMayerState_eta]
    _ ≤ ‖mkMayerCLM‖ * ‖(zC v, zS v, zR v)‖ := mkMayerCLM.le_opNorm _
    _ ≤ ‖mkMayerCLM‖ * B := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

private lemma continuous_siriRunningCost_pair (p : SIRIParams) :
    Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ siriRunningCost p q.2 q.1) := by
  have h_eq : (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ siriRunningCost p q.2 q.1) =
      fun q ↦ p.cP * (1 - q.1.1) * (xSCLM' q.2 + xRCLM' q.2) +
        p.cV * q.1.2 * xSCLM' q.2 + p.cI * xICLM' q.2 := by
    ext q
    exact siriRunningCost_apply p q.2 q.1
  rw [h_eq]
  have hxS_c : Continuous xSCLM' := xSCLM'.continuous
  have hxI_c : Continuous xICLM' := xICLM'.continuous
  have hxR_c : Continuous xRCLM' := xRCLM'.continuous
  fun_prop

private lemma ae_siriControlSet_uIoc {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleSIRIControl p T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ s ∂volume.restrict (uIoc 0 t), u s ∈ siriControlSet p ∧ s ∈ Icc 0 T := by
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [uIoc_of_le ht.1]
  have hu_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), u s ∈ siriControlSet p :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (isAdmissibleSIRIControl_iff.mp hu).2
  filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioc] with s hus hs_ioc
  exact ⟨hus, hsub hs_ioc⟩

private lemma intervalIntegrable_siriRunningCost {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleSIRIControl p T u)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_simp : ∀ t ∈ Icc 0 T, x t ∈ siriSimplex) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ siriRunningCost p (x s) (u s)) volume 0 t := by
  obtain ⟨hu_meas, _⟩ := isAdmissibleSIRIControl_iff.mp hu
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hu_sub : AEStronglyMeasurable u (volume.restrict (Ioc 0 t)) :=
    hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hx_sub : ContinuousOn x (Ioc 0 t) := hx_cont.mono hsub
  have haes : AEStronglyMeasurable (fun s ↦ siriRunningCost p (x s) (u s))
      (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht.1]
    exact (continuous_siriRunningCost_pair p).comp_aestronglyMeasurable
      (hu_sub.prodMk (hx_sub.aestronglyMeasurable measurableSet_Ioc))
  have hae_bnd : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      ‖siriRunningCost p (x s) (u s)‖ ≤ 2 * p.cP + p.cV + p.cI := by
    filter_upwards [ae_siriControlSet_uIoc hu ht] with s ⟨hus, hsT⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (siriRunningCost_nonneg (hx_simp s hsT) hus)]
    exact siriRunningCost_le_bound (hx_simp s hsT) hus
  exact intervalIntegrable_const.mono_fun' haes hae_bnd

private lemma intervalIntegrable_siriField_on {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleSIRIControl p T u)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_simp : ∀ t ∈ Icc 0 T, x t ∈ siriSimplex) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ siriField p (u s) (x s)) volume 0 t := by
  obtain ⟨hu_meas, _⟩ := isAdmissibleSIRIControl_iff.mp hu
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hcont_f : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      siriField p q.1 q.2) := by
    have h_eq : (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ siriField p q.1 q.2) =
        fun q ↦ mkState
          (-p.beta * xSCLM' q.2 * xICLM' q.2 * q.1.1 - xSCLM' q.2 * q.1.2)
          (p.beta * xSCLM' q.2 * xICLM' q.2 * q.1.1 +
            p.betaHat * xRCLM' q.2 * xICLM' q.2 * q.1.1 - p.gamma * xICLM' q.2)
          (-p.betaHat * xRCLM' q.2 * xICLM' q.2 * q.1.1 +
            xSCLM' q.2 * q.1.2 + p.gamma * xICLM' q.2) := by
      funext q
      rw [← mkState_eta (siriField p q.1 q.2), xS_siriField, xI_siriField, xR_siriField]
      rfl
    rw [h_eq]
    have hxS_c : Continuous xSCLM' := xSCLM'.continuous
    have hxI_c : Continuous xICLM' := xICLM'.continuous
    have hxR_c : Continuous xRCLM' := xRCLM'.continuous
    refine continuous_mkStateTriple.comp
      (f := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
        (-p.beta * xSCLM' q.2 * xICLM' q.2 * q.1.1 - xSCLM' q.2 * q.1.2,
          p.beta * xSCLM' q.2 * xICLM' q.2 * q.1.1 +
            p.betaHat * xRCLM' q.2 * xICLM' q.2 * q.1.1 - p.gamma * xICLM' q.2,
          -p.betaHat * xRCLM' q.2 * xICLM' q.2 * q.1.1 +
            xSCLM' q.2 * q.1.2 + p.gamma * xICLM' q.2)) ?_
    fun_prop
  have haes : AEStronglyMeasurable (fun s ↦ siriField p (u s) (x s))
      (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht.1]
    exact hcont_f.comp_aestronglyMeasurable
      ((hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).prodMk
        ((hx_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc))
  let B : ℝ := (p.beta + 1) + (p.beta + p.betaHat + p.gamma) + (p.betaHat + p.gamma + 1)
  have hae_bnd : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      ‖siriField p (u s) (x s)‖ ≤ ‖mkStateCLM‖ * B := by
    filter_upwards [ae_siriControlSet_uIoc hu ht] with s ⟨hus, hsT⟩
    obtain ⟨hS0, hI0, hR0, hsum⟩ := mem_siriSimplex_iff.mp (hx_simp s hsT)
    obtain ⟨hu1_0, hu1_1, hu2_0, hu2_1⟩ := mem_siriControlSet_iff.mp hus
    have hb : 0 ≤ p.beta := p.beta_pos.le
    have hbh : 0 ≤ p.betaHat := p.betaHat_pos.le
    have hg : 0 ≤ p.gamma := p.gamma_pos.le
    have hu1_nn : 0 ≤ (u s).1 := p.uPMin_pos.le.trans hu1_0
    have hS1 : xS (x s) ≤ 1 := by linarith
    have hI1 : xI (x s) ≤ 1 := by linarith
    have hR1 : xR (x s) ≤ 1 := by linarith
    have hb1 : |xS (siriField p (u s) (x s))| ≤ p.beta + 1 := by
      rw [xS_siriField, abs_le]
      refine ⟨?_, ?_⟩
      · have : p.beta * xS (x s) * xI (x s) * (u s).1 ≤ p.beta * 1 * 1 * 1 := by gcongr
        have : xS (x s) * (u s).2 ≤ 1 * 1 := by gcongr; exact hu2_1.trans p.uVMax_lt_one.le
        linarith
      · have : 0 ≤ p.beta * xS (x s) * xI (x s) * (u s).1 := by positivity
        have : 0 ≤ xS (x s) * (u s).2 := mul_nonneg hS0 hu2_0
        linarith
    have hb2 : |xI (siriField p (u s) (x s))| ≤ p.beta + p.betaHat + p.gamma := by
      rw [xI_siriField, abs_le]
      refine ⟨?_, ?_⟩
      · have : 0 ≤ p.beta * xS (x s) * xI (x s) * (u s).1 := by positivity
        have : 0 ≤ p.betaHat * xR (x s) * xI (x s) * (u s).1 := by positivity
        have : p.gamma * xI (x s) ≤ p.gamma * 1 := by gcongr
        linarith
      · have : p.beta * xS (x s) * xI (x s) * (u s).1 ≤ p.beta * 1 * 1 * 1 := by gcongr
        have : p.betaHat * xR (x s) * xI (x s) * (u s).1 ≤ p.betaHat * 1 * 1 * 1 := by gcongr
        have : 0 ≤ p.gamma * xI (x s) := mul_nonneg hg hI0
        linarith
    have hb3 : |xR (siriField p (u s) (x s))| ≤ p.betaHat + p.gamma + 1 := by
      rw [xR_siriField, abs_le]
      refine ⟨?_, ?_⟩
      · have : p.betaHat * xR (x s) * xI (x s) * (u s).1 ≤ p.betaHat * 1 * 1 * 1 := by gcongr
        have : 0 ≤ xS (x s) * (u s).2 := mul_nonneg hS0 hu2_0
        have : 0 ≤ p.gamma * xI (x s) := mul_nonneg hg hI0
        linarith
      · have : 0 ≤ p.betaHat * xR (x s) * xI (x s) * (u s).1 := by positivity
        have : xS (x s) * (u s).2 ≤ 1 * 1 := by gcongr; exact hu2_1.trans p.uVMax_lt_one.le
        have : p.gamma * xI (x s) ≤ p.gamma * 1 := by gcongr
        linarith
    exact norm_state_le_of_coords (by dsimp [B]; linarith)
  exact intervalIntegrable_const.mono_fun' haes hae_bnd

private lemma intervalIntegrable_mayerField_on {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleSIRIControl p T u)
    {z : ℝ → EuclideanSpace ℝ (Fin 3)} (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_simp : ∀ t ∈ Icc 0 T,
      mkState (zS (z t)) (1 - zS (z t) - zR (z t)) (zR (z t)) ∈ siriSimplex)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ mayerField p (u s) (z s)) volume 0 t := by
  obtain ⟨hu_meas, _⟩ := isAdmissibleSIRIControl_iff.mp hu
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hcont_m : Continuous (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      mayerField p q.1 q.2) := by
    have h_eq : (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ mayerField p q.1 q.2) =
        fun q ↦ mkMayerState
          (p.cP * (zSCLM' q.2 + zRCLM' q.2) + p.cI * (1 - zSCLM' q.2 - zRCLM' q.2) -
            p.cP * (zSCLM' q.2 + zRCLM' q.2) * q.1.1 + p.cV * zSCLM' q.2 * q.1.2)
          (-p.beta * zSCLM' q.2 * (1 - zSCLM' q.2 - zRCLM' q.2) * q.1.1 - zSCLM' q.2 * q.1.2)
          (p.gamma * (1 - zSCLM' q.2 - zRCLM' q.2) -
            p.betaHat * zRCLM' q.2 * (1 - zSCLM' q.2 - zRCLM' q.2) * q.1.1 +
            zSCLM' q.2 * q.1.2) := by
      funext q
      rw [← mkMayerState_eta (mayerField p q.1 q.2), zC_mayerField, zS_mayerField, zR_mayerField]
      congr 1 <;> dsimp [zSCLM', zRCLM'] <;> ring
    rw [h_eq]
    have hzS_c : Continuous zSCLM' := zSCLM'.continuous
    have hzR_c : Continuous zRCLM' := zRCLM'.continuous
    refine continuous_mkMayerTriple.comp
      (f := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
        (p.cP * (zSCLM' q.2 + zRCLM' q.2) + p.cI * (1 - zSCLM' q.2 - zRCLM' q.2) -
            p.cP * (zSCLM' q.2 + zRCLM' q.2) * q.1.1 + p.cV * zSCLM' q.2 * q.1.2,
          -p.beta * zSCLM' q.2 * (1 - zSCLM' q.2 - zRCLM' q.2) * q.1.1 - zSCLM' q.2 * q.1.2,
          p.gamma * (1 - zSCLM' q.2 - zRCLM' q.2) -
            p.betaHat * zRCLM' q.2 * (1 - zSCLM' q.2 - zRCLM' q.2) * q.1.1 +
            zSCLM' q.2 * q.1.2)) ?_
    fun_prop
  have haes : AEStronglyMeasurable (fun s ↦ mayerField p (u s) (z s))
      (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht.1]
    exact hcont_m.comp_aestronglyMeasurable
      ((hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).prodMk
        ((hz_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc))
  let B : ℝ := (2 * p.cP + p.cV + p.cI) + (p.beta + 1) + (p.betaHat + p.gamma + 1)
  have hae_bnd : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      ‖mayerField p (u s) (z s)‖ ≤ ‖mkMayerCLM‖ * B := by
    filter_upwards [ae_siriControlSet_uIoc hu ht] with s ⟨hus, hsT⟩
    obtain ⟨hS0, hI0, hR0, hsum⟩ := mem_siriSimplex_iff.mp (hz_simp s hsT)
    simp only [xS_mkState, xI_mkState, xR_mkState] at hS0 hI0 hR0 hsum
    obtain ⟨hu1_0, hu1_1, hu2_0, hu2_1⟩ := mem_siriControlSet_iff.mp hus
    have hb : 0 ≤ p.beta := p.beta_pos.le
    have hbh : 0 ≤ p.betaHat := p.betaHat_pos.le
    have hg : 0 ≤ p.gamma := p.gamma_pos.le
    have hu1_nn : 0 ≤ (u s).1 := p.uPMin_pos.le.trans hu1_0
    have hS1 : zS (z s) ≤ 1 := by linarith
    have hI1 : 1 - zS (z s) - zR (z s) ≤ 1 := by linarith
    have hR1 : zR (z s) ≤ 1 := by linarith
    have hc_eq : zC (mayerField p (u s) (z s)) =
        siriRunningCost p (mkState (zS (z s)) (1 - zS (z s) - zR (z s)) (zR (z s))) (u s) := by
      rw [zC_mayerField, siriRunningCost_apply]
      simp only [xS_mkState, xI_mkState, xR_mkState]
    have hb0 : |zC (mayerField p (u s) (z s))| ≤ 2 * p.cP + p.cV + p.cI := by
      rw [hc_eq, abs_of_nonneg (siriRunningCost_nonneg (hz_simp s hsT) hus)]
      exact siriRunningCost_le_bound (hz_simp s hsT) hus
    have hb1 : |zS (mayerField p (u s) (z s))| ≤ p.beta + 1 := by
      rw [zS_mayerField, abs_le]
      refine ⟨?_, ?_⟩
      · have : p.beta * zS (z s) * (1 - zS (z s) - zR (z s)) * (u s).1 ≤ p.beta * 1 * 1 * 1 := by
          gcongr
        have : zS (z s) * (u s).2 ≤ 1 * 1 := by gcongr; exact hu2_1.trans p.uVMax_lt_one.le
        linarith
      · have : 0 ≤ p.beta * zS (z s) * (1 - zS (z s) - zR (z s)) * (u s).1 := by positivity
        have : 0 ≤ zS (z s) * (u s).2 := mul_nonneg hS0 hu2_0
        linarith
    have hb2 : |zR (mayerField p (u s) (z s))| ≤ p.betaHat + p.gamma + 1 := by
      rw [zR_mayerField, abs_le]
      refine ⟨?_, ?_⟩
      · have : p.betaHat * zR (z s) * (1 - zS (z s) - zR (z s)) * (u s).1 ≤
            p.betaHat * 1 * 1 * 1 := by gcongr
        have : 0 ≤ zS (z s) * (u s).2 := mul_nonneg hS0 hu2_0
        have : 0 ≤ p.gamma * (1 - zS (z s) - zR (z s)) := mul_nonneg hg hI0
        linarith
      · have : 0 ≤ p.betaHat * zR (z s) * (1 - zS (z s) - zR (z s)) * (u s).1 := by positivity
        have : zS (z s) * (u s).2 ≤ 1 * 1 := by gcongr; exact hu2_1.trans p.uVMax_lt_one.le
        have : p.gamma * (1 - zS (z s) - zR (z s)) ≤ p.gamma * 1 := by gcongr
        linarith
    exact norm_mayer_le_of_coords (by dsimp [B]; linarith)
  exact intervalIntegrable_const.mono_fun' haes hae_bnd

/-- **Global existence of Carathéodory Mayer trajectories on `[0, T]` (`main.tex:387`)**:
for any `0 ≤ T`, any initial epidemic state `x₀ ∈ siriSimplex`, and any admissible control `u`,
there exists a Carathéodory Mayer trajectory `z` starting at `mkMayerState 0 (xS x₀) (xR x₀)`. -/
theorem exists_mayerTrajectory_of_simplex {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ siriSimplex)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleMayerControl p T u) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 3),
      IsMayerTrajectory p T (mkMayerState 0 (xS x₀) (xR x₀)) u z := by
  have hu_siri : IsAdmissibleSIRIControl p T u :=
    isAdmissibleSIRIControl_iff.mpr (isAdmissibleMayerControl_iff.mp hu)
  obtain ⟨x, hx_sol, hx_simp, _⟩ := existsUnique_siriSol_Icc hT hu_siri hx₀
  obtain ⟨hx_cont, hx_0, hx_int⟩ := isSIRICaratheodorySol_iff.mp hx_sol
  let xC : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, siriRunningCost p (x s) (u s)
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ mkMayerState (xC t) (xS (x t)) (xR (x t))
  have hint_T : IntervalIntegrable (fun s ↦ siriRunningCost p (x s) (u s)) volume 0 T :=
    intervalIntegrable_siriRunningCost hu_siri hx_cont hx_simp (right_mem_Icc.mpr hT)
  have hxC_cont : ContinuousOn xC (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval' hint_T
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
  have hz_cont : ContinuousOn z (Icc 0 T) := by
    have hprojS : ContinuousOn (fun t ↦ xS (x t)) (Icc 0 T) :=
      xSCLM'.continuous.comp_continuousOn hx_cont
    have hprojR : ContinuousOn (fun t ↦ xR (x t)) (Icc 0 T) :=
      xRCLM'.continuous.comp_continuousOn hx_cont
    intro t ht
    exact continuous_mkMayerTriple.continuousAt.tendsto.comp
      ((hxC_cont t ht).prodMk ((hprojS t ht).prodMk (hprojR t ht)))
  have hz_simp : ∀ t ∈ Icc 0 T,
      mkState (zS (z t)) (1 - zS (z t) - zR (z t)) (zR (z t)) ∈ siriSimplex := by
    intro t ht
    have hxt_simp := hx_simp t ht
    have hsum : xS (x t) + xI (x t) + xR (x t) = 1 := (mem_siriSimplex_iff.mp hxt_simp).2.2.2
    have hxi_eq : 1 - xS (x t) - xR (x t) = xI (x t) := by linarith
    simpa [z, hxi_eq, mkState_eta] using hxt_simp
  refine ⟨z, isMayerTrajectory_iff.mpr ⟨hz_cont, hz_simp, fun t ht ↦ ?_⟩⟩
  have h0_eq : mkMayerState 0 (xS x₀) (xR x₀) = z 0 := by
    simp [z, xC, hx_0]
  rw [h0_eq]
  have hxt_eq := hx_int t ht
  have hint_f := intervalIntegrable_siriField_on hu_siri hx_cont hx_simp ht
  have hint_m := intervalIntegrable_mayerField_on hu_siri hz_cont hz_simp ht
  have hS_int : xS (x t) = xS x₀ + ∫ s in (0 : ℝ)..t, xS (siriField p (u s) (x s)) := by
    have hcomm := xSCLM'.intervalIntegral_comp_comm hint_f
    have hL := congrArg xSCLM' hxt_eq
    rw [map_add] at hL
    simpa [xSCLM'] using hL.trans (congrArg (xS x₀ + ·) hcomm.symm)
  have hR_int : xR (x t) = xR x₀ + ∫ s in (0 : ℝ)..t, xR (siriField p (u s) (x s)) := by
    have hcomm := xRCLM'.intervalIntegral_comp_comm hint_f
    have hL := congrArg xRCLM' hxt_eq
    rw [map_add] at hL
    simpa [xRCLM'] using hL.trans (congrArg (xR x₀ + ·) hcomm.symm)
  have h_ae_m : (fun s ↦ mayerField p (u s) (z s)) =ᶠ[ae (volume.restrict (uIoc 0 t))]
      fun s ↦ mkMayerState (siriRunningCost p (x s) (u s))
        (xS (siriField p (u s) (x s))) (xR (siriField p (u s) (x s))) := by
    rw [uIoc_of_le ht.1]
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs_ioc
    have hsT : s ∈ Icc 0 T := hsub hs_ioc
    have hsum : xS (x s) + xI (x s) + xR (x s) = 1 :=
      (mem_siriSimplex_iff.mp (hx_simp s hsT)).2.2.2
    have hxi_eq : 1 - xS (x s) - xR (x s) = xI (x s) := by linarith
    rw [← mkMayerState_eta (mayerField p (u s) (z s))]
    congr 1
    · rw [zC_mayerField, siriRunningCost_apply]
      simp only [z, zS_mkMayerState, zR_mkMayerState, hxi_eq]
    · rw [zS_mayerField, xS_siriField]
      simp only [z, zS_mkMayerState, zR_mkMayerState, hxi_eq]
    · rw [zR_mayerField, xR_siriField]
      simp only [z, zS_mkMayerState, zR_mkMayerState, hxi_eq]
  have h_int_eq : ∫ s in (0 : ℝ)..t, mayerField p (u s) (z s) =
      mkMayerState (xC t)
        (∫ s in (0 : ℝ)..t, xS (siriField p (u s) (x s)))
        (∫ s in (0 : ℝ)..t, xR (siriField p (u s) (x s))) := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp h_ae_m)]
    have hint_m' : IntervalIntegrable
        (fun s ↦ mkMayerState (siriRunningCost p (x s) (u s))
          (xS (siriField p (u s) (x s))) (xR (siriField p (u s) (x s)))) volume 0 t :=
      hint_m.congr_ae h_ae_m
    rw [← mkMayerState_eta (∫ s in (0 : ℝ)..t, mkMayerState _ _ _)]
    congr 1
    · have hc0 := zCCLM'.intervalIntegral_comp_comm hint_m'
      simpa [xC, zCCLM'] using hc0.symm
    · have hc1 := zSCLM'.intervalIntegral_comp_comm hint_m'
      simpa [zSCLM'] using hc1.symm
    · have hc2 := zRCLM'.intervalIntegral_comp_comm hint_m'
      simpa [zRCLM'] using hc2.symm
  rw [h_int_eq, ← mkMayerState_eta (z t), ← mkMayerState_eta (z 0 + mkMayerState _ _ _)]
  congr 1
  · simp [z, xC, zC_add]
  · simp [z, zS_add, hS_int, hx_0]
  · simp [z, zR_add, hR_int, hx_0]

/-- Nonemptiness of the Mayer reachable set `mayerReachableSet p T (mkMayerState 0 (xS x₀) (xR x₀))`
for any `0 ≤ T` and initial epidemic state `x₀ ∈ siriSimplex`. -/
theorem mayerReachableSet_nonempty_of_simplex {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ siriSimplex) :
    (mayerReachableSet p T (mkMayerState 0 (xS x₀) (xR x₀))).Nonempty :=
  mayerReachableSet_nonempty_of_exists p T _ fun _ hu ↦
    exists_mayerTrajectory_of_simplex hT hx₀ hu

/-- **Unconditional existence of an optimal control (Theorem 3.2, `main.tex:383-388`)**:
for any `p : SIRIParams`, positive time horizon `T > 0`, and initial simplex state
`x₀ ∈ siriSimplex`, there exist an admissible control `u*` and Mayer trajectory `z*` starting at
`mkMayerState 0 (xS x₀) (xR x₀)` minimizing `z_C(z(T))` over all admissible controls and
trajectories. -/
theorem exists_optimal_mayer_control_of_simplex (p : SIRIParams) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ siriSimplex) :
    ∃ (u_star : ℝ → ℝ × ℝ) (z_star : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleMayerControl p T u_star ∧
      IsMayerTrajectory p T (mkMayerState 0 (xS x₀) (xR x₀)) u_star z_star ∧
      ∀ (u : ℝ → ℝ × ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsAdmissibleMayerControl p T u →
        IsMayerTrajectory p T (mkMayerState 0 (xS x₀) (xR x₀)) u z →
          zC (z_star T) ≤ zC (z T) :=
  exists_optimal_mayer_control p hT _ (mayerReachableSet_nonempty_of_simplex hT.le hx₀)

/-- **Joint non-vacuity witness for `IsPMPExtremal` (`main.tex:407-423`)**:
for any `p : SIRIParams` with `p.betaHat = p.gamma` and any horizon `T : ℝ`, the disease-free
trajectory `z(t) = (0, 0, 1)` under full protection `u(t) = (1, 0)` with linear costate
`λ(t) = (1, c_I(t - T), c_I(t - T))` satisfies every condition of `IsPMPExtremal p T z lam u`. -/
theorem exists_pmp_extremal_dfe {p : SIRIParams} (hbg : p.betaHat = p.gamma) (T : ℝ) :
    ∃ (z lam : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ × ℝ),
      IsPMPExtremal p T z lam u := by
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ mkMayerState 0 0 1
  let lam : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    mkMayerState 1 (p.cI * (t - T)) (p.cI * (t - T))
  let u : ℝ → ℝ × ℝ := fun _ ↦ (1, 0)
  refine ⟨z, lam, u, isPMPExtremal_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun t _ ↦ ?_,
    fun t _ ↦ ?_, ?_, fun t _ v hv ↦ ?_⟩⟩
  · exact mem_siriControlSet_iff.mpr ⟨p.uPMin_lt_one.le, le_rfl, le_rfl, p.uVMax_pos.le⟩
  · simp [z, mem_siriSimplex_iff]
  · have hfield0 : mayerField p (u t) (z t) = 0 := by
      rw [← mkMayerState_eta (mayerField p (u t) (z t))]
      have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = mkMayerState 0 0 0 := by
        rw [← mkMayerState_eta (0 : EuclideanSpace ℝ (Fin 3))]
        congr 1
        · exact zCCLM'.map_zero
        · exact zSCLM'.map_zero
        · exact zRCLM'.map_zero
      rw [h0]
      congr 1 <;> simp [z, u, zC_mayerField, zS_mayerField, zR_mayerField]
    rw [hfield0]
    exact hasDerivAt_const t (mkMayerState 0 0 1)
  · have hlin : HasDerivAt (fun τ : ℝ ↦ p.cI * (τ - T)) p.cI t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const T).const_mul p.cI
    have hd_lam : HasDerivAt lam (mkMayerState 0 p.cI p.cI) t := by
      have htuple : HasDerivAt (fun τ : ℝ ↦ ((1 : ℝ), p.cI * (τ - T), p.cI * (τ - T)))
          ((0 : ℝ), p.cI, p.cI) t :=
        (hasDerivAt_const t (1 : ℝ)).prodMk (hlin.prodMk hlin)
      exact mkMayerCLM.hasFDerivAt.comp_hasDerivAt t htuple
    convert hd_lam using 1
    rw [← mkMayerState_eta (mayerCostateField p (z t) (u t) (lam t))]
    congr 1
    · simp only [mayerCostateField_def, zC_mkMayerState]
    · simp only [mayerCostateField_def, z, u, lam, lamC_mkMayerState, lamS_mkMayerState,
        lamR_mkMayerState, zS_mkMayerState, zR_mkMayerState]
      rw [hbg]; ring
    · simp only [mayerCostateField_def, z, u, lam, lamC_mkMayerState, lamS_mkMayerState,
        lamR_mkMayerState, zS_mkMayerState, zR_mkMayerState]
      rw [hbg]; ring
  · rw [mayerTerminalCostate_eq, ← mkMayerState_eta (lam T)]
    congr 1 <;> simp [lam]
  · obtain ⟨_, hv1_le, _, _⟩ := mem_siriControlSet_iff.mp hv
    rw [mayerHamiltonian_eq_affine, mayerHamiltonian_eq_affine]
    have hprot : mayerSwitchingProt p (z t) (lam t) = -p.cP := by
      rw [mayerSwitchingProt_eq]
      simp [z, lam]
    have hvacc : mayerSwitchingVacc p (z t) (lam t) = 0 := by
      rw [mayerSwitchingVacc_eq]
      simp [z]
    rw [hprot, hvacc]
    dsimp [u]
    nlinarith [p.cP_pos]

/-- **Joint endemic trajectory and assumption witness (`Table 1`, `main.tex:665-682`)**:
under `case1Params`, both `CompromisedImmunity` and `VaccinationNonsingularityAssumptions` hold,
and for any horizon `T ≥ 0` and endemic initial state `x₀ = mkState (1/2) (1/4) (1/4)`, the unique
Carathéodory solution under `u(t) = (u_{Pmin}, 0)` stays strictly inside `siriEndemicSimplex`
(`0 < xS (x t)` and `0 < xI (x t)`) for all `t ∈ [0, T]`. -/
theorem exists_endemic_trajectory_with_assumptions {T : ℝ} (hT : 0 ≤ T) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := mkState (1 / 2) (1 / 4) (1 / 4)
    let u : ℝ → ℝ × ℝ := fun _ ↦ (case1Params.uPMin, 0)
    CompromisedImmunity case1Params ∧
    VaccinationNonsingularityAssumptions case1Params ∧
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSIRICaratheodorySol case1Params T u x₀ x ∧
      ∀ t ∈ Icc 0 T, 0 < xS (x t) ∧ 0 < xI (x t) := by
  intro x₀ u
  obtain ⟨hcomp, hassump, _⟩ := case1Params_valid
  have hx₀ : x₀ ∈ siriEndemicSimplex := by
    simp [x₀, mem_siriEndemicSimplex_iff]; norm_num
  have hu : IsAdmissibleSIRIControl case1Params T u :=
    IsAdmissibleSIRIControl.of_continuousOn continuousOn_const fun _ _ ↦
      mem_siriControlSet_iff.mpr
        ⟨le_rfl, case1Params.uPMin_lt_one.le, le_rfl, case1Params.uVMax_pos.le⟩
  obtain ⟨x, hx_sol, _, _⟩ := existsUnique_siriSol_Icc hT hu
    (siriEndemicSimplex_subset_siriSimplex hx₀)
  refine ⟨hcomp, hassump, x, hx_sol, fun t ht ↦ ?_⟩
  have hend := siriSol_mem_siriEndemicSimplex hT hu hx_sol hx₀ ht
  exact ⟨(mem_siriEndemicSimplex_iff.mp hend).1, (mem_siriEndemicSimplex_iff.mp hend).2.1⟩

end

end Papers.arxiv_2504_08191
