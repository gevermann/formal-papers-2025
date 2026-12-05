module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13123.AdaptiveAlgorithms
public import Papers.arxiv_2508_13123.ImplicitEulerNewton
public import Papers.arxiv_2508_13123.ReducedGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Clinical HIV-1 Pipeline Synthesis and Section 6 Standing-Assumption Counterexamples

This module formalizes in Lean under standard Lean axioms two complementary pillars for
`arXiv:2508.13123v1`:

1. **Standing-assumption clinical counterexamples to the unrepaired Section 6 bounds**:
   `oscillatoryImmuneControl`, `oscillatory_counterexample_5_40`,
   `oscillatory_counterexample_theorems_1_and_2_table1`, and
   `coarse_adjoint_counterexample_theorem_3_table1` on `table1Rates`, `table1DeathRate`, and
   `paperInitState` over $[0, 1]$.
2. **Adaptive re-interpolation invariance and joint Patient 1 clinical HIV-1 pipeline**:
   `refineCells_preserves_clinical_ctl_regimes` and `clinical_hiv_pipeline_joint_nonvacuity` on
   `patient1Sample`, `patient1CTLParams`, `table1Rates`, `paperInitState`, $T = 363$,
   `initialClinicalMesh`, and `clinicalAcgaBeta = 7 / 8`.

## Main declarations

* `Papers.arxiv_2508_13123.oscillatoryImmuneControl`
* `Papers.arxiv_2508_13123.oscillatory_counterexample_5_40`
* `Papers.arxiv_2508_13123.oscillatory_counterexample_theorems_1_and_2_table1`
* `Papers.arxiv_2508_13123.coarse_adjoint_counterexample_theorem_3_table1`
* `Papers.arxiv_2508_13123.refineCells_preserves_clinical_ctl_regimes`
* `Papers.arxiv_2508_13123.clinical_hiv_pipeline_joint_nonvacuity`

## Source correspondence

* `HIV_2025_v14.tex`, Section 6, lines 1217--1503
  (`\label{6.18}`--`\label{6.21}`): Section 1--2 declarations.
* `HIV_2025_v14.tex`, Sections 2--8: Section 3 declarations.

## Formalization Notes

* In `arXiv:2508.13123` (v1), Section 6.1--6.2, $\|\tau E\|_{H^1(\Omega_t)}$ is bounded by
  $\|\tau E_\tau\|_{L_2(\Omega_t)} + \sum_{J_k} \|[E_\tau]\|_{L_2(J_k)}$; refuted under all
  standing assumptions by `oscillatory_counterexample_5_40` and
  `oscillatory_counterexample_theorems_1_and_2_table1`.
* In `arXiv:2508.13123` (v1), Section 6.2,
  $\|E - E_\tau\|_{L_2(\Omega_t)} \le \|R(E_\tau)\|_{L_2(\Omega_t)} / \gamma$ omits forward/adjoint
  discretization error; refuted under all standing assumptions by
  `coarse_adjoint_counterexample_theorem_3_table1`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_2508_13123

/-! ### 1. Oscillatory Immune Controls and Counterexamples to Section 6.1--6.2 -/

/-- Smooth oscillatory immune-response control $E_m(t) = 2 + \frac{1}{20}\cos(2\pi m t)$ taking
values in $[39/20, 41/20] \subset (1, 10)$. -/
def oscillatoryImmuneControl (m : ℕ) (t : ℝ) : ℝ :=
  2 + (1 / 20 : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * t)

theorem oscillatoryImmuneControl_def (m : ℕ) : oscillatoryImmuneControl m = fun t ↦
    2 + (1 / 20 : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * t) := by rfl

@[simp, grind =] theorem oscillatoryImmuneControl_apply (m : ℕ) (t : ℝ) :
    oscillatoryImmuneControl m t =
      2 + (1 / 20 : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * t) := by rfl

/-- Pointwise box bounds $39 / 20 \le E_m(t) \le 41 / 20$ for `oscillatoryImmuneControl`. -/
theorem oscillatoryImmuneControl_mem_Icc (m : ℕ) (t : ℝ) :
    oscillatoryImmuneControl m t ∈ Set.Icc (39 / 20 : ℝ) (41 / 20) := by
  rw [oscillatoryImmuneControl_apply]
  exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * (m : ℝ) * t)],
    by linarith [Real.cos_le_one (2 * Real.pi * (m : ℝ) * t)]⟩

/-- Exact classical derivative of `oscillatoryImmuneControl m` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_oscillatoryImmuneControl (m : ℕ) (t : ℝ) :
    HasDerivAt (oscillatoryImmuneControl m)
      (-(Real.pi * (m : ℝ) / 10) * Real.sin (2 * Real.pi * (m : ℝ) * t)) t := by
  let ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  rw [oscillatoryImmuneControl_def]
  exact ((hlin.cos.const_mul (1 / 20 : ℝ)).const_add 2).congr_deriv (by dsimp only [ω]; ring)

/-- Global continuity of `oscillatoryImmuneControl m`. -/
theorem continuous_oscillatoryImmuneControl (m : ℕ) : Continuous (oscillatoryImmuneControl m) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_oscillatoryImmuneControl m t).continuousAt

/-- Admissibility `oscillatoryImmuneControl m ∈ admissibleControlSet T` on every horizon $T$. -/
theorem oscillatoryImmuneControl_mem_admissibleControlSet (m : ℕ) (T : ℝ) :
    oscillatoryImmuneControl m ∈ admissibleControlSet T := by
  rw [mem_admissibleControlSet_iff]
  refine ⟨(continuous_oscillatoryImmuneControl m).continuousOn, fun t _ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := oscillatoryImmuneControl_mem_Icc m t; exact ⟨by linarith, by linarith⟩

/-- Continuous differentiability `ContDiffOn ℝ 1 (oscillatoryImmuneControl m) (Set.Icc 0 T)`. -/
theorem contDiffOn_oscillatoryImmuneControl (m : ℕ) {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ 1 (oscillatoryImmuneControl m) (Set.Icc 0 T) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
  refine ⟨fun t _ ↦ (hasDerivAt_oscillatoryImmuneControl m t).differentiableAt
    |>.differentiableWithinAt, ?_⟩
  have hcont : Continuous
      (fun t : ℝ ↦ -(Real.pi * (m : ℝ) / 10) * Real.sin (2 * Real.pi * (m : ℝ) * t)) := by
    fun_prop
  exact hcont.continuousOn.congr fun t ht ↦
    (hasDerivAt_oscillatoryImmuneControl m t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hT t ht)

private lemma integral_oscillatoryImmuneControl_sub_two_sq {m : ℕ} (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, (oscillatoryImmuneControl m t - 2) ^ 2) = 1 / 800 := by
  have h := (TimePartition.oscillatory_cos_orthogonal_and_l2_sq 1 zero_lt_one m hm 2 (1 / 20)).2
  rw [intervalIntegral.integral_congr fun t _ ↦ show (oscillatoryImmuneControl m t - 2) ^ 2 =
    (2 + (1 / 20 : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * t / 1) - 2) ^ 2 by
      rw [oscillatoryImmuneControl_apply, div_one], h]; norm_num

private lemma discreteMeshIndicator_eq_const {T : ℝ} (P : TimePartition T) {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) {c : ℝ} (hc : ∀ k : Fin P.N, P.cellValue v k = c) :
    P.discreteMeshIndicator v = P.discreteMeshIndicator (fun _ ↦ c) := by
  rw [P.discreteMeshIndicator_def, P.discreteMeshIndicator_def,
    P.jumpL2Sum_eq_zero_of_all_cellValue_eq hc, P.jumpL2Sum_const,
    P.integral_meshStepFun_mul_sq_of_isPiecewiseConstOn hv,
    P.integral_meshStepFun_mul_sq_of_isPiecewiseConstOn (P.isPiecewiseConstOn_const c)]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k, P.cellValue_const]

/-- Counterexample to the broken-$P^0$ jump bound on $\|\tau E\|_{H^1(\Omega_t)}$ and cell-average
interpolation error: for every $C_I > 0$ (including $C_I = 1$ and $C_I = 1 / \pi$), there exists
$m \ge 1$ such that on the uniform $m$-cell partition $Q_m$ of $[0, 1]$, $E_m \in M_E \cap
C^1([0, 1])$ and $E_\tau^I = Q_m.\mathrm{cellAverageInterp}\,E_m \in V_\tau^E$ have zero interior
jumps and $C_I \cdot Q_m.\mathrm{discreteMeshIndicator}\,E_\tau^I$ strictly smaller than
$\|E_m - E_\tau^I\|_{L^2(0, 1)}$, $\|\tau E_m'\|_{L^2(0, 1)}$, and
$\|\tau E_m\|_{H^1(\Omega_t)}$. -/
theorem oscillatory_counterexample_5_40 :
    ∀ C_I : ℝ, 0 < C_I → ∃ (m : ℕ) (hm : 0 < m),
      let Q_m := TimePartition.uniformTimePartition 1 zero_lt_one m hm
      let E_m := oscillatoryImmuneControl m; let EI_m := Q_m.cellAverageInterp E_m
      E_m ∈ admissibleControlSet 1 ∧ ContDiffOn ℝ 1 E_m (Set.Icc 0 1) ∧
        EI_m ∈ Q_m.piecewiseConstSpace ∧ Q_m.jumpL2Sum EI_m = 0 ∧
        Q_m.discreteMeshIndicator EI_m = 2 / (m : ℝ) ∧
        C_I * Q_m.discreteMeshIndicator EI_m < intervalL2Norm 1 (fun t ↦ E_m t - EI_m t) ∧
        C_I * Q_m.discreteMeshIndicator EI_m <
          Real.sqrt (∫ t in (0 : ℝ)..1, (Q_m.meshStepFun t * deriv E_m t) ^ 2) ∧
        C_I * Q_m.discreteMeshIndicator EI_m <
          Real.sqrt (∫ t in (0 : ℝ)..1,
            ((Q_m.meshStepFun t * E_m t) ^ 2 + (Q_m.meshStepFun t * deriv E_m t) ^ 2)) := by
  intro C_I hCI
  let err := Real.sqrt (1 / 800 : ℝ)
  have herr_pos : 0 < err := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * C_I / err)
  have hm_pos : 0 < m := Nat.cast_pos.mp ((div_pos (by linarith) herr_pos).trans hm_gt)
  refine ⟨m, hm_pos, ?_⟩; intro Q_m E_m EI_m
  have hCD : ContDiffOn ℝ 1 E_m (Set.Icc 0 1) := contDiffOn_oscillatoryImmuneControl m zero_lt_one
  have hEI_cell : ∀ k : Fin Q_m.N, Q_m.cellValue EI_m k = 2 := fun k ↦ by
    have hcongr : EI_m = Q_m.cellAverageInterp
        (fun t ↦ 2 + (1 / 20 : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * t / 1)) := by
      dsimp only [EI_m, E_m]; congr 1; ext t; rw [oscillatoryImmuneControl_apply, div_one]
    rw [hcongr]
    exact TimePartition.cellValue_cellAverageInterp_oscillatory_cos 1 zero_lt_one m hm_pos 2
      (1 / 20) k
  have hind_m : Q_m.discreteMeshIndicator EI_m = 2 / (m : ℝ) := by
    rw [discreteMeshIndicator_eq_const Q_m (Q_m.isPiecewiseConstOn_cellAverageInterp E_m) hEI_cell]
    dsimp only [Q_m]; rw [TimePartition.discreteMeshIndicator_const_uniform]; norm_num; ring
  have herr_int : Real.sqrt (∫ t in (0 : ℝ)..1, (E_m t - EI_m t) ^ 2) = err := by
    have hae : (fun t ↦ (E_m t - EI_m t) ^ 2) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)]
        fun t ↦ (E_m t - 2) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      obtain ⟨k, hk⟩ := Q_m.exists_mem_cell_of_mem_Ioc
        (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
      dsimp only [EI_m]
      rw [(Q_m.isPiecewiseConstOn_cellAverageInterp E_m).apply_eq_cellValue_of_mem_cell hk,
        hEI_cell k]
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
      integral_oscillatoryImmuneControl_sub_two_sq hm_pos]
  have hlt_err : C_I * Q_m.discreteMeshIndicator EI_m < err := by
    rw [hind_m, show C_I * (2 / (m : ℝ)) = (2 * C_I) / (m : ℝ) by ring,
      div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
    linarith [(div_lt_iff₀ herr_pos).mp hm_gt]
  have hpi1 : 1 / Real.pi ≤ 1 :=
    (div_le_one (by linarith [Real.pi_gt_three] : (0 : ℝ) < Real.pi)).mpr
      (by linarith [Real.pi_gt_three])
  have hw1 : err ≤ Real.sqrt (∫ t in (0 : ℝ)..1, (Q_m.meshStepFun t * deriv E_m t) ^ 2) :=
    (herr_int.symm.trans_le
      (Q_m.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hCD)).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hpi1)
  have hw2 : err ≤ Real.sqrt (∫ t in (0 : ℝ)..1,
      ((Q_m.meshStepFun t * E_m t) ^ 2 + (Q_m.meshStepFun t * deriv E_m t) ^ 2)) :=
    (herr_int.symm.trans_le
      (Q_m.sqrt_integral_sub_cellAverageInterp_sq_le_weighted_h1_of_contDiffOn hCD)).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hpi1)
  exact ⟨oscillatoryImmuneControl_mem_admissibleControlSet m 1, hCD,
    (Q_m.mem_piecewiseConstSpace_iff).mpr (Q_m.isPiecewiseConstOn_cellAverageInterp E_m),
    Q_m.jumpL2Sum_eq_zero_of_all_cellValue_eq hEI_cell, hind_m,
    by rwa [intervalL2Norm_def, herr_int], hlt_err.trans_le hw1, hlt_err.trans_le hw2⟩

private lemma integral_sq_pos_of_ne_on_Icc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (hne : g t₀ ≠ 0) :
    0 < ∫ t in (0 : ℝ)..T, (g t) ^ 2 := by
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _) fun h0 ↦
    hne (sq_eq_zero_iff.mp ?_)
  rw [eq_comm, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc] at h0
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hg.pow 2).integrableOn_Icc).mp h0
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae (hg.pow 2) continuousOn_const ht₀

private lemma intervalL2Norm_sub_self_le (T : ℝ) (f : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    intervalL2Norm T (fun t ↦ f t - f t) ≤ c := by
  rw [show (fun t ↦ f t - f t) = 0 from funext fun _ ↦ sub_self _, intervalL2Norm_zero]; exact hc

private lemma forward_obs_admissible {T : ℝ} (hT : 0 ≤ T) {d E : ℝ → ℝ}
    (hd : IsAdmissibleDeathRate T d) (hE : E ∈ admissibleControlSet T) :
    let u := forwardTrajectory table1Rates d E paperInitState T
    IsAdmissibleObservation T (fun t ↦ u t 0 + u t 1) ∧
      IsAdmissibleObservation T (fun t ↦ u t 2) ∧
      ∀ c : ℝ, 0 ≤ c → IsAdmissibleObservation T (fun t ↦ u t 2 + c) := by
  intro u
  have hu₀ : IsAdmissibleInitState paperInitState := isAdmissibleInitState_paperInitState
  have hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t :=
    fun _ ht ↦ (pos_of_mem_admissibleControlSet hE ht).le
  have hu_c : ContinuousOn u (Set.Icc 0 T) :=
    continuousOn_forwardTrajectory table1Rates d E paperInitState T
  have hu2_c := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hu_c
  have hu2_pos : ∀ t ∈ Set.Icc 0 T, 0 < u t 2 :=
    fun _ ht ↦ forwardTrajectory_two_pos table1Rates hT hd hE.1 hE_nn hu₀ ht
  exact ⟨(isAdmissibleObservation_iff T _).mpr
      ⟨((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hu_c).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hu_c),
        fun _ ht ↦ forwardTrajectory_tcell_sum_pos table1Rates hT hd hE.1 hE_nn hu₀ ht⟩,
    (isAdmissibleObservation_iff T _).mpr ⟨hu2_c, hu2_pos⟩,
    fun c hc ↦ (isAdmissibleObservation_iff T _).mpr
      ⟨hu2_c.add continuousOn_const, fun t ht ↦ add_pos_of_pos_of_nonneg (hu2_pos t ht) hc⟩⟩

private lemma tikhonovFunctional_congr_on_Icc {P : HIVRates} [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (γ : ℝ)
    (hE₁ : E₁ ∈ admissibleControlSet T) (hE₂ : E₂ ∈ admissibleControlSet T)
    (hEq : ∀ t ∈ Set.Icc 0 T, E₁ t = E₂ t) :
    tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ =
      tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ := by
  have hu₁ := isForwardSolution_forwardTrajectory P hT hd hE₁.1
    (fun _ ht ↦ (pos_of_mem_admissibleControlSet hE₁ ht).le) hu₀
  have hu₁_as_E₂ : IsForwardSolution P d E₂ u₀ T (forwardTrajectory P d E₁ u₀ T) := by
    rw [isForwardSolution_iff] at hu₁ ⊢; refine ⟨hu₁.1, fun t ht ↦ ?_⟩
    have hv : hivVectorField P d E₁ t (forwardTrajectory P d E₁ u₀ T t) =
        hivVectorField P d E₂ t (forwardTrajectory P d E₁ u₀ T t) := by
      rw [hivVectorField_def, hivVectorField_def, hEq t ht]
    rw [← hv]; exact hu₁.2 t ht
  have hu_eq := eq_forwardTrajectory_of_isForwardSolution hd.1 hE₂.1 hu₁_as_E₂
  rw [tikhonovFunctional_def, tikhonovFunctional_def, dataMisfitFunctional_def,
    dataMisfitFunctional_def, stateDataMisfit_def, stateDataMisfit_def]
  congr 1
  · congr 1 <;> refine congrArg (_ * ·) (intervalIntegral.integral_congr fun t ht ↦ ?_) <;>
      rw [hu_eq t (Set.uIcc_of_le hT ▸ ht)]
  · exact congrArg (_ * ·) (intervalIntegral.integral_congr fun t ht ↦ by
      rw [hEq t (Set.uIcc_of_le hT ▸ ht)])

private lemma misfit_and_tikhonov_grad_bounds {P : HIVRates} [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d g₁ g₂ z₁ z₂ E₀ ERef : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (γ : ℝ)
    (hERef : ∀ t ∈ Set.Icc 0 T, ERef t ∈ Set.Icc (1 : ℝ) 10) :
    (∀ E ∈ supNeighborhood T 1 ERef,
      intervalL2Norm T (misfitGradient P d g₁ g₂ z₁ z₂ u₀ T E) ≤
        misfitGradBoundConst P d g₁ g₂ z₁ z₂ u₀ T) ∧
    (∀ E₁ ∈ supNeighborhood T 1 ERef, ∀ E₂ ∈ supNeighborhood T 1 ERef,
      intervalL2Norm T (fun t ↦ tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ t -
        tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t) ≤
        tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ *
          intervalL2Norm T (fun t ↦ E₁ t - E₂ t)) :=
  ⟨fun E hE ↦ intervalL2Norm_def T _ ▸
    l2_norm_misfitGradient_le P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hERef hE,
   fun E₁ hE₁ E₂ hE₂ ↦ by
    rw [intervalL2Norm_def, intervalL2Norm_def]
    exact l2_norm_tikhonovGradient_sub_le P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ γ hERef hE₁ hE₂⟩

/-- Standing-assumption clinical counterexample on `table1Rates`, `table1DeathRate`, and
`paperInitState` over $[0, 1]$: for $E^* = \mathrm{oscillatoryImmuneControl}\,1 \in M_E \cap
C^1([0, 1])$, $E_0 = E^*$, noiseless observations $g_1, g_2$, and $\gamma = (\sigma_1 +
\sigma_2)^{2\mu} > 0$, $E^*$ is the unique continuous global minimizer of `tikhonovFunctional`
($J(E^*) = 0$), while for $E_\tau \equiv 2 \in M_E \cap V_1(E^*)$ and every $C_I, D > 0$ there
exists $N \ge 1$ such that both the functional and control jump bounds fail on $Q_N$. -/
theorem oscillatory_counterexample_theorems_1_and_2_table1 :
    let d : ℝ → ℝ := fun _ ↦ table1DeathRate; let z : ℝ → ℝ := fun _ ↦ 1 / 2
    let σ₁ : ℝ := 1 / 4; let σ₂ : ℝ := 1 / 4; let μ : ℝ := 1 / 8; let γ : ℝ := (σ₁ + σ₂) ^ (2 * μ)
    let EStar : ℝ → ℝ := oscillatoryImmuneControl 1; let E₀ : ℝ → ℝ := EStar
    let uStar : ℝ → StateVec := forwardTrajectory table1Rates d EStar paperInitState 1
    let g₁ : ℝ → ℝ := fun t ↦ uStar t 0 + uStar t 1; let g₂ : ℝ → ℝ := fun t ↦ uStar t 2
    let J : (ℝ → ℝ) → ℝ := tikhonovFunctional table1Rates d g₁ g₂ z z E₀ paperInitState 1 γ
    let G_exact : (ℝ → ℝ) → ℝ → ℝ := tikhonovGradient table1Rates d g₁ g₂ z z E₀ paperInitState 1 γ
    let D_lip : ℝ := tikhonovGradLipConst table1Rates d g₁ g₂ z z paperInitState 1 γ
    let E_τ : ℝ → ℝ := fun _ ↦ 2
    IsAdmissibleDeathRate 1 d ∧ IsAdmissibleInitState paperInitState ∧
      IsStrictSmoothingWeight 1 z ∧ σ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      μ ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ 0 < γ ∧ EStar ∈ admissibleControlSet 1 ∧
      ContDiffOn ℝ 1 EStar (Set.Icc 0 1) ∧ IsAdmissibleObservation 1 g₁ ∧
      IsAdmissibleObservation 1 g₂ ∧
      intervalL2Norm 1 (fun t ↦ g₁ t - (uStar t 0 + uStar t 1)) ≤ σ₁ ∧
      intervalL2Norm 1 (fun t ↦ g₂ t - uStar t 2) ≤ σ₂ ∧
      intervalL2Norm 1 (fun t ↦ E₀ t - EStar t) ≤ (σ₁ + σ₂) ^ (3 * μ) / 3 ∧
      (∀ E ∈ supNeighborhood 1 1 EStar,
        intervalL2Norm 1 (misfitGradient table1Rates d g₁ g₂ z z paperInitState 1 E) ≤
          misfitGradBoundConst table1Rates d g₁ g₂ z z paperInitState 1) ∧
      (∀ E₁ ∈ supNeighborhood 1 1 EStar, ∀ E₂ ∈ supNeighborhood 1 1 EStar,
        intervalL2Norm 1 (fun t ↦ G_exact E₁ t - G_exact E₂ t) ≤
          D_lip * intervalL2Norm 1 (fun t ↦ E₁ t - E₂ t)) ∧
      0 < D_lip ∧ J EStar = 0 ∧ IsMinOn J Set.univ EStar ∧
      (∀ E : ℝ → ℝ, ContinuousOn E (Set.Icc 0 1) → IsMinOn J (admissibleControlSet 1) E →
        ∀ t ∈ Set.Icc 0 1, E t = EStar t) ∧
      E_τ ∈ admissibleControlSet 1 ∧ E_τ ∈ supNeighborhood 1 1 EStar ∧
      intervalL2Norm 1 (fun _ ↦ J EStar - J E_τ) = |J EStar - J E_τ| ∧
      (∀ C_I D : ℝ, 0 < C_I → 0 < D → ∃ (N : ℕ) (hN : 0 < N),
        let Q_N := TimePartition.uniformTimePartition 1 zero_lt_one N hN
        E_τ ∈ Q_N.piecewiseConstSpace ∧
          C_I * intervalL2Norm 1 (G_exact E_τ) * Q_N.discreteMeshIndicator E_τ <
            |J EStar - J E_τ| ∧
          (D / γ) * C_I * Q_N.discreteMeshIndicator E_τ <
            intervalL2Norm 1 (fun t ↦ EStar t - E_τ t)) := by
  intro d z σ₁ σ₂ μ γ EStar E₀ uStar g₁ g₂ J G_exact D_lip E_τ
  have hd : IsAdmissibleDeathRate 1 d := isAdmissibleDeathRate_const 1 table1DeathRate_pos
  have hu₀ : IsAdmissibleInitState paperInitState := isAdmissibleInitState_paperInitState
  have hz : IsStrictSmoothingWeight 1 z := isStrictSmoothingWeight_const 1 (by norm_num)
  have hz_c : ContinuousOn z (Set.Icc 0 1) := ((isStrictSmoothingWeight_iff 1 z).mp hz).1
  have hz_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ z t :=
    fun t ht ↦ (((isStrictSmoothingWeight_iff 1 z).mp hz).2 t ht).1.le
  have hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [σ₁], by norm_num [σ₁]⟩
  have hs_pos : (0 : ℝ) < σ₁ + σ₂ := by dsimp only [σ₁, σ₂]; norm_num
  have hγ : 0 < γ := Real.rpow_pos_of_pos hs_pos (2 * μ)
  have hEStar_adm : EStar ∈ admissibleControlSet 1 :=
    oscillatoryImmuneControl_mem_admissibleControlSet 1 1
  obtain ⟨hg₁, hg₂, _⟩ := forward_obs_admissible zero_le_one hd hEStar_adm
  have hJ_zero : J EStar = 0 := tikhonovFunctional_eq_zero_of_exact table1Rates d z z
    paperInitState zero_le_one γ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hJ_uniq : ∀ E : ℝ → ℝ, ContinuousOn E (Set.Icc 0 1) →
      IsMinOn J (admissibleControlSet 1) E → ∀ t ∈ Set.Icc 0 1, E t = EStar t := by
    intro E hE_c hmin t ht
    have hle : J E ≤ 0 := hJ_zero ▸ isMinOn_iff.mp hmin EStar hEStar_adm
    have hmis_nn := dataMisfitFunctional_nonneg table1Rates d g₁ g₂ paperInitState zero_le_one
      hz_nn hz_nn E
    dsimp only [J, E₀] at hle; rw [tikhonovFunctional_def] at hle; by_contra hne
    nlinarith [mul_pos (half_pos hγ) (integral_sq_pos_of_ne_on_Icc (g := fun s ↦ E s - EStar s)
      zero_lt_one (hE_c.sub hEStar_adm.1) ht (sub_ne_zero.mpr hne))]
  have hE_τ_nbhd : E_τ ∈ supNeighborhood 1 1 EStar := by
    rw [mem_supNeighborhood_iff]; refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := oscillatoryImmuneControl_mem_Icc 1 t
    dsimp only [E_τ, EStar]; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  have hJ_τ_pos : 0 < |J EStar - J E_τ| := by
    have hmis_nn := dataMisfitFunctional_nonneg table1Rates d g₁ g₂ paperInitState zero_le_one
      hz_nn hz_nn E_τ
    have hint_τ : (∫ t in (0 : ℝ)..1, (E_τ t - E₀ t) ^ 2) = 1 / 800 := by
      rw [show (fun t ↦ (E_τ t - E₀ t) ^ 2) = fun t ↦ (oscillatoryImmuneControl 1 t - 2) ^ 2 by
        ext; dsimp [E_τ, E₀, EStar]; ring, integral_oscillatoryImmuneControl_sub_two_sq zero_lt_one]
    have hJ_τ_gt : 0 < J E_τ := by dsimp only [J]; rw [tikhonovFunctional_def, hint_τ]; nlinarith
    rw [hJ_zero, zero_sub, abs_neg, abs_of_pos hJ_τ_gt]; exact hJ_τ_gt
  have herr_pos : 0 < intervalL2Norm 1 (fun t ↦ EStar t - E_τ t) := by
    rw [intervalL2Norm_def, integral_oscillatoryImmuneControl_sub_two_sq zero_lt_one]
    exact Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hb_mis, hb_lip⟩ := misfit_and_tikhonov_grad_bounds (P := table1Rates) (E₀ := E₀)
    zero_le_one hd hg₁ hg₂ hz_c hz_c hu₀ γ hEStar_adm.2
  refine ⟨hd, hu₀, hz, hσ₁, hσ₁, ⟨by norm_num [μ], by norm_num [μ]⟩, hγ, hEStar_adm,
    contDiffOn_oscillatoryImmuneControl 1 zero_lt_one, hg₁, hg₂,
    intervalL2Norm_sub_self_le 1 g₁ hσ₁.1.le, intervalL2Norm_sub_self_le 1 g₂ hσ₁.1.le,
    intervalL2Norm_sub_self_le 1 EStar (div_nonneg (Real.rpow_pos_of_pos hs_pos (3 * μ)).le
      (by norm_num)),
    hb_mis, hb_lip, tikhonovGradLipConst_pos table1Rates d g₁ g₂ z z paperInitState 1 γ, hJ_zero,
    fun E _ ↦ hJ_zero ▸ tikhonovFunctional_nonneg table1Rates d g₁ g₂ E₀ paperInitState
      zero_le_one hγ.le hz_nn hz_nn E,
    hJ_uniq, const_mem_admissibleControlSet 1 (by norm_num), hE_τ_nbhd,
    by rw [intervalL2Norm_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      Real.sqrt_sq_eq_abs],
    fun C_I D hCI hD ↦ ?_⟩
  let B₁ := 2 * C_I * intervalL2Norm 1 (G_exact E_τ) / |J EStar - J E_τ|
  let B₂ := 2 * (D / γ) * C_I / intervalL2Norm 1 (fun t ↦ EStar t - E_τ t)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max B₁ B₂)
  have hB₂_pos : 0 < B₂ := div_pos (mul_pos (mul_pos (by norm_num) (div_pos hD hγ)) hCI) herr_pos
  have hN_pos : 0 < N := Nat.cast_pos.mp ((hB₂_pos.trans_le (le_max_right B₁ B₂)).trans hN_gt)
  refine ⟨N, hN_pos, ?_⟩; intro Q_N
  have hind : Q_N.discreteMeshIndicator E_τ = 2 / (N : ℝ) := by
    dsimp only [Q_N, E_τ]
    rw [TimePartition.discreteMeshIndicator_const_uniform 1 zero_lt_one N hN_pos 2]; norm_num; ring
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  refine ⟨(Q_N.mem_piecewiseConstSpace_iff).mpr (Q_N.isPiecewiseConstOn_const 2), ?_, ?_⟩
  · rw [hind, show C_I * intervalL2Norm 1 (G_exact E_τ) * (2 / (N : ℝ)) =
        (2 * C_I * intervalL2Norm 1 (G_exact E_τ)) / (N : ℝ) by ring, div_lt_iff₀ hN_real]
    linarith [(div_lt_iff₀ hJ_τ_pos).mp ((le_max_left B₁ B₂).trans_lt hN_gt)]
  · rw [hind, show (D / γ) * C_I * (2 / (N : ℝ)) = (2 * (D / γ) * C_I) / (N : ℝ) by ring,
      div_lt_iff₀ hN_real]
    linarith [(div_lt_iff₀ herr_pos).mp ((le_max_right B₁ B₂).trans_lt hN_gt)]

/-! ### 2. Coarse Adjoint Terminal-Pinning Counterexample to Section 6.2 -/

/-- Standing-assumption clinical counterexample on `table1Rates`, `table1DeathRate`, and
`paperInitState` over $[0, 1]$ refuting the pure discrete control-residual error bound: for
$E^* = E_0 \equiv 2$, bounded-noise observations $g_1 = u_1(E^*) + u_2(E^*)$ and $g_2 = u_3(E^*) +
1/4$ with $\sigma_1 = \sigma_2 = 1/2$, $\mu = 1/8$, and $\gamma = 1$, terminal pinning
$\lambda_\tau(1) = 0$ on the 1-cell mesh $Q_1$ forces $\|R(E_\tau)\|_{L^2(0, 1)} / \gamma = 0$ at
$E_\tau \equiv 2$ for all $(u_\tau, \lambda_\tau) \in V_\tau^u \times V_\tau^\lambda$, whereas
$\|J'(E_\tau)\|_{L^2(0, 1)} > 0$, $E_\tau$ is strictly suboptimal, and $\|R(E_\tau)\|_{L^2} / \gamma
< \|E - E_\tau\|_{L^2}$ across a non-empty sublevel set containing all global minimizers of $J$. -/
theorem coarse_adjoint_counterexample_theorem_3_table1 :
    let d : ℝ → ℝ := fun _ ↦ table1DeathRate; let z : ℝ → ℝ := fun _ ↦ 1 / 2
    let σ₁ : ℝ := 1 / 2; let σ₂ : ℝ := 1 / 2; let μ : ℝ := 1 / 8; let γ : ℝ := (σ₁ + σ₂) ^ (2 * μ)
    let EStar : ℝ → ℝ := fun _ ↦ 2; let E₀ : ℝ → ℝ := fun _ ↦ 2
    let uStar : ℝ → StateVec := forwardTrajectory table1Rates d EStar paperInitState 1
    let g₁Star : ℝ → ℝ := fun t ↦ uStar t 0 + uStar t 1; let g₂Star : ℝ → ℝ := fun t ↦ uStar t 2
    let g₁ : ℝ → ℝ := g₁Star; let g₂ : ℝ → ℝ := fun t ↦ g₂Star t + 1 / 4
    let J : (ℝ → ℝ) → ℝ := tikhonovFunctional table1Rates d g₁ g₂ z z E₀ paperInitState 1 γ
    let G_exact : (ℝ → ℝ) → ℝ → ℝ := tikhonovGradient table1Rates d g₁ g₂ z z E₀ paperInitState 1 γ
    let Q := TimePartition.uniformTimePartition 1 zero_lt_one 1 zero_lt_one
    let E_τ : ℝ → ℝ := fun _ ↦ 2
    IsAdmissibleDeathRate 1 d ∧ IsAdmissibleInitState paperInitState ∧
      IsStrictSmoothingWeight 1 z ∧ σ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      μ ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ γ = 1 ∧ 0 < γ ∧
      EStar ∈ admissibleControlSet 1 ∧ E₀ ∈ admissibleControlSet 1 ∧
      IsAdmissibleObservation 1 g₁ ∧ IsAdmissibleObservation 1 g₂ ∧
      intervalL2Norm 1 (fun t ↦ g₁ t - g₁Star t) ≤ σ₁ ∧
      intervalL2Norm 1 (fun t ↦ g₂ t - g₂Star t) ≤ σ₂ ∧
      intervalL2Norm 1 (fun t ↦ E₀ t - EStar t) ≤ (σ₁ + σ₂) ^ (3 * μ) / 3 ∧
      (∀ E ∈ supNeighborhood 1 1 EStar,
        intervalL2Norm 1 (misfitGradient table1Rates d g₁ g₂ z z paperInitState 1 E) ≤
          misfitGradBoundConst table1Rates d g₁ g₂ z z paperInitState 1) ∧
      (∀ E₁ ∈ supNeighborhood 1 1 EStar, ∀ E₂ ∈ supNeighborhood 1 1 EStar,
        intervalL2Norm 1 (fun t ↦ G_exact E₁ t - G_exact E₂ t) ≤
          tikhonovGradLipConst table1Rates d g₁ g₂ z z paperInitState 1 γ *
            intervalL2Norm 1 (fun t ↦ E₁ t - E₂ t)) ∧
      E_τ ∈ Q.piecewiseConstSpace ∧ E_τ ∈ admissibleControlSet 1 ∧
      E_τ ∈ supNeighborhood 1 1 EStar ∧
      (∀ u_τ ∈ Q.stateVecFEMSet paperInitState, ∀ lam_τ ∈ Q.adjointVecFEMSpace,
        intervalL2Norm 1 (discreteControlResidual d E₀ γ lam_τ u_τ E_τ) / γ = 0) ∧
      0 < intervalL2Norm 1 (G_exact E_τ) ∧ ¬ IsMinOn J (admissibleControlSet 1) E_τ ∧
      (∃ E₁ ∈ admissibleControlSet 1, J E₁ < J E_τ ∧
        (∀ E ∈ admissibleControlSet 1, J E ≤ J E₁ →
          ∀ u_τ ∈ Q.stateVecFEMSet paperInitState, ∀ lam_τ ∈ Q.adjointVecFEMSpace,
            intervalL2Norm 1 (discreteControlResidual d E₀ γ lam_τ u_τ E_τ) / γ <
              intervalL2Norm 1 (fun t ↦ E t - E_τ t)) ∧
        (∀ E ∈ admissibleControlSet 1, IsMinOn J (admissibleControlSet 1) E →
          ∀ u_τ ∈ Q.stateVecFEMSet paperInitState, ∀ lam_τ ∈ Q.adjointVecFEMSpace,
            intervalL2Norm 1 (discreteControlResidual d E₀ γ lam_τ u_τ E_τ) / γ <
              intervalL2Norm 1 (fun t ↦ E t - E_τ t))) := by
  intro d z σ₁ σ₂ μ γ EStar E₀ uStar g₁Star g₂Star g₁ g₂ J G_exact Q E_τ
  have hd : IsAdmissibleDeathRate 1 d := isAdmissibleDeathRate_const 1 table1DeathRate_pos
  have hu₀ : IsAdmissibleInitState paperInitState := isAdmissibleInitState_paperInitState
  have hz : IsStrictSmoothingWeight 1 z := isStrictSmoothingWeight_const 1 (by norm_num)
  have hz_c : ContinuousOn z (Set.Icc 0 1) := ((isStrictSmoothingWeight_iff 1 z).mp hz).1
  have hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [σ₁], by norm_num [σ₁]⟩
  have hs_pos : (0 : ℝ) < σ₁ + σ₂ := by dsimp only [σ₁, σ₂]; norm_num
  have hγ_eq : γ = 1 := by
    dsimp only [γ, σ₁, σ₂]; rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.one_rpow]
  have hEStar : EStar ∈ admissibleControlSet 1 := const_mem_admissibleControlSet 1 (by norm_num)
  have hE_τ_adm : E_τ ∈ admissibleControlSet 1 := const_mem_admissibleControlSet 1 (by norm_num)
  have hE_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ EStar t := fun _ _ ↦ by norm_num [EStar]
  obtain ⟨hg₁, _, hg₂_add⟩ := forward_obs_admissible zero_le_one hd hEStar
  have hg₂ : IsAdmissibleObservation 1 g₂ := hg₂_add (1 / 4) (by norm_num)
  have hu01 : ∀ t ∈ Set.Icc 0 1, 0 < uStar t 0 + uStar t 1 :=
    ((isAdmissibleObservation_iff 1 g₁).mp hg₁).2
  have hu2 : ∀ t ∈ Set.Icc 0 1, 0 < uStar t 2 := fun _ ht ↦
    forwardTrajectory_two_pos table1Rates zero_le_one hd hEStar.1 hE_nn hu₀ ht
  have hnoise₂ : intervalL2Norm 1 (fun t ↦ g₂ t - g₂Star t) ≤ σ₂ := by
    rw [intervalL2Norm_def, show (fun t ↦ (g₂ t - g₂Star t) ^ 2) = fun _ ↦ (1 / 4 : ℝ) ^ 2 by
      ext; dsimp [g₂]; ring, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      Real.sqrt_sq (by norm_num)]; norm_num [σ₂]
  have hres_zero : ∀ u_τ ∈ Q.stateVecFEMSet paperInitState, ∀ lam_τ ∈ Q.adjointVecFEMSpace,
      intervalL2Norm 1 (discreteControlResidual d E₀ γ lam_τ u_τ E_τ) / γ = 0 := by
    intro u_τ _ lam_τ hlam_τ; rw [Q.mem_adjointVecFEMSpace_iff] at hlam_τ
    have hae : (fun t ↦ (discreteControlResidual d E₀ γ lam_τ u_τ E_τ t) ^ 2)
        =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      obtain ⟨k, hk⟩ := Q.exists_mem_cell_of_mem_Ioc
        (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
      have hQN : Q.N = 1 := TimePartition.uniformTimePartition_N 1 zero_lt_one 1 zero_lt_one
      have hn1 : Q.nodes k.succ = 1 := (congrArg Q.nodes (Fin.ext
        (by have := k.2; simp only [Fin.val_succ, Fin.val_last]; omega) :
          k.succ = Fin.last Q.N)).trans Q.nodes_last
      have hlam0 : lam_τ t 1 = 0 := by
        rw [(hlam_τ.1 1).apply_eq_cellValue_of_mem_cell hk, Q.cellValue_def, hn1, hlam_τ.2]; rfl
      rw [discreteControlResidual_apply, hlam0]; dsimp only [E_τ, E₀]; ring
    rw [intervalL2Norm_def, intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
      intervalIntegral.integral_zero, Real.sqrt_zero, zero_div]
  let lam := adjointTrajectory table1Rates d E_τ g₁ g₂ z z uStar 1
  have hlam_sol : IsAdjointSolution table1Rates d E_τ g₁ g₂ z z uStar 1 lam :=
    isAdjointSolution_adjointTrajectory table1Rates zero_le_one hd.1 hE_τ_adm.1 hg₁ hg₂ hz_c hz_c
      (continuousOn_forwardTrajectory table1Rates d EStar paperInitState 1) hu01 hu2
  have hex_G : ∃ t₀ ∈ Set.Icc 0 1, G_exact E_τ t₀ ≠ 0 := by
    by_contra! hall
    have hlam_1 : ∀ t ∈ Set.Ioc 0 1, lam t 1 = 0 := fun t ht ↦ by
      have h0 := hall t ⟨ht.1.le, ht.2⟩; dsimp only [G_exact] at h0
      rw [tikhonovGradient_eq] at h0; dsimp only [E_τ, E₀, d] at h0
      rw [sub_self, mul_zero, zero_add] at h0
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
        (forwardTrajectory_one_pos table1Rates hd hEStar.1 hE_nn hu₀ ht).ne')).resolve_left
        table1DeathRate_pos.ne')
    have hlam_2 : ∀ r ∈ Set.Ioc 0 1, lam r 2 = 0 := fun r hr ↦ by
      rcases lt_or_eq_of_le hr.2 with hlt | rfl
      · have hev : (fun s ↦ lam s 1) =ᶠ[𝓝 r] (fun _ ↦ (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hlt) fun s hs ↦ hlam_1 s ⟨hs.1, hs.2.le⟩
        have heq := ((hlam_sol.hasDerivWithinAt_coord 1 ⟨hr.1.le, hr.2⟩).hasDerivAt
          (Icc_mem_nhds hr.1 hlt)).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev)
        rw [hivAdjointVectorField_one] at heq; dsimp only [g₁, g₁Star] at heq
        simp only [hlam_1 r hr, sub_self, mul_zero, zero_mul, add_zero] at heq
        exact neg_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right
          (IsPhysiologicalRates.ρ_pos (P := table1Rates)).ne')
      · rw [((isAdjointSolution_iff _ _ _ _ _ _ _ _ _ _).mp hlam_sol).1]; rfl
    have hlamT0 : lam 1 = 0 := ((isAdjointSolution_iff _ _ _ _ _ _ _ _ _ _).mp hlam_sol).1
    have hevT : (fun r ↦ lam r 2) =ᶠ[𝓝[Set.Icc 0 1] 1] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one))) fun r ⟨hI, h0⟩ ↦ hlam_2 r ⟨h0, hI.2⟩
    have hfT : hivAdjointVectorField table1Rates d E_τ g₁ g₂ z z uStar 1 (lam 1) 2 = 0 :=
      ((hlam_sol.hasDerivWithinAt_coord 2 ⟨zero_le_one, le_rfl⟩).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)).symm.trans
        (((hasDerivWithinAt_const 1 (Set.Icc 0 1) (0 : ℝ)).congr_of_eventuallyEq hevT
          (by simp [hlamT0])).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩))
    rw [hivAdjointVectorField_two, hlamT0] at hfT
    simp only [PiLp.zero_apply, zero_mul, mul_zero, sub_self, add_zero, zero_add] at hfT
    have hu1_2 : 0 < uStar 1 2 := hu2 1 ⟨zero_le_one, le_rfl⟩
    have hg2_gt : uStar 1 2 < g₂ 1 := by dsimp only [g₂, g₂Star]; linarith
    have hlt_log : log10 (uStar 1 2) < log10 (g₂ 1) :=
      strictMonoOn_log10 hu1_2 (hu1_2.trans hg2_gt) hg2_gt
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (one_div_pos.mpr (mul_pos hu1_2 (Real.log_pos (by norm_num)))) (sub_neg.mpr hlt_log))
      (by dsimp [z]; norm_num)).ne hfT
  obtain ⟨t₀, ht₀, hGt₀⟩ := hex_G
  have hG_cont : ContinuousOn (G_exact E_τ) (Set.Icc 0 1) :=
    continuousOn_tikhonovGradient table1Rates zero_le_one hd hg₁ hg₂ hz_c hz_c hEStar.1 hu₀ γ
      hE_τ_adm.1 hE_nn
  have hnot_min : ¬ IsMinOn J (admissibleControlSet 1) E_τ := fun hmin ↦
    hGt₀ (tikhonovGradient_eq_zero_of_interior_isMinOn table1Rates zero_lt_one hd hg₁ hg₂ hz_c
      hz_c hEStar.1 hu₀ γ hE_τ_adm.1 (fun _ _ ↦ ⟨by norm_num [E_τ], by norm_num [E_τ]⟩) hmin t₀ ht₀)
  obtain ⟨E₁, hE₁_adm, hJ_lt⟩ : ∃ E₁ ∈ admissibleControlSet 1, J E₁ < J E_τ := by
    have hnm := hnot_min; rw [isMinOn_iff] at hnm; push Not at hnm; exact hnm
  have hsublevel : ∀ E ∈ admissibleControlSet 1, J E ≤ J E₁ →
      ∀ u_τ ∈ Q.stateVecFEMSet paperInitState, ∀ lam_τ ∈ Q.adjointVecFEMSpace,
        intervalL2Norm 1 (discreteControlResidual d E₀ γ lam_τ u_τ E_τ) / γ <
          intervalL2Norm 1 (fun t ↦ E t - E_τ t) := by
    intro E hE hJE u_τ hu_τ lam_τ hlam_τ
    rw [hres_zero u_τ hu_τ lam_τ hlam_τ, intervalL2Norm_def]
    have hnot_eq : ¬ ∀ t ∈ Set.Icc 0 1, E t = E_τ t := fun hEq ↦ by
      have hJ_eq : J E = J E_τ :=
        tikhonovFunctional_congr_on_Icc zero_le_one hd hu₀ γ hE hE_τ_adm hEq
      linarith
    push Not at hnot_eq; obtain ⟨t₁, ht₁, hne₁⟩ := hnot_eq
    exact Real.sqrt_pos.mpr (integral_sq_pos_of_ne_on_Icc (g := fun s ↦ E s - E_τ s) zero_lt_one
      (hE.1.sub hE_τ_adm.1) ht₁ (sub_ne_zero.mpr hne₁))
  obtain ⟨hb_mis, hb_lip⟩ := misfit_and_tikhonov_grad_bounds (P := table1Rates) (E₀ := E₀)
    zero_le_one hd hg₁ hg₂ hz_c hz_c hu₀ γ hEStar.2
  have hG_pos : 0 < intervalL2Norm 1 (G_exact E_τ) := by
    rw [intervalL2Norm_def]
    exact Real.sqrt_pos.mpr (integral_sq_pos_of_ne_on_Icc zero_lt_one hG_cont ht₀ hGt₀)
  exact ⟨hd, hu₀, hz, hσ₁, hσ₁, ⟨by norm_num [μ], by norm_num [μ]⟩, hγ_eq, hγ_eq ▸ zero_lt_one,
    hEStar, hEStar, hg₁, hg₂, intervalL2Norm_sub_self_le 1 g₁Star hσ₁.1.le, hnoise₂,
    intervalL2Norm_sub_self_le 1 EStar
      (div_nonneg (Real.rpow_pos_of_pos hs_pos (3 * μ)).le (by norm_num)),
    hb_mis, hb_lip, (Q.mem_piecewiseConstSpace_iff).mpr (Q.isPiecewiseConstOn_const 2), hE_τ_adm,
    self_mem_supNeighborhood zero_lt_one hEStar.1, hres_zero, hG_pos, hnot_min,
    ⟨E₁, hE₁_adm, hJ_lt, hsublevel,
      fun E hE hmin ↦ hsublevel E hE (isMinOn_iff.mp hmin E₁ hE₁_adm)⟩⟩

/-! ### 3. Adaptive Mesh Re-Interpolation Invariance and Joint Clinical HIV-1 Pipeline -/

/-- Local midpoint mesh refinement preserves physiological CD4+ T-cell and viral-load bounds,
`IsAdmissibleObservation 363`, full CTL admissibility for Patients 1 and 4, and CTL box bounds plus
$L^2((0, 363])$ integrability for Patients 2 and 3. -/
theorem refineCells_preserves_clinical_ctl_regimes (Q : TimePartition 363)
    (M : Finset (Fin Q.N)) {g₁ g₂ : ℝ → ℝ} {B : ℝ}
    (hg₁_lo : ∀ s ∈ Set.Icc 0 363, 280000 ≤ g₁ s) (hg₂_lo : ∀ s ∈ Set.Icc 0 363, 1 ≤ g₂ s)
    (hg₂_hi : ∀ s ∈ Set.Icc 0 363, log10 (g₂ s) ≤ B) (hB : B ≤ 8) :
    let Q' := Q.refineCells M; let g₁' := Q'.reinterpolateNodal g₁
    let g₂' := Q'.reinterpolateNodal g₂
    (∀ t : ℝ, 280000 ≤ g₁' t ∧ 1 ≤ g₂' t ∧ log10 (g₂' t) ≤ B) ∧
      IsAdmissibleObservation 363 g₁' ∧ IsAdmissibleObservation 363 g₂' ∧
      (IsAdmissibleDeathRate 363 (ctlDeathRate patient1CTLParams g₂') ∧
        ctlInitControl patient1CTLParams g₂' ∈ admissibleControlSet 363) ∧
      (IsAdmissibleDeathRate 363 (ctlDeathRate patient4CTLParams g₂') ∧
        ctlInitControl patient4CTLParams g₂' ∈ admissibleControlSet 363) ∧
      (∀ t : ℝ, 26 / 100 ≤ ctlDeathRate patient2CTLParams g₂' t ∧
        ctlInitControl patient2CTLParams g₂' t ∈ Set.Icc (1 : ℝ) 10) ∧
      (IntervalIntegrable (ctlDeathRate patient2CTLParams g₂') volume 0 363 ∧
        MemLp (ctlDeathRate patient2CTLParams g₂') 2 (volume.restrict (Set.Ioc 0 363)) ∧
        IntervalIntegrable (ctlInitControl patient2CTLParams g₂') volume 0 363 ∧
        MemLp (ctlInitControl patient2CTLParams g₂') 2 (volume.restrict (Set.Ioc 0 363))) := by
  intro Q' g₁' g₂'
  have hg₁_b : ∀ t : ℝ, 280000 ≤ g₁' t := Q'.le_reinterpolateNodal hg₁_lo
  have hg₂_b : ∀ t : ℝ, 1 ≤ g₂' t := Q'.le_reinterpolateNodal hg₂_lo
  have hg₂_up : ∀ s ∈ Set.Icc 0 363, g₂ s ≤ (10 : ℝ) ^ B := fun s hs ↦
    (ten_rpow_log10 (zero_lt_one.trans_le (hg₂_lo s hs))) ▸
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) (hg₂_hi s hs)
  have hg₂_log : ∀ t : ℝ, log10 (g₂' t) ≤ B := fun t ↦
    (strictMonoOn_log10.monotoneOn (zero_lt_one.trans_le (hg₂_b t))
      (Real.rpow_pos_of_pos (by norm_num) B) (Q'.reinterpolateNodal_le hg₂_up t)).trans_eq
      (log10_ten_rpow B)
  have hg₂_c : ContinuousOn g₂' (Set.Icc 0 363) := Q'.continuousOn_reinterpolateNodal g₂
  have hg₂_8 : ∀ t ∈ Set.Icc 0 363, 1 ≤ g₂' t ∧ log10 (g₂' t) ≤ 8 :=
    fun t _ ↦ ⟨hg₂_b t, (hg₂_log t).trans hB⟩
  exact ⟨fun t ↦ ⟨hg₁_b t, hg₂_b t, hg₂_log t⟩,
    (isAdmissibleObservation_iff 363 g₁').mpr ⟨Q'.continuousOn_reinterpolateNodal g₁,
      fun t _ ↦ lt_of_lt_of_le (by norm_num) (hg₁_b t)⟩,
    (isAdmissibleObservation_iff 363 g₂').mpr ⟨hg₂_c, fun t _ ↦ zero_lt_one.trans_le (hg₂_b t)⟩,
    patient1_ctl_admissible hg₂_c hg₂_8, patient4_ctl_admissible hg₂_c hg₂_8,
    fun t ↦ patient2_ctl_box_bounds (hg₂_b t) ((hg₂_log t).trans hB),
    patient2_ctl_integrable_and_memLp hg₂_c fun t _ ↦ hg₂_b t⟩

/-- Comprehensive end-to-end clinical acute HIV-1 pipeline theorem instantiated simultaneously on
the untreated one-year Patient 1 dataset (`patient1Sample`, `patient1CTLParams`, `table1Rates`,
`paperInitState`, $T = 363$, `initialClinicalMesh`, `clinicalAcgaBeta = 7 / 8`), establishing joint
standing admissibility, forward/adjoint global well-posedness and compartment positivity,
`TauCeti.W1p` Sobolev regularity, Gâteaux differentiability and $V_1(E_0)$ Lipschitz stability,
implicit Euler Newton invertibility and 1-step adjoint convergence, Dörfler marking, conforming
local midpoint refinement, and re-interpolated clinical observation and CTL admissibility. -/
theorem clinical_hiv_pipeline_joint_nonvacuity :
    let hT : (0 : ℝ) < 363 := by norm_num
    let Q₀ : TimePartition 363 := TimePartition.initialClinicalMesh
    let g₁ : ℝ → ℝ := interpTCellObs clinicalSamplePartition clinicalSamplePartition_N
      patient1Sample
    let g₂ : ℝ → ℝ := interpVirusObs clinicalSamplePartition clinicalSamplePartition_N
      patient1Sample
    let d : ℝ → ℝ := ctlDeathRate patient1CTLParams g₂
    let E₀ : ℝ → ℝ := ctlInitControl patient1CTLParams g₂
    let z : ℝ → ℝ := fun _ ↦ 1 / 2; let γ : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
    let u : ℝ → StateVec := forwardTrajectory table1Rates d E₀ paperInitState 363
    let lam : ℝ → StateVec := adjointTrajectory table1Rates d E₀ g₁ g₂ z z u 363
    let J : (ℝ → ℝ) → ℝ := tikhonovFunctional table1Rates d g₁ g₂ z z E₀ paperInitState 363 γ
    let G : (ℝ → ℝ) → ℝ → ℝ := tikhonovGradient table1Rates d g₁ g₂ z z E₀ paperInitState 363 γ
    (IsAdmissibleInitState paperInitState ∧ IsAdmissibleDeathRate 363 d ∧
      E₀ ∈ admissibleControlSet 363 ∧ IsAdmissibleObservation 363 g₁ ∧
      IsAdmissibleObservation 363 g₂ ∧ IsStrictSmoothingWeight 363 z ∧ 0 < γ ∧
      Q₀.nodeCount = 364 ∧ Q₀.maxStep = 1) ∧
    (IsForwardSolution table1Rates d E₀ paperInitState 363 u ∧
      (∀ t ∈ Set.Icc 0 363, 0 < u t 0 ∧ 0 < u t 0 + u t 1 ∧ 0 < u t 2 ∧
        ‖u t‖ ≤ hivStateBound table1Rates paperInitState 363) ∧
      (∀ t ∈ Set.Ioc 0 363, 0 < u t 1) ∧
      IsAdjointSolution table1Rates d E₀ g₁ g₂ z z u 363 lam ∧
      allAtOnceLagrangian table1Rates d g₁ g₂ z z E₀ 363 γ lam u E₀ = J E₀ ∧
      0 ≤ Q₀.relativeVirusResidualL2 (fun t ↦ u t 2) g₂ ∧
      0 ≤ Q₀.relativeTCellResidualL2 (fun t ↦ u t 0) (fun t ↦ u t 1) g₁ ∧
      ∃ uSob lamSob : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 363, isOpen_Ioo⟩ 2,
        (uSob, lamSob, E₀) ∈ allAtOnceSobolevSet 363 hT paperInitState ∧
        (∀ (i : Fin 3) (t : Set.Icc 0 363),
          TauCeti.W1p.intervalRepresentativeL hT (uSob i) t = u t.1 i ∧
          TauCeti.W1p.intervalRepresentativeL hT (lamSob i) t = lam t.1 i)) ∧
    (E₀ ∈ supNeighborhood 363 1 E₀ ∧
      (∀ EBar : ℝ → ℝ, ContinuousOn EBar (Set.Icc 0 363) →
        HasDerivAt (fun ε : ℝ ↦ J (fun t ↦ E₀ t + ε * EBar t))
          (∫ t in (0 : ℝ)..363, G E₀ t * EBar t) 0) ∧
      (∀ E ∈ supNeighborhood 363 1 E₀,
        intervalL2Norm 363 (misfitGradient table1Rates d g₁ g₂ z z paperInitState 363 E) ≤
          misfitGradBoundConst table1Rates d g₁ g₂ z z paperInitState 363) ∧
      (∀ E₁ ∈ supNeighborhood 363 1 E₀, ∀ E₂ ∈ supNeighborhood 363 1 E₀,
        intervalL2Norm 363 (fun t ↦ G E₁ t - G E₂ t) ≤
          tikhonovGradLipConst table1Rates d g₁ g₂ z z paperInitState 363 γ *
            intervalL2Norm 363 (fun t ↦ E₁ t - E₂ t))) ∧
    (∀ t ∈ Set.Icc 0 363, 0 < newtonStepBound table1Rates (d t) (E₀ t) (u t) ∧
      ∀ τ_k : ℝ, 0 ≤ τ_k → τ_k < newtonStepBound table1Rates (d t) (E₀ t) (u t) →
        IsUnit (forwardNewtonMatrix table1Rates (d t) (E₀ t) τ_k (u t)) ∧
        IsUnit (adjointNewtonMatrix table1Rates (d t) (E₀ t) τ_k (u t)) ∧
        ∀ lamNext lam₁ : StateVec,
          adjointEulerResidual table1Rates d E₀ g₁ g₂ z z u t τ_k lamNext
            (adjointNewtonStep table1Rates d E₀ g₁ g₂ z z u t τ_k lamNext lam₁) = 0) ∧
    (∀ R_τ ∈ Q₀.piecewiseConstSpace,
      let M := Q₀.acgaMarkedCells R_τ clinicalAcgaBeta
      let Q₁ := Q₀.acgaRefineStep R_τ clinicalAcgaBeta
      M.Nonempty ∧
      FiniteElement.IsDorflerMarked Finset.univ M (Q₀.cellResidualMag R_τ) (1 / (Q₀.N : ℝ)) ∧
      FiniteElement.IsConformingRefinementStep Q₀.cellFinset Q₁.cellFinset
        (M.map ⟨Q₀.cell, Q₀.injective_cell⟩) ∧
      364 < Q₁.nodeCount ∧ Q₁.maxStep ≤ Q₀.maxStep ∧
      Q₀.piecewiseConstSpace ≤ Q₁.piecewiseConstSpace ∧
      IsAdmissibleObservation 363 (Q₁.reinterpolateNodal g₁) ∧
      IsAdmissibleObservation 363 (Q₁.reinterpolateNodal g₂) ∧
      IsAdmissibleObservation 363 (Q₁.reinterpolateNodal (Q₀.reinterpolateNodal g₁)) ∧
      IsAdmissibleObservation 363 (Q₁.reinterpolateNodal (Q₀.reinterpolateNodal g₂)) ∧
      IsAdmissibleDeathRate 363 (ctlDeathRate patient1CTLParams (Q₁.reinterpolateNodal g₂)) ∧
      ctlInitControl patient1CTLParams (Q₁.reinterpolateNodal g₂) ∈ admissibleControlSet 363) := by
  intro hT Q₀ g₁ g₂ d E₀ z γ u lam J G
  let cs := clinicalSamplePartition; let csN := clinicalSamplePartition_N
  have hu₀ : IsAdmissibleInitState paperInitState := isAdmissibleInitState_paperInitState
  obtain ⟨⟨hd, hE₀⟩, _⟩ := patient1_ctl_admissible_clinical cs csN
  have hg₁_adm : IsAdmissibleObservation 363 g₁ := (isAdmissibleObservation_iff 363 g₁).mpr
    ⟨continuousOn_interpTCellObs cs csN patient1Sample,
      fun t _ ↦ (patient1_clinical_obs_bounds cs csN t).1.2.1⟩
  have hg₂_adm : IsAdmissibleObservation 363 g₂ := (isAdmissibleObservation_iff 363 g₂).mpr
    ⟨continuousOn_interpVirusObs cs csN patient1Sample,
      fun t _ ↦ (patient1_clinical_obs_bounds cs csN t).1.2.2.2.1⟩
  have hz : IsStrictSmoothingWeight 363 z := isStrictSmoothingWeight_const 363 (by norm_num)
  have hz_c : ContinuousOn z (Set.Icc 0 363) := ((isStrictSmoothingWeight_iff 363 z).mp hz).1
  have hγ : 0 < γ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (1 / 4)
  have hE₀_nn : ∀ t ∈ Set.Icc 0 363, 0 ≤ E₀ t :=
    fun _ ht ↦ (pos_of_mem_admissibleControlSet hE₀ ht).le
  have hu_sol : IsForwardSolution table1Rates d E₀ paperInitState 363 u :=
    isForwardSolution_forwardTrajectory table1Rates hT.le hd hE₀.1 hE₀_nn hu₀
  have hu01 : ∀ t ∈ Set.Icc 0 363, 0 < u t 0 + u t 1 :=
    fun _ ht ↦ forwardTrajectory_tcell_sum_pos table1Rates hT.le hd hE₀.1 hE₀_nn hu₀ ht
  have hu2 : ∀ t ∈ Set.Icc 0 363, 0 < u t 2 :=
    fun _ ht ↦ forwardTrajectory_two_pos table1Rates hT.le hd hE₀.1 hE₀_nn hu₀ ht
  have hlam_sol : IsAdjointSolution table1Rates d E₀ g₁ g₂ z z u 363 lam :=
    isAdjointSolution_adjointTrajectory table1Rates hT.le hd.1 hE₀.1 hg₁_adm hg₂_adm hz_c hz_c
      hu_sol.continuousOn hu01 hu2
  obtain ⟨uSob, huSob_mem, huSob_rep, _⟩ :=
    exists_mem_stateSobolevSet_of_isForwardSolution hT hd.1 hE₀.1 hu_sol
  obtain ⟨lamSob, hlamSob_mem, hlamSob_rep, _⟩ :=
    exists_mem_adjointSobolevSpace_of_isAdjointSolution hT hd.1 hE₀.1 hg₁_adm hg₂_adm hz_c hz_c
      hu_sol.continuousOn hu01 hu2 hlam_sol
  obtain ⟨hb_mis, hb_lip⟩ := misfit_and_tikhonov_grad_bounds (P := table1Rates) (E₀ := E₀)
    hT.le hd hg₁_adm hg₂_adm hz_c hz_c hu₀ γ hE₀.2
  refine ⟨⟨hu₀, hd, hE₀, hg₁_adm, hg₂_adm, hz, hγ,
      TimePartition.initialClinicalMesh_nodeCount, TimePartition.initialClinicalMesh_maxStep⟩,
    ⟨hu_sol, fun t ht ↦ ⟨forwardTrajectory_zero_pos table1Rates hT.le hd hE₀.1 hE₀_nn hu₀ ht,
        hu01 t ht, hu2 t ht, norm_forwardTrajectory_le table1Rates hT.le hd hE₀ hu₀ ht⟩,
      fun t ht ↦ forwardTrajectory_one_pos table1Rates hd hE₀.1 hE₀_nn hu₀ ht,
      hlam_sol, allAtOnceLagrangian_along_forwardTrajectory table1Rates hT hd hE₀.1 hE₀_nn hu₀ γ
        lam,
      Q₀.relativeVirusResidualL2_nonneg (fun t ↦ u t 2) g₂,
      Q₀.relativeTCellResidualL2_nonneg (fun t ↦ u t 0) (fun t ↦ u t 1) g₁,
      uSob, lamSob, (mem_allAtOnceSobolevSet_iff hT).mpr ⟨huSob_mem, hlamSob_mem, hE₀.1⟩,
      fun i t ↦ ⟨huSob_rep i t, hlamSob_rep i t⟩⟩,
    ⟨self_mem_supNeighborhood zero_lt_one hE₀.1,
      fun EBar hEBar ↦ hasDerivAt_tikhonovFunctional_admissible table1Rates hT.le hd hg₁_adm
        hg₂_adm hz_c hz_c hE₀.1 hu₀ γ hE₀ hEBar, hb_mis, hb_lip⟩,
    fun t _ ↦ ⟨newtonStepBound_pos table1Rates (d t) (E₀ t) (u t), fun τ_k hτ0 hτ ↦ by
      obtain ⟨hUf, hUa⟩ := isUnit_forwardNewtonMatrix_and_adjointNewtonMatrix table1Rates (d t)
        (E₀ t) (u t) (abs_of_nonneg hτ0 ▸ hτ)
      exact ⟨hUf, hUa, fun lamNext lam₁ ↦
        adjointEulerResidual_adjointNewtonStep_eq_zero_of_lt_newtonStepBound table1Rates d E₀ g₁ g₂
          z z u t hτ0 hτ lamNext lam₁⟩⟩,
    fun R_τ _ ↦ ?_⟩
  let M := Q₀.acgaMarkedCells R_τ clinicalAcgaBeta; have hβ := clinicalAcgaBeta_mem_Ioo
  have hnode_lt : 364 < (Q₀.acgaRefineStep R_τ clinicalAcgaBeta).nodeCount :=
    TimePartition.initialClinicalMesh_nodeCount ▸
      (Q₀.lt_N_and_nodeCount_acgaRefineStep R_τ hβ.2.le).2
  have href := refineCells_preserves_clinical_ctl_regimes Q₀ M (g₁ := g₁) (g₂ := g₂) (B := 31 / 4)
    (fun s _ ↦ (patient1_clinical_obs_bounds cs csN s).1.1)
    (fun s _ ↦ (patient1_clinical_obs_bounds cs csN s).1.2.2.1)
    (fun s _ ↦ (patient1_clinical_obs_bounds cs csN s).1.2.2.2.2) (by norm_num)
  have hg₁_Q₀ : IsAdmissibleObservation 363 (Q₀.reinterpolateNodal g₁) :=
    (isAdmissibleObservation_iff 363 _).mpr ⟨Q₀.continuousOn_reinterpolateNodal g₁,
      fun t _ ↦ (patient1_clinical_obs_bounds cs csN t).2.2.1⟩
  have hg₂_Q₀ : IsAdmissibleObservation 363 (Q₀.reinterpolateNodal g₂) :=
    (isAdmissibleObservation_iff 363 _).mpr ⟨Q₀.continuousOn_reinterpolateNodal g₂,
      fun t _ ↦ (patient1_clinical_obs_bounds cs csN t).2.2.2.2.1⟩
  rw [Q₀.acgaRefineStep_def R_τ clinicalAcgaBeta]
  exact ⟨Q₀.acgaMarkedCells_clinicalAcgaBeta_nonempty R_τ,
    (Q₀.isDorflerMarked_acgaMarkedCells R_τ hβ).2, Q₀.isConformingRefinementStep_refineCells M,
    Q₀.acgaRefineStep_def R_τ clinicalAcgaBeta ▸ hnode_lt, Q₀.refineCells_maxStep_le M,
    Q₀.piecewiseConstSpace_mono_refineCells M, href.2.1, href.2.2.1,
    (Q₀.isAdmissibleObservation_reinterpolateNodal_refineCells M hg₁_Q₀).1,
    (Q₀.isAdmissibleObservation_reinterpolateNodal_refineCells M hg₂_Q₀).1,
    href.2.2.2.1.1, href.2.2.2.1.2⟩

end Papers.arxiv_2508_13123

end
