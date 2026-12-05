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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2508_13123.ForwardModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.ODE.Gronwall

/-!
# Control-to-State Stability and Directional Sensitivity for Acute HIV Infection

This module establishes control-to-state $L^1$, $L^2$, and sup-norm Grönwall Lipschitz stability,
global existence and uniqueness of the linearized directional sensitivity ODE, uniform $L^2$
operator bounds on the directional state sensitivity, $O(\varepsilon^2)$ Taylor remainder
estimates, Gâteaux differentiability of the forward trajectory with respect to the immune-response
control $E$ (both on the $V_1(E^*)$ neighborhood range $(0, 11]$ and on the admissible set $M_E$),
and the one-year clinical benchmark instantiation in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13123.forwardL1LipConst`, `Papers.arxiv_2508_13123.forwardL2LipConst`,
  `Papers.arxiv_2508_13123.forwardSupLipConst`: explicit control-independent Grönwall Lipschitz
  constants for the control-to-state map $E \mapsto u(E)$ and directional sensitivity.
* `Papers.arxiv_2508_13123.norm_forwardTrajectory_sub_le_l1`,
  `Papers.arxiv_2508_13123.norm_forwardTrajectory_sub_le_l2`,
  `Papers.arxiv_2508_13123.norm_forwardTrajectory_sub_le_sup`: $L^1$-, $L^2$-, and sup-norm
  Lipschitz stability of `forwardTrajectory` over continuous controls taking values in $[0, 11]$.
* `Papers.arxiv_2508_13123.hivLinearizedField`, `Papers.arxiv_2508_13123.IsLinearizedSolution`,
  `Papers.arxiv_2508_13123.forwardSensitivity`: linearized directional sensitivity ODE around
  `forwardTrajectory` in perturbation direction $\bar{E}$, together with global existence,
  uniqueness, integral representation, and uniform $L^2$ operator bound
  `Papers.arxiv_2508_13123.norm_forwardSensitivity_le_l2`.
* `Papers.arxiv_2508_13123.exists_quadratic_remainder_forwardTrajectory`,
  `Papers.arxiv_2508_13123.hasDerivAt_forwardTrajectory_control`: $O(\varepsilon^2)$ Taylor
  remainder estimate and exact Gâteaux differentiability at $\varepsilon = 0$ for positive
  continuous controls bounded above by $11$ (covering $V_1(E^*)$ for all $E^* \in M_E$), with
  convenient specializations on `admissibleControlSet`.
* `Papers.arxiv_2508_13123.table1_benchmark_forwardTrajectory`: instantiation of global
  existence, uniqueness, norm bounds, and strict compartment positivity on the baseline clinical
  dataset over $[0, 363]$.

## Source correspondence

* Section 2, Table 1, `\label{6.1}` and Section 8:
  admissible control set $M_E$ and one-year clinical benchmark ->
  `table1_benchmark_forwardTrajectory`.
* Section 4, `\label{Frechet_der}`: differentiability of
  the forward state map $E \mapsto u(E)$ underlying the sensitivity/Lagrangian optimality system ->
  `hivLinearizedField`, `forwardSensitivity`, `exists_quadratic_remainder_forwardTrajectory`,
  `hasDerivAt_forwardTrajectory_control`.
* Section 6, `\label{6.21}`: uniform boundedness and Lipschitz stability on $V_1(E^*)$ ->
  `norm_forwardTrajectory_sub_le_l2`, `norm_forwardSensitivity_le_l2`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_13123

/-! ### 1. Control-to-State Grönwall Lipschitz Stability on $[0, 11]$ -/

/-- Cauchy--Schwarz inequality $\int_0^T |g(s)|\,ds \le \sqrt{T}\,\sqrt{\int_0^T g(s)^2\,ds}$ for
continuous functions on $[0, T]$. -/
theorem integral_abs_le_sqrt_mul_sqrt_sq {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    (∫ s in (0 : ℝ)..T, |g s|) ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, (g s) ^ 2) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  let I := ∫ s in (0 : ℝ)..T, |g s|
  let Q := ∫ s in (0 : ℝ)..T, (g s) ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT (fun s _ ↦ abs_nonneg (g s))
  let c := I / T
  have hquad_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (|g s| - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT (fun s _ ↦ sq_nonneg _)
  have hg2_int : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 T :=
    (hg.pow 2).intervalIntegrable_of_Icc hT
  have habs_int : IntervalIntegrable (fun s ↦ |g s|) volume 0 T :=
    hg.abs.intervalIntegrable_of_Icc hT
  have hexpand : (∫ s in (0 : ℝ)..T, (|g s| - c) ^ 2) = Q - I ^ 2 / T := by
    have hcongr : ∫ s in (0 : ℝ)..T, (|g s| - c) ^ 2 =
        ∫ s in (0 : ℝ)..T, (((g s) ^ 2 - (2 * c) * |g s|) + c ^ 2) := by
      refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
      have hsq : |g s| ^ 2 = (g s) ^ 2 := sq_abs (g s)
      have hring : (|g s| - c) ^ 2 = |g s| ^ 2 - (2 * c) * |g s| + c ^ 2 := by ring
      linarith
    rw [hcongr,
      intervalIntegral.integral_add (hg2_int.sub (habs_int.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hg2_int (habs_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    dsimp only [Q, I, c]
    field_simp [hT_pos.ne']
    ring
  rw [hexpand] at hquad_nn
  have hI2 : I ^ 2 ≤ T * Q := by
    have : I ^ 2 / T ≤ Q := by linarith
    rwa [div_le_iff₀ hT_pos, mul_comm] at this
  calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI_nn).symm
    _ ≤ Real.sqrt (T * Q) := Real.sqrt_le_sqrt hI2
    _ = Real.sqrt T * Real.sqrt Q := Real.sqrt_mul hT _

/-- Explicit $L^1$-to-$L^\infty$ Grönwall stability constant for `forwardTrajectory` and
`forwardSensitivity` over continuous controls taking values in $[0, 12]$. -/
noncomputable def forwardL1LipConst (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  let M := hivStateBound P u₀ T
  let L := hivLocalLipConst P dMax 12 M
  max dMax 0 * max M 0 * Real.exp (L * max T 0) + 1

/-- Explicit unfolding of `forwardL1LipConst`. -/
theorem forwardL1LipConst_def (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) :
    forwardL1LipConst P dMax u₀ T =
      max dMax 0 * max (hivStateBound P u₀ T) 0 *
        Real.exp (hivLocalLipConst P dMax 12 (hivStateBound P u₀ T) * max T 0) + 1 := rfl

/-- Strict positivity of `forwardL1LipConst`. -/
theorem forwardL1LipConst_pos (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < forwardL1LipConst P dMax u₀ T := by
  unfold forwardL1LipConst
  positivity

/-- Explicit $L^2$-to-$L^\infty$ Lipschitz constant for `E ↦ forwardTrajectory P d E u₀ T` and
`EBar ↦ forwardSensitivity P d E EBar u₀ T` on controls valued in $[0, 11]$. -/
noncomputable def forwardL2LipConst (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  forwardL1LipConst P dMax u₀ T * Real.sqrt (max T 0) + 1

/-- Explicit unfolding of `forwardL2LipConst`. -/
theorem forwardL2LipConst_def (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) :
    forwardL2LipConst P dMax u₀ T =
      forwardL1LipConst P dMax u₀ T * Real.sqrt (max T 0) + 1 := rfl

/-- Strict positivity of `forwardL2LipConst`. -/
theorem forwardL2LipConst_pos (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < forwardL2LipConst P dMax u₀ T := by
  unfold forwardL2LipConst forwardL1LipConst
  positivity

/-- Explicit sup-norm Lipschitz constant for `E ↦ forwardTrajectory P d E u₀ T` on controls valued
in $[0, 11]$. -/
noncomputable def forwardSupLipConst (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) : ℝ :=
  forwardL1LipConst P dMax u₀ T * max T 0 + 1

/-- Explicit unfolding of `forwardSupLipConst`. -/
theorem forwardSupLipConst_def (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) :
    forwardSupLipConst P dMax u₀ T = forwardL1LipConst P dMax u₀ T * max T 0 + 1 := rfl

/-- Strict positivity of `forwardSupLipConst`. -/
theorem forwardSupLipConst_pos (P : HIVRates) (dMax : ℝ) (u₀ : StateVec) (T : ℝ) :
    0 < forwardSupLipConst P dMax u₀ T := by
  unfold forwardSupLipConst forwardL1LipConst
  positivity

private lemma norm_forwardTrajectory_sub_le_l1_twelve (P : HIVRates) [IsPhysiologicalRates P]
    {T dMax : ℝ} (hT : 0 ≤ T) {d E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE₁_cont : ContinuousOn E₁ (Set.Icc 0 T))
    (hE₁_mem : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 12)
    (hE₂_cont : ContinuousOn E₂ (Set.Icc 0 T))
    (hE₂_mem : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 12)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖ ≤
      forwardL1LipConst P dMax u₀ T * ∫ s in (0 : ℝ)..T, |E₁ s - E₂ s| := by
  have hE₁_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E₁ s := fun s hs ↦ (hE₁_mem s hs).1
  have hE₂_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E₂ s := fun s hs ↦ (hE₂_mem s hs).1
  let u₁ := forwardTrajectory P d E₁ u₀ T
  let u₂ := forwardTrajectory P d E₂ u₀ T
  have hsol₁ := isForwardSolution_forwardTrajectory P hT hd hE₁_cont hE₁_nn hu₀
  have hsol₂ := isForwardSolution_forwardTrajectory P hT hd hE₂_cont hE₂_nn hu₀
  let M := hivStateBound P u₀ T
  have hM_pos : 0 < M := hivStateBound_pos P u₀ hT
  let L := hivLocalLipConst P dMax 12 M
  have hL_pos : 0 < L := hivLocalLipConst_pos P dMax 12 M
  let I₁ := ∫ s in (0 : ℝ)..T, |E₁ s - E₂ s|
  have hI₁_nn : 0 ≤ I₁ :=
    intervalIntegral.integral_nonneg hT (fun s _ ↦ abs_nonneg (E₁ s - E₂ s))
  let φ : ℝ → ℝ := fun r ↦ ‖u₁ r - u₂ r‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    (hsol₁.continuousOn.sub hsol₂.continuousOn).norm
  have hφ_int_le : ∀ r ∈ Set.Icc 0 T,
      φ r ≤ (max dMax 0 * M * I₁) + L * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have heq₁ := hsol₁.eq_add_integral hd.1 hE₁_cont hr
    have heq₂ := hsol₂.eq_add_integral hd.1 hE₂_cont hr
    have hF₁ : ContinuousOn (fun s ↦ hivVectorField P d E₁ s (u₁ s)) (Set.Icc 0 T) :=
      continuousOn_hivVectorField_along P hd.1 hE₁_cont hsol₁.continuousOn
    have hF₂ : ContinuousOn (fun s ↦ hivVectorField P d E₂ s (u₂ s)) (Set.Icc 0 T) :=
      continuousOn_hivVectorField_along P hd.1 hE₂_cont hsol₂.continuousOn
    have hsub_r : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
    have hdiff : u₁ r - u₂ r =
        ∫ s in (0 : ℝ)..r, (hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₂ s (u₂ s)) := by
      change forwardTrajectory P d E₁ u₀ T r - forwardTrajectory P d E₂ u₀ T r = _
      rw [heq₁, heq₂, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub
          ((hF₁.mono hsub_r).intervalIntegrable_of_Icc hr.1)
          ((hF₂.mono hsub_r).intervalIntegrable_of_Icc hr.1)]
    have hpt : ∀ s ∈ Set.Icc 0 r,
        ‖hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₂ s (u₂ s)‖ ≤
          max dMax 0 * M * |E₁ s - E₂ s| + L * φ s := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := hsub_r hs
      have hds_abs : |d s| ≤ dMax := by
        rw [abs_of_pos (hd.2 s hsT)]
        exact hd_max s hsT
      have hE₁_abs : |E₁ s| ≤ 12 := by
        rw [abs_of_nonneg (hE₁_nn s hsT)]
        exact (hE₁_mem s hsT).2
      have hu₁M : ‖u₁ s‖ ≤ M :=
        norm_forwardTrajectory_le_of_nonneg P hT hd hE₁_cont hE₁_nn hu₀ hsT
      have hu₂M : ‖u₂ s‖ ≤ M :=
        norm_forwardTrajectory_le_of_nonneg P hT hd hE₂_cont hE₂_nn hu₀ hsT
      have hpart1 : ‖hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₁ s (u₂ s)‖ ≤
          L * φ s := norm_hivVectorField_sub_le P hds_abs hE₁_abs hu₁M hu₂M
      have hpart2 : ‖hivVectorField P d E₁ s (u₂ s) - hivVectorField P d E₂ s (u₂ s)‖ ≤
          max dMax 0 * M * |E₁ s - E₂ s| := by
        have hvec : hivVectorField P d E₁ s (u₂ s) - hivVectorField P d E₂ s (u₂ s) =
            mkStateVec 0 (-(d s * u₂ s 1 * (E₁ s - E₂ s))) 0 := by
          ext i
          fin_cases i <;> simp [PiLp.sub_apply]; ring
        have hnorm_mk : ‖mkStateVec 0 (-(d s * u₂ s 1 * (E₁ s - E₂ s))) 0‖ =
            |d s * u₂ s 1 * (E₁ s - E₂ s)| := by
          have hsq : ‖mkStateVec 0 (-(d s * u₂ s 1 * (E₁ s - E₂ s))) 0‖ ^ 2 =
              |d s * u₂ s 1 * (E₁ s - E₂ s)| ^ 2 := by
            rw [norm_sq_mkStateVec, sq_abs]
            ring
          exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
        rw [hvec, hnorm_mk, abs_mul, abs_mul]
        have hu₂1 : |u₂ s 1| ≤ M := (coord_le_norm (u₂ s) 1).trans hu₂M
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hds_abs.trans (le_max_left _ _)) hu₂1 (abs_nonneg _) (le_max_right _ _))
          (abs_nonneg _)
      calc ‖hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₂ s (u₂ s)‖
          = ‖(hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₁ s (u₂ s)) +
              (hivVectorField P d E₁ s (u₂ s) - hivVectorField P d E₂ s (u₂ s))‖ := by
            congr 1; abel
        _ ≤ ‖hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₁ s (u₂ s)‖ +
              ‖hivVectorField P d E₁ s (u₂ s) - hivVectorField P d E₂ s (u₂ s)‖ :=
            norm_add_le _ _
        _ ≤ max dMax 0 * M * |E₁ s - E₂ s| + L * φ s := by linarith
    have habsE_int_T : IntervalIntegrable (fun s ↦ |E₁ s - E₂ s|) volume 0 T :=
      (hE₁_cont.sub hE₂_cont).abs.intervalIntegrable_of_Icc hT
    have habsE_int_r : IntervalIntegrable (fun s ↦ |E₁ s - E₂ s|) volume 0 r :=
      ((hE₁_cont.sub hE₂_cont).abs.mono hsub_r).intervalIntegrable_of_Icc hr.1
    have hφ_int_r : IntervalIntegrable φ volume 0 r :=
      (hφ_cont.mono hsub_r).intervalIntegrable_of_Icc hr.1
    have hI_mono : (∫ s in (0 : ℝ)..r, |E₁ s - E₂ s|) ≤ I₁ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_of_all _ fun s ↦ abs_nonneg _) habsE_int_T
    calc φ r = ‖∫ s in (0 : ℝ)..r,
          (hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₂ s (u₂ s))‖ :=
          congrArg norm hdiff
      _ ≤ ∫ s in (0 : ℝ)..r,
            ‖hivVectorField P d E₁ s (u₁ s) - hivVectorField P d E₂ s (u₂ s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, (max dMax 0 * M * |E₁ s - E₂ s| + L * φ s) :=
          intervalIntegral.integral_mono_on hr.1
            (((hF₁.sub hF₂).norm.mono hsub_r).intervalIntegrable_of_Icc hr.1)
            ((habsE_int_r.const_mul (max dMax 0 * M)).add (hφ_int_r.const_mul L)) hpt
      _ = max dMax 0 * M * (∫ s in (0 : ℝ)..r, |E₁ s - E₂ s|) +
            L * ∫ s in (0 : ℝ)..r, φ s := by
          rw [intervalIntegral.integral_add (habsE_int_r.const_mul _) (hφ_int_r.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ (max dMax 0 * M * I₁) + L * ∫ s in (0 : ℝ)..r, φ s := by
          gcongr
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hL_pos.le hφ_int_le t ht
  rw [sub_zero] at hgron
  have hexp_le : Real.exp (L * t) ≤ Real.exp (L * max T 0) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) hL_pos.le)
  have hM_eq : max M 0 = M := max_eq_left hM_pos.le
  calc φ t ≤ (max dMax 0 * M * I₁) * Real.exp (L * t) := hgron
    _ ≤ (max dMax 0 * max M 0 * Real.exp (L * max T 0)) * I₁ := by
        rw [hM_eq]
        have hmul : (max dMax 0 * M * I₁) * Real.exp (L * t) ≤
            (max dMax 0 * M * I₁) * Real.exp (L * max T 0) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        linarith
    _ ≤ forwardL1LipConst P dMax u₀ T * I₁ := by
        unfold forwardL1LipConst
        nlinarith [hI₁_nn]

/-- $L^1$-to-$L^\infty$ Grönwall Lipschitz stability of the control-to-state map
$E \mapsto \mathrm{forwardTrajectory}(P, d, E, u_0, T)$ over continuous controls taking values in
$[0, 11]$. -/
theorem norm_forwardTrajectory_sub_le_l1 (P : HIVRates) [IsPhysiologicalRates P]
    {T dMax : ℝ} (hT : 0 ≤ T) {d E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE₁_cont : ContinuousOn E₁ (Set.Icc 0 T))
    (hE₁_mem : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 11)
    (hE₂_cont : ContinuousOn E₂ (Set.Icc 0 T))
    (hE₂_mem : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 11)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖ ≤
      forwardL1LipConst P dMax u₀ T * ∫ s in (0 : ℝ)..T, |E₁ s - E₂ s| :=
  norm_forwardTrajectory_sub_le_l1_twelve P hT hd hd_max hE₁_cont
    (fun s hs ↦ ⟨(hE₁_mem s hs).1, (hE₁_mem s hs).2.trans (by norm_num)⟩) hE₂_cont
    (fun s hs ↦ ⟨(hE₂_mem s hs).1, (hE₂_mem s hs).2.trans (by norm_num)⟩) hu₀ ht

/-- $L^2$-to-$L^\infty$ Lipschitz stability of the control-to-state map
$E \mapsto \mathrm{forwardTrajectory}(P, d, E, u_0, T)$ over continuous controls taking values in
$[0, 11]$. -/
theorem norm_forwardTrajectory_sub_le_l2 (P : HIVRates) [IsPhysiologicalRates P] {T dMax : ℝ}
    (hT : 0 ≤ T) {d E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE₁_cont : ContinuousOn E₁ (Set.Icc 0 T))
    (hE₁_mem : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 11)
    (hE₂_cont : ContinuousOn E₂ (Set.Icc 0 T))
    (hE₂_mem : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 11)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖ ≤
      forwardL2LipConst P dMax u₀ T *
        Real.sqrt (∫ s in (0 : ℝ)..T, (E₁ s - E₂ s) ^ 2) := by
  have hl1 := norm_forwardTrajectory_sub_le_l1 P hT hd hd_max hE₁_cont hE₁_mem hE₂_cont hE₂_mem
    hu₀ ht
  have hcs := integral_abs_le_sqrt_mul_sqrt_sq hT (hE₁_cont.sub hE₂_cont)
  have hC1_nn := (forwardL1LipConst_pos P dMax u₀ T).le
  have hT_eq : max T 0 = T := max_eq_left hT
  have hsqrt_nn : 0 ≤ Real.sqrt (∫ s in (0 : ℝ)..T, (E₁ s - E₂ s) ^ 2) := Real.sqrt_nonneg _
  calc ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖
      ≤ forwardL1LipConst P dMax u₀ T *
          (Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, (E₁ s - E₂ s) ^ 2)) :=
        hl1.trans (mul_le_mul_of_nonneg_left hcs hC1_nn)
    _ ≤ forwardL2LipConst P dMax u₀ T *
          Real.sqrt (∫ s in (0 : ℝ)..T, (E₁ s - E₂ s) ^ 2) := by
        unfold forwardL2LipConst
        rw [hT_eq]
        nlinarith

private lemma norm_forwardTrajectory_sub_le_sup_twelve (P : HIVRates) [IsPhysiologicalRates P]
    {T dMax δ : ℝ} (hT : 0 ≤ T) {d E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE₁_cont : ContinuousOn E₁ (Set.Icc 0 T))
    (hE₁_mem : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 12)
    (hE₂_cont : ContinuousOn E₂ (Set.Icc 0 T))
    (hE₂_mem : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 12)
    (hδ_nn : 0 ≤ δ) (hδ : ∀ s ∈ Set.Icc 0 T, |E₁ s - E₂ s| ≤ δ)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖ ≤
      forwardSupLipConst P dMax u₀ T * δ := by
  have hl1 := norm_forwardTrajectory_sub_le_l1_twelve P hT hd hd_max hE₁_cont hE₁_mem hE₂_cont
    hE₂_mem hu₀ ht
  have hint_le : (∫ s in (0 : ℝ)..T, |E₁ s - E₂ s|) ≤ T * δ := by
    have h := intervalIntegral.integral_mono_on hT
      ((hE₁_cont.sub hE₂_cont).abs.intervalIntegrable_of_Icc hT)
      (intervalIntegrable_const (μ := volume)) hδ
    simpa using h
  have hC1_nn := (forwardL1LipConst_pos P dMax u₀ T).le
  have hT_eq : max T 0 = T := max_eq_left hT
  calc ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖
      ≤ forwardL1LipConst P dMax u₀ T * (T * δ) :=
        hl1.trans (mul_le_mul_of_nonneg_left hint_le hC1_nn)
    _ ≤ forwardSupLipConst P dMax u₀ T * δ := by
        unfold forwardSupLipConst
        rw [hT_eq]
        nlinarith

/-- Sup-norm Lipschitz stability of the control-to-state map
$E \mapsto \mathrm{forwardTrajectory}(P, d, E, u_0, T)$ over continuous controls taking values in
$[0, 11]$. -/
theorem norm_forwardTrajectory_sub_le_sup (P : HIVRates) [IsPhysiologicalRates P] {T dMax δ : ℝ}
    (hT : 0 ≤ T) {d E₁ E₂ : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE₁_cont : ContinuousOn E₁ (Set.Icc 0 T))
    (hE₁_mem : ∀ s ∈ Set.Icc 0 T, E₁ s ∈ Set.Icc (0 : ℝ) 11)
    (hE₂_cont : ContinuousOn E₂ (Set.Icc 0 T))
    (hE₂_mem : ∀ s ∈ Set.Icc 0 T, E₂ s ∈ Set.Icc (0 : ℝ) 11)
    (hδ_nn : 0 ≤ δ) (hδ : ∀ s ∈ Set.Icc 0 T, |E₁ s - E₂ s| ≤ δ)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E₁ u₀ T t - forwardTrajectory P d E₂ u₀ T t‖ ≤
      forwardSupLipConst P dMax u₀ T * δ :=
  norm_forwardTrajectory_sub_le_sup_twelve P hT hd hd_max hE₁_cont
    (fun s hs ↦ ⟨(hE₁_mem s hs).1, (hE₁_mem s hs).2.trans (by norm_num)⟩) hE₂_cont
    (fun s hs ↦ ⟨(hE₂_mem s hs).1, (hE₂_mem s hs).2.trans (by norm_num)⟩) hδ_nn hδ hu₀ ht

/-! ### 2. Linearized Sensitivity ODE, $L^2$ Bounds, and Gâteaux Differentiability -/

/-- Right-hand side vector field of the linearized forward sensitivity ODE around trajectory $u$ in
control direction $\bar{E}$. -/
noncomputable def hivLinearizedField (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec)
    (EBar : ℝ → ℝ) (t : ℝ) (δu : StateVec) : StateVec :=
  mkStateVec
    (-(P.β₁ * u t 2 + P.μ) * δu 0 - P.β₁ * u t 0 * δu 2)
    (P.β₁ * u t 2 * δu 0 - d t * E t * δu 1 + P.β₁ * u t 0 * δu 2 - d t * u t 1 * EBar t)
    (-P.β₂ * u t 2 * δu 0 + P.ρ * δu 1 - (P.β₂ * u t 0 + P.c) * δu 2)

/-- Unfolding lemma for `hivLinearizedField`. -/
theorem hivLinearizedField_def (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec)
    (EBar : ℝ → ℝ) (t : ℝ) (δu : StateVec) :
    hivLinearizedField P d E u EBar t δu =
      mkStateVec
        (-(P.β₁ * u t 2 + P.μ) * δu 0 - P.β₁ * u t 0 * δu 2)
        (P.β₁ * u t 2 * δu 0 - d t * E t * δu 1 + P.β₁ * u t 0 * δu 2 - d t * u t 1 * EBar t)
        (-P.β₂ * u t 2 * δu 0 + P.ρ * δu 1 - (P.β₂ * u t 0 + P.c) * δu 2) :=
  rfl

@[simp, grind =]
theorem hivLinearizedField_zero (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec)
    (EBar : ℝ → ℝ) (t : ℝ) (δu : StateVec) :
    hivLinearizedField P d E u EBar t δu 0 =
      -(P.β₁ * u t 2 + P.μ) * δu 0 - P.β₁ * u t 0 * δu 2 :=
  rfl

@[simp, grind =]
theorem hivLinearizedField_one (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec)
    (EBar : ℝ → ℝ) (t : ℝ) (δu : StateVec) :
    hivLinearizedField P d E u EBar t δu 1 =
      P.β₁ * u t 2 * δu 0 - d t * E t * δu 1 + P.β₁ * u t 0 * δu 2 - d t * u t 1 * EBar t :=
  rfl

@[simp, grind =]
theorem hivLinearizedField_two (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec)
    (EBar : ℝ → ℝ) (t : ℝ) (δu : StateVec) :
    hivLinearizedField P d E u EBar t δu 2 =
      -P.β₂ * u t 2 * δu 0 + P.ρ * δu 1 - (P.β₂ * u t 0 + P.c) * δu 2 :=
  rfl

/-- Predicate stating that $\delta u : \mathbb{R} \to \mathbb{R}^3$ solves the linearized forward
sensitivity ODE around $u$ with homogeneous initial condition $\delta u(0) = 0$ on $[0, T]$. -/
def IsLinearizedSolution (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec) (EBar : ℝ → ℝ)
    (T : ℝ) (δu : ℝ → StateVec) : Prop :=
  δu 0 = 0 ∧ ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt δu (hivLinearizedField P d E u EBar t (δu t)) (Set.Icc 0 T) t

/-- Explicit definition of `IsLinearizedSolution`. -/
theorem isLinearizedSolution_def (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec) (EBar : ℝ → ℝ)
    (T : ℝ) (δu : ℝ → StateVec) :
    IsLinearizedSolution P d E u EBar T δu =
      (δu 0 = 0 ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt δu (hivLinearizedField P d E u EBar t (δu t)) (Set.Icc 0 T) t) :=
  rfl

@[simp]
theorem isLinearizedSolution_iff (P : HIVRates) (d E : ℝ → ℝ) (u : ℝ → StateVec) (EBar : ℝ → ℝ)
    (T : ℝ) (δu : ℝ → StateVec) :
    IsLinearizedSolution P d E u EBar T δu ↔
      δu 0 = 0 ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt δu (hivLinearizedField P d E u EBar t (δu t)) (Set.Icc 0 T) t :=
  Iff.rfl

private lemma norm_hivLinearizedField_sub_le (P : HIVRates) {d E : ℝ → ℝ} {u : ℝ → StateVec}
    {EBar : ℝ → ℝ} {t dMax eMax R : ℝ} (hd : |d t| ≤ dMax) (hE : |E t| ≤ eMax)
    (hu : ‖u t‖ ≤ R) (x y : StateVec) :
    ‖hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y‖ ≤
      hivLocalLipConst P dMax eMax R * ‖x - y‖ := by
  have huR : ‖u t‖ ≤ max R 0 := hu.trans (le_max_left R 0)
  have hu0 : |u t 0| ≤ max R 0 := (coord_le_norm (u t) 0).trans huR
  have hu2 : |u t 2| ≤ max R 0 := (coord_le_norm (u t) 2).trans huR
  have hx0 : |x 0 - y 0| ≤ ‖x - y‖ := coord_le_norm (x - y) 0
  have hx1 : |x 1 - y 1| ≤ ‖x - y‖ := coord_le_norm (x - y) 1
  have hx2 : |x 2 - y 2| ≤ ‖x - y‖ := coord_le_norm (x - y) 2
  have hdE : |d t * E t| ≤ max dMax 0 * max eMax 0 := by
    rw [abs_mul]
    exact mul_le_mul (hd.trans (le_max_left _ _)) (hE.trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hc0 : |(hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 0| ≤
      (2 * |P.β₁| * max R 0 + |P.μ|) * ‖x - y‖ := by
    have heq : (hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 0 =
        -(P.β₁ * u t 2 * (x 0 - y 0)) - P.μ * (x 0 - y 0) - P.β₁ * u t 0 * (x 2 - y 2) := by
      simp [PiLp.sub_apply]; ring
    rw [heq]
    have h1 := abs_sub (-(P.β₁ * u t 2 * (x 0 - y 0)) - P.μ * (x 0 - y 0))
      (P.β₁ * u t 0 * (x 2 - y 2))
    have h2 := abs_sub (-(P.β₁ * u t 2 * (x 0 - y 0))) (P.μ * (x 0 - y 0))
    simp only [abs_neg, abs_mul] at h1 h2
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hu2 (abs_nonneg P.β₁)) hx0
        (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hx0 (abs_nonneg P.μ),
      mul_le_mul (mul_le_mul_of_nonneg_left hu0 (abs_nonneg P.β₁)) hx2
        (abs_nonneg _) (by positivity)]
  have hc1 : |(hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 1| ≤
      (2 * |P.β₁| * max R 0 + max dMax 0 * max eMax 0) * ‖x - y‖ := by
    have heq : (hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 1 =
        P.β₁ * u t 2 * (x 0 - y 0) - (d t * E t) * (x 1 - y 1) +
          P.β₁ * u t 0 * (x 2 - y 2) := by
      simp [PiLp.sub_apply]; ring
    rw [heq]
    have h1 := abs_add_le (P.β₁ * u t 2 * (x 0 - y 0) - (d t * E t) * (x 1 - y 1))
      (P.β₁ * u t 0 * (x 2 - y 2))
    have h2 := abs_sub (P.β₁ * u t 2 * (x 0 - y 0)) ((d t * E t) * (x 1 - y 1))
    simp only [abs_mul] at h1 h2
    have hb2 : |d t| * |E t| * |x 1 - y 1| ≤ (max dMax 0 * max eMax 0) * ‖x - y‖ := by
      rw [← abs_mul]
      exact mul_le_mul hdE hx1 (abs_nonneg _) (by positivity)
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hu2 (abs_nonneg P.β₁)) hx0
        (abs_nonneg _) (by positivity),
      mul_le_mul (mul_le_mul_of_nonneg_left hu0 (abs_nonneg P.β₁)) hx2
        (abs_nonneg _) (by positivity)]
  have hc2 : |(hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 2| ≤
      (|P.ρ| + 2 * |P.β₂| * max R 0 + |P.c|) * ‖x - y‖ := by
    have heq : (hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 2 =
        P.ρ * (x 1 - y 1) - P.β₂ * u t 2 * (x 0 - y 0) - P.β₂ * u t 0 * (x 2 - y 2) -
          P.c * (x 2 - y 2) := by
      simp [PiLp.sub_apply]; ring
    rw [heq]
    have h1 := abs_sub (P.ρ * (x 1 - y 1) - P.β₂ * u t 2 * (x 0 - y 0) -
      P.β₂ * u t 0 * (x 2 - y 2)) (P.c * (x 2 - y 2))
    have h2 := abs_sub (P.ρ * (x 1 - y 1) - P.β₂ * u t 2 * (x 0 - y 0))
      (P.β₂ * u t 0 * (x 2 - y 2))
    have h3 := abs_sub (P.ρ * (x 1 - y 1)) (P.β₂ * u t 2 * (x 0 - y 0))
    simp only [abs_mul] at h1 h2 h3
    linarith [mul_le_mul_of_nonneg_left hx1 (abs_nonneg P.ρ),
      mul_le_mul (mul_le_mul_of_nonneg_left hu2 (abs_nonneg P.β₂)) hx0
        (abs_nonneg _) (by positivity),
      mul_le_mul (mul_le_mul_of_nonneg_left hu0 (abs_nonneg P.β₂)) hx2
        (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hx2 (abs_nonneg P.c)]
  calc ‖hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y‖
      ≤ |(hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 0| +
          |(hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 1| +
          |(hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y) 2| :=
        norm_le_sum_abs _
    _ ≤ (hivLocalLipConst P dMax eMax R - 1) * ‖x - y‖ := by
        rw [hivLocalLipConst_def]
        linarith
    _ ≤ hivLocalLipConst P dMax eMax R * ‖x - y‖ := by
        nlinarith [norm_nonneg (x - y)]

/-- Joint continuity of `(t, δu) ↦ hivLinearizedField P d E u EBar t δu` on
$[0, T] \times \mathbb{R}^3$. -/
theorem continuousOn_hivLinearizedField (P : HIVRates) {T : ℝ} {d E : ℝ → ℝ}
    {u : ℝ → StateVec} {EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hu : ContinuousOn u (Set.Icc 0 T))
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × StateVec ↦ hivLinearizedField P d E u EBar p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have hproj_u (i : Fin 3) : ContinuousOn (fun p : ℝ × StateVec ↦ u p.1 i)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu).comp
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hproj_x (i : Fin 3) : ContinuousOn (fun p : ℝ × StateVec ↦ p.2 i)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn
  have hd' : ContinuousOn (fun p : ℝ × StateVec ↦ d p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hd.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hE' : ContinuousOn (fun p : ℝ × StateVec ↦ E p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hE.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hEBar' : ContinuousOn (fun p : ℝ × StateVec ↦ EBar p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hEBar.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  exact continuousOn_mkStateVec_comp
    ((((continuousOn_const.mul (hproj_u 2)).add continuousOn_const).neg.mul (hproj_x 0)).sub
      ((continuousOn_const.mul (hproj_u 0)).mul (hproj_x 2)))
    (((((continuousOn_const.mul (hproj_u 2)).mul (hproj_x 0)).sub
      ((hd'.mul hE').mul (hproj_x 1))).add
      ((continuousOn_const.mul (hproj_u 0)).mul (hproj_x 2))).sub
      ((hd'.mul (hproj_u 1)).mul hEBar'))
    (((((continuousOn_const.neg.mul (hproj_u 2)).mul (hproj_x 0)).add
      (continuousOn_const.mul (hproj_x 1))).sub
      (((continuousOn_const.mul (hproj_u 0)).add continuousOn_const).mul (hproj_x 2))))

/-- Continuity of `s ↦ hivLinearizedField P d E u EBar s (w s)` along continuous curves `u` and
`w` on $[0, T]$. -/
theorem continuousOn_hivLinearizedField_along (P : HIVRates) {T : ℝ} {d E : ℝ → ℝ}
    {u w : ℝ → StateVec} {EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hu : ContinuousOn u (Set.Icc 0 T))
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ hivLinearizedField P d E u EBar s (w s)) (Set.Icc 0 T) := by
  have hpu (i : Fin 3) : ContinuousOn (fun s ↦ u s i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu
  have hpw (i : Fin 3) : ContinuousOn (fun s ↦ w s i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hw
  exact continuousOn_mkStateVec_comp
    ((((continuousOn_const.mul (hpu 2)).add continuousOn_const).neg.mul (hpw 0)).sub
      ((continuousOn_const.mul (hpu 0)).mul (hpw 2)))
    (((((continuousOn_const.mul (hpu 2)).mul (hpw 0)).sub
      ((hd.mul hE).mul (hpw 1))).add
      ((continuousOn_const.mul (hpu 0)).mul (hpw 2))).sub
      ((hd.mul (hpu 1)).mul hEBar))
    (((((continuousOn_const.neg.mul (hpu 2)).mul (hpw 0)).add
      (continuousOn_const.mul (hpw 1))).sub
      (((continuousOn_const.mul (hpu 0)).add continuousOn_const).mul (hpw 2))))

/-- Directional sensitivity trajectory $\delta u(t)$ solving the linearized forward sensitivity ODE
around `forwardTrajectory P d E u₀ T` in control direction $\bar{E}$ with $\delta u(0) = 0$. -/
noncomputable def forwardSensitivity (P : HIVRates) (d E EBar : ℝ → ℝ) (u₀ : StateVec)
    (T : ℝ) : ℝ → StateVec :=
  dite (∃ δu, IsLinearizedSolution P d E (forwardTrajectory P d E u₀ T) EBar T δu)
    (h := Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ 0)

/-- Homogeneous initial condition `forwardSensitivity P d E EBar u₀ T 0 = 0`. -/
@[simp]
theorem forwardSensitivity_zero (P : HIVRates) (d E EBar : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    forwardSensitivity P d E EBar u₀ T 0 = 0 := by
  unfold forwardSensitivity
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

/-- Continuity of `forwardSensitivity` on $[0, T]$. -/
theorem continuousOn_forwardSensitivity (P : HIVRates) (d E EBar : ℝ → ℝ) (u₀ : StateVec)
    (T : ℝ) :
    ContinuousOn (forwardSensitivity P d E EBar u₀ T) (Set.Icc 0 T) := by
  unfold forwardSensitivity
  split_ifs with h
  · exact fun t ht ↦ ((Classical.choose_spec h).2 t ht).continuousWithinAt
  · exact continuousOn_const

/-- Global existence of `forwardSensitivity` solving `IsLinearizedSolution` on $[0, T]$ whenever
$T \ge 0$ and $d, E, \bar{E}$ are continuous on $[0, T]$. -/
theorem isLinearizedSolution_forwardSensitivity (P : HIVRates) {T : ℝ} (hT : 0 ≤ T)
    {d E EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    (u₀ : StateVec) :
    IsLinearizedSolution P d E (forwardTrajectory P d E u₀ T) EBar T
      (forwardSensitivity P d E EBar u₀ T) := by
  let u := forwardTrajectory P d E u₀ T
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := continuousOn_forwardTrajectory P d E u₀ T
  obtain ⟨dMax, hdMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨eMax, heMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hlin_cont := continuousOn_hivLinearizedField P hd hE hu_cont hEBar
  have hlin_lip : ∀ t ∈ Set.Icc 0 T, ∀ x y : StateVec,
      ‖hivLinearizedField P d E u EBar t x - hivLinearizedField P d E u EBar t y‖ ≤
        hivLocalLipConst P dMax eMax Ru * ‖x - y‖ := by
    intro t ht x y
    exact norm_hivLinearizedField_sub_le P
      (by simpa [Real.norm_eq_abs] using hdMax t ht)
      (by simpa [Real.norm_eq_abs] using heMax t ht)
      (hRu t ht) x y
  obtain ⟨δu, _, hδu0, hδu_deriv⟩ := exists_global_ode_on_Icc hT hlin_cont
    (hivLocalLipConst_pos P dMax eMax Ru) hlin_lip 0
  have hex : ∃ w, IsLinearizedSolution P d E u EBar T w := ⟨δu, hδu0, hδu_deriv⟩
  unfold forwardSensitivity
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd hex h

/-- `HasDerivWithinAt` on $[0, T]$ for `forwardSensitivity`. -/
theorem hasDerivWithinAt_forwardSensitivity (P : HIVRates) {T : ℝ} (hT : 0 ≤ T)
    {d E EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    (u₀ : StateVec) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (forwardSensitivity P d E EBar u₀ T)
      (hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar t
        (forwardSensitivity P d E EBar u₀ T t))
      (Set.Icc 0 T) t :=
  (isLinearizedSolution_forwardSensitivity P hT hd hE hEBar u₀).2 t ht

/-- Two-sided `HasDerivAt` on $(0, T)$ for `forwardSensitivity`. -/
theorem hasDerivAt_forwardSensitivity (P : HIVRates) {T : ℝ}
    {d E EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    (u₀ : StateVec) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (forwardSensitivity P d E EBar u₀ T)
      (hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar t
        (forwardSensitivity P d E EBar u₀ T t)) t :=
  (hasDerivWithinAt_forwardSensitivity P (ht.1.le.trans ht.2.le) hd hE hEBar u₀
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Volterra integral representation of `forwardSensitivity` on $[0, T]$. -/
theorem forwardSensitivity_eq_integral (P : HIVRates) {T : ℝ}
    {d E EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    (u₀ : StateVec) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    forwardSensitivity P d E EBar u₀ T t =
      ∫ s in (0 : ℝ)..t, hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar s
        (forwardSensitivity P d E EBar u₀ T s) := by
  have hL_cont := continuousOn_hivLinearizedField_along P hd hE
    (continuousOn_forwardTrajectory P d E u₀ T) hEBar
    (continuousOn_forwardSensitivity P d E EBar u₀ T)
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((continuousOn_forwardSensitivity P d E EBar u₀ T).mono hsub)
    (fun s hs ↦ hasDerivAt_forwardSensitivity P hd hE hEBar u₀ ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hL_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
  rw [hftc, forwardSensitivity_zero, sub_zero]

/-- Uniqueness on $[0, T]$ of any solution to the linearized sensitivity ODE. -/
theorem eq_forwardSensitivity_of_isLinearizedSolution (P : HIVRates) {T : ℝ}
    {d E EBar : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) {u₀ : StateVec} {δu : ℝ → StateVec}
    (hδu : IsLinearizedSolution P d E (forwardTrajectory P d E u₀ T) EBar T δu) :
    ∀ t ∈ Set.Icc 0 T, δu t = forwardSensitivity P d E EBar u₀ T t := by
  intro t ht
  let u := forwardTrajectory P d E u₀ T
  have hsens : IsLinearizedSolution P d E u EBar T (forwardSensitivity P d E EBar u₀ T) := by
    unfold forwardSensitivity
    split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd ⟨δu, hδu⟩ h
  obtain ⟨dMax, hdMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨eMax, heMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_forwardTrajectory P d E u₀ T)
  let K : ℝ≥0 := Real.toNNReal (hivLocalLipConst P dMax eMax Ru)
  have hlip : ∀ s ∈ Set.Ico 0 T,
      LipschitzOnWith K (hivLinearizedField P d E u EBar s) Set.univ := by
    intro s hs
    have hsIcc := Set.Ico_subset_Icc_self hs
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (hivLocalLipConst_pos _ _ _ _).le]
    exact norm_hivLinearizedField_sub_le P
      (by simpa [Real.norm_eq_abs] using hdMax s hsIcc)
      (by simpa [Real.norm_eq_abs] using heMax s hsIcc)
      (hRu s hsIcc) x y
  have h1_cont : ContinuousOn δu (Set.Icc 0 T) := fun s hs ↦ (hδu.2 s hs).continuousWithinAt
  have h2_cont : ContinuousOn (forwardSensitivity P d E EBar u₀ T) (Set.Icc 0 T) :=
    fun s hs ↦ (hsens.2 s hs).continuousWithinAt
  have h1_right : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt δu (hivLinearizedField P d E u EBar s (δu s)) (Set.Ici s) s :=
    fun s hs ↦ (hδu.2 s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩)
  have h2_right : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt (forwardSensitivity P d E EBar u₀ T)
        (hivLinearizedField P d E u EBar s (forwardSensitivity P d E EBar u₀ T s))
        (Set.Ici s) s :=
    fun s hs ↦ (hsens.2 s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩)
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := hivLinearizedField P d E u EBar)
    (s := fun _ ↦ Set.univ) (K := K) (a := 0) (b := T) (δ := 0)
    hlip h1_cont h1_right (fun _ _ ↦ trivial) h2_cont h2_right (fun _ _ ↦ trivial)
    (by simp [hδu.1, hsens.1]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.1 hdist

/-- Uniform $L^1$-to-$L^\infty$ bound on `forwardSensitivity` across continuous controls $E$ taking
values in $[0, 11]$. -/
theorem norm_forwardSensitivity_le_l1 (P : HIVRates) [IsPhysiologicalRates P] {T dMax : ℝ}
    (hT : 0 ≤ T) {d E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_mem : ∀ s ∈ Set.Icc 0 T, E s ∈ Set.Icc (0 : ℝ) 11)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardSensitivity P d E EBar u₀ T t‖ ≤
      forwardL1LipConst P dMax u₀ T * ∫ s in (0 : ℝ)..T, |EBar s| := by
  have hE_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s := fun s hs ↦ (hE_mem s hs).1
  let u := forwardTrajectory P d E u₀ T
  let δu := forwardSensitivity P d E EBar u₀ T
  let M := hivStateBound P u₀ T
  have hM_pos : 0 < M := hivStateBound_pos P u₀ hT
  let L := hivLocalLipConst P dMax 12 M
  have hL_pos : 0 < L := hivLocalLipConst_pos P dMax 12 M
  let I₁ := ∫ s in (0 : ℝ)..T, |EBar s|
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg hT (fun s _ ↦ abs_nonneg (EBar s))
  let φ : ℝ → ℝ := fun r ↦ ‖δu r‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    (continuousOn_forwardSensitivity P d E EBar u₀ T).norm
  have hF_δu : ContinuousOn (fun s ↦ hivLinearizedField P d E u EBar s (δu s)) (Set.Icc 0 T) :=
    continuousOn_hivLinearizedField_along P hd.1 hE_cont
      (continuousOn_forwardTrajectory P d E u₀ T) hEBar
      (continuousOn_forwardSensitivity P d E EBar u₀ T)
  have hφ_int_le : ∀ r ∈ Set.Icc 0 T,
      φ r ≤ (max dMax 0 * M * I₁) + L * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hsub_r : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
    have hint_eq := forwardSensitivity_eq_integral P hd.1 hE_cont hEBar u₀ hr
    have hpt : ∀ s ∈ Set.Icc 0 r,
        ‖hivLinearizedField P d E u EBar s (δu s)‖ ≤
          max dMax 0 * M * |EBar s| + L * φ s := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := hsub_r hs
      have hdecomp : hivLinearizedField P d E u EBar s (δu s) =
          hivLinearizedField P d E u (fun _ ↦ 0) s (δu s) +
            mkStateVec 0 (-(d s * u s 1 * EBar s)) 0 := by
        ext i; fin_cases i <;> simp [hivLinearizedField]; ring
      have hzero : hivLinearizedField P d E u (fun _ ↦ 0) s 0 = 0 := by
        ext i; fin_cases i <;> simp [hivLinearizedField]
      have hds_abs : |d s| ≤ dMax := by
        rw [abs_of_pos (hd.2 s hsT)]; exact hd_max s hsT
      have hEs_abs : |E s| ≤ 12 := by
        rw [abs_of_nonneg (hE_nn s hsT)]
        exact (hE_mem s hsT).2.trans (by norm_num)
      have hus_M : ‖u s‖ ≤ M :=
        norm_forwardTrajectory_le_of_nonneg P hT hd hE_cont hE_nn hu₀ hsT
      have hhom : ‖hivLinearizedField P d E u (fun _ ↦ 0) s (δu s)‖ ≤ L * φ s := by
        have h := norm_hivLinearizedField_sub_le (EBar := fun _ ↦ 0) P hds_abs hEs_abs hus_M
          (δu s) 0
        simpa [hzero, φ] using h
      have hsrc : ‖mkStateVec 0 (-(d s * u s 1 * EBar s)) 0‖ ≤
          max dMax 0 * M * |EBar s| := by
        have hnorm_mk : ‖mkStateVec 0 (-(d s * u s 1 * EBar s)) 0‖ =
            |d s * u s 1 * EBar s| := by
          have hsq : ‖mkStateVec 0 (-(d s * u s 1 * EBar s)) 0‖ ^ 2 =
              |d s * u s 1 * EBar s| ^ 2 := by
            rw [norm_sq_mkStateVec, sq_abs]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
        rw [hnorm_mk, abs_mul, abs_mul]
        have hu1 : |u s 1| ≤ M := (coord_le_norm (u s) 1).trans hus_M
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hds_abs.trans (le_max_left _ _)) hu1 (abs_nonneg _) (le_max_right _ _))
          (abs_nonneg _)
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by linarith)
    have habs_int_T : IntervalIntegrable (fun s ↦ |EBar s|) volume 0 T :=
      hEBar.abs.intervalIntegrable_of_Icc hT
    have habs_int_r : IntervalIntegrable (fun s ↦ |EBar s|) volume 0 r :=
      (hEBar.abs.mono hsub_r).intervalIntegrable_of_Icc hr.1
    have hφ_int_r : IntervalIntegrable φ volume 0 r :=
      (hφ_cont.mono hsub_r).intervalIntegrable_of_Icc hr.1
    have hI_mono : (∫ s in (0 : ℝ)..r, |EBar s|) ≤ I₁ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_of_all _ fun s ↦ abs_nonneg _) habs_int_T
    calc φ r = ‖∫ s in (0 : ℝ)..r, hivLinearizedField P d E u EBar s (δu s)‖ :=
          congrArg norm hint_eq
      _ ≤ ∫ s in (0 : ℝ)..r, ‖hivLinearizedField P d E u EBar s (δu s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, (max dMax 0 * M * |EBar s| + L * φ s) :=
          intervalIntegral.integral_mono_on hr.1
            ((hF_δu.norm.mono hsub_r).intervalIntegrable_of_Icc hr.1)
            ((habs_int_r.const_mul (max dMax 0 * M)).add (hφ_int_r.const_mul L)) hpt
      _ = max dMax 0 * M * (∫ s in (0 : ℝ)..r, |EBar s|) + L * ∫ s in (0 : ℝ)..r, φ s := by
          rw [intervalIntegral.integral_add (habs_int_r.const_mul _) (hφ_int_r.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ (max dMax 0 * M * I₁) + L * ∫ s in (0 : ℝ)..r, φ s := by
          gcongr
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hL_pos.le hφ_int_le t ht
  rw [sub_zero] at hgron
  have hexp_le : Real.exp (L * t) ≤ Real.exp (L * max T 0) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) hL_pos.le)
  have hM_eq : max M 0 = M := max_eq_left hM_pos.le
  calc φ t ≤ (max dMax 0 * M * I₁) * Real.exp (L * t) := hgron
    _ ≤ (max dMax 0 * max M 0 * Real.exp (L * max T 0)) * I₁ := by
        rw [hM_eq]
        have hmul : (max dMax 0 * M * I₁) * Real.exp (L * t) ≤
            (max dMax 0 * M * I₁) * Real.exp (L * max T 0) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        linarith
    _ ≤ forwardL1LipConst P dMax u₀ T * I₁ := by
        unfold forwardL1LipConst
        nlinarith [hI₁_nn]

/-- Uniform $L^2$-to-$L^\infty$ operator bound on `forwardSensitivity` across continuous controls
$E$ taking values in $[0, 11]$. -/
theorem norm_forwardSensitivity_le_l2 (P : HIVRates) [IsPhysiologicalRates P] {T dMax : ℝ}
    (hT : 0 ≤ T) {d E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hd_max : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax)
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_mem : ∀ s ∈ Set.Icc 0 T, E s ∈ Set.Icc (0 : ℝ) 11)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardSensitivity P d E EBar u₀ T t‖ ≤
      forwardL2LipConst P dMax u₀ T * Real.sqrt (∫ s in (0 : ℝ)..T, (EBar s) ^ 2) := by
  have hl1 := norm_forwardSensitivity_le_l1 P hT hd hd_max hE_cont hE_mem hEBar hu₀ ht
  have hcs := integral_abs_le_sqrt_mul_sqrt_sq hT hEBar
  have hC1_nn := (forwardL1LipConst_pos P dMax u₀ T).le
  have hT_eq : max T 0 = T := max_eq_left hT
  have hsqrt_nn : 0 ≤ Real.sqrt (∫ s in (0 : ℝ)..T, (EBar s) ^ 2) := Real.sqrt_nonneg _
  calc ‖forwardSensitivity P d E EBar u₀ T t‖
      ≤ forwardL1LipConst P dMax u₀ T *
          (Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, (EBar s) ^ 2)) :=
        hl1.trans (mul_le_mul_of_nonneg_left hcs hC1_nn)
    _ ≤ forwardL2LipConst P dMax u₀ T *
          Real.sqrt (∫ s in (0 : ℝ)..T, (EBar s) ^ 2) := by
        unfold forwardL2LipConst
        rw [hT_eq]
        nlinarith

/-- Exact algebraic decomposition of the Taylor remainder derivative into the homogeneous
linearized operator plus quadratic perturbation terms. -/
private lemma hiv_taylor_remainder_identity (P : HIVRates) (d E EBar : ℝ → ℝ) (u : ℝ → StateVec)
    (ε t : ℝ) (u_pert δu : StateVec) :
    hivVectorField P d (fun s ↦ E s + ε * EBar s) t u_pert -
        hivVectorField P d E t (u t) -
        ε • hivLinearizedField P d E u EBar t δu =
      hivLinearizedField P d E u (fun _ ↦ 0) t (u_pert - u t - ε • δu) +
        mkStateVec
          (-P.β₁ * (u_pert - u t) 0 * (u_pert - u t) 2)
          (P.β₁ * (u_pert - u t) 0 * (u_pert - u t) 2 - ε * d t * EBar t * (u_pert - u t) 1)
          (-P.β₂ * (u_pert - u t) 0 * (u_pert - u t) 2) := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring

private lemma norm_hiv_taylor_remainder_le (P : HIVRates) {d E EBar : ℝ → ℝ} {u : ℝ → StateVec}
    {ε s dMax M C_sup B : ℝ} (hC_sup : 0 ≤ C_sup) (hB : 0 ≤ B) (hdMax : 0 ≤ dMax)
    (hd : |d s| ≤ dMax) (hE : |E s| ≤ 11) (hEBar : |EBar s| ≤ B) (hu : ‖u s‖ ≤ M)
    {u_pert δu : StateVec} (hΔu : ‖u_pert - u s‖ ≤ C_sup * |ε|) :
    ‖hivVectorField P d (fun τ ↦ E τ + ε * EBar τ) s u_pert -
        hivVectorField P d E s (u s) -
        ε • hivLinearizedField P d E u EBar s δu‖ ≤
      ((2 * |P.β₁| + |P.β₂|) * C_sup ^ 2 + dMax * B * C_sup) * ε ^ 2 +
        hivLocalLipConst P dMax 11 M * ‖u_pert - u s - ε • δu‖ := by
  rw [hiv_taylor_remainder_identity]
  have hlin_zero : hivLinearizedField P d E u (fun _ ↦ 0) s (0 : StateVec) = 0 := by
    ext i; fin_cases i <;> simp [hivLinearizedField]
  have hlin_le : ‖hivLinearizedField P d E u (fun _ ↦ 0) s (u_pert - u s - ε • δu)‖ ≤
      hivLocalLipConst P dMax 11 M * ‖u_pert - u s - ε • δu‖ := by
    have h := norm_hivLinearizedField_sub_le (EBar := fun _ ↦ 0) P hd hE hu
      (u_pert - u s - ε • δu) 0
    simpa [hlin_zero] using h
  have hΔ0 : |(u_pert - u s) 0| ≤ C_sup * |ε| := (coord_le_norm _ 0).trans hΔu
  have hΔ1 : |(u_pert - u s) 1| ≤ C_sup * |ε| := (coord_le_norm _ 1).trans hΔu
  have hΔ2 : |(u_pert - u s) 2| ≤ C_sup * |ε| := (coord_le_norm _ 2).trans hΔu
  have hΔ02 : |(u_pert - u s) 0 * (u_pert - u s) 2| ≤ C_sup ^ 2 * ε ^ 2 := by
    rw [abs_mul]
    calc |(u_pert - u s) 0| * |(u_pert - u s) 2| ≤ (C_sup * |ε|) * (C_sup * |ε|) :=
          mul_le_mul hΔ0 hΔ2 (abs_nonneg _) (mul_nonneg hC_sup (abs_nonneg ε))
      _ = C_sup ^ 2 * |ε| ^ 2 := by ring
      _ = C_sup ^ 2 * ε ^ 2 := by rw [sq_abs]
  have hc0 : |-P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2| ≤ |P.β₁| * (C_sup ^ 2 * ε ^ 2) := by
    have hneg : -P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2 =
        -(P.β₁ * ((u_pert - u s) 0 * (u_pert - u s) 2)) := by ring
    rw [hneg, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hΔ02 (abs_nonneg _)
  have hc2 : |-P.β₂ * (u_pert - u s) 0 * (u_pert - u s) 2| ≤ |P.β₂| * (C_sup ^ 2 * ε ^ 2) := by
    have hneg : -P.β₂ * (u_pert - u s) 0 * (u_pert - u s) 2 =
        -(P.β₂ * ((u_pert - u s) 0 * (u_pert - u s) 2)) := by ring
    rw [hneg, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hΔ02 (abs_nonneg _)
  have hc1_part : |ε * d s * EBar s * (u_pert - u s) 1| ≤ dMax * B * C_sup * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul]
    have hdB : |ε| * |d s| * |EBar s| ≤ |ε| * dMax * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg ε)) hEBar
        (abs_nonneg _) (mul_nonneg (abs_nonneg ε) hdMax)
    calc |ε| * |d s| * |EBar s| * |(u_pert - u s) 1| ≤ (|ε| * dMax * B) * (C_sup * |ε|) :=
          mul_le_mul hdB hΔ1 (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg ε) hdMax) hB)
      _ = dMax * B * C_sup * |ε| ^ 2 := by ring
      _ = dMax * B * C_sup * ε ^ 2 := by rw [sq_abs]
  have hc1 : |P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2 -
      ε * d s * EBar s * (u_pert - u s) 1| ≤
      |P.β₁| * (C_sup ^ 2 * ε ^ 2) + dMax * B * C_sup * ε ^ 2 := by
    have hab := abs_sub (P.β₁ * ((u_pert - u s) 0 * (u_pert - u s) 2))
      (ε * d s * EBar s * (u_pert - u s) 1)
    rw [abs_mul, ← mul_assoc] at hab
    linarith [mul_le_mul_of_nonneg_left hΔ02 (abs_nonneg P.β₁)]
  have hq_le : ‖mkStateVec (-P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2)
      (P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2 - ε * d s * EBar s * (u_pert - u s) 1)
      (-P.β₂ * (u_pert - u s) 0 * (u_pert - u s) 2)‖ ≤
      ((2 * |P.β₁| + |P.β₂|) * C_sup ^ 2 + dMax * B * C_sup) * ε ^ 2 := by
    have hsum := norm_le_sum_abs (mkStateVec (-P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2)
      (P.β₁ * (u_pert - u s) 0 * (u_pert - u s) 2 - ε * d s * EBar s * (u_pert - u s) 1)
      (-P.β₂ * (u_pert - u s) 0 * (u_pert - u s) 2))
    rw [mkStateVec_zero, mkStateVec_one, mkStateVec_two] at hsum
    linarith
  exact (norm_add_le _ _).trans (by linarith)

/-- Quadratic Taylor remainder estimate for the control-to-state map around any strictly positive
continuous control $E$ bounded above by $11$ on $[0, T]$ (covering every $E \in V_1(E^*)$ for
$E^* \in M_E$) in direction $\bar{E} \in C([0, T])$: for $|\varepsilon| \le \varepsilon_0$, the
perturbed control $E + \varepsilon \bar{E}$ remains strictly positive and bounded above by $12$,
and $\|u(E + \varepsilon \bar{E})(t) - u(E)(t) - \varepsilon\,\delta u(t)\| \le C \varepsilon^2$
uniformly on $[0, T]$. -/
theorem exists_quadratic_remainder_forwardTrajectory (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 ≤ T) {d E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_pos : ∀ s ∈ Set.Icc 0 T, 0 < E s)
    (hE_upper : ∀ s ∈ Set.Icc 0 T, E s ≤ 11) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, |ε| ≤ ε₀ →
      (∀ s ∈ Set.Icc 0 T, 0 < E s + ε * EBar s ∧ E s + ε * EBar s ≤ 12) ∧
        ∀ t ∈ Set.Icc 0 T,
          ‖forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T t -
              forwardTrajectory P d E u₀ T t -
              ε • forwardSensitivity P d E EBar u₀ T t‖ ≤ C * ε ^ 2 := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hT⟩ hE_cont
  have hδ_pos : 0 < E s₀ := hE_pos s₀ hs₀
  have hδ_le : ∀ s ∈ Set.Icc 0 T, E s₀ ≤ E s := isMinOn_iff.1 hmin
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hEBar
  obtain ⟨d₀, hd₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.1
  let B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have h2B_pos : 0 < 2 * B := mul_pos zero_lt_two hB_pos
  have hEBar_le : ∀ s ∈ Set.Icc 0 T, |EBar s| ≤ B := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hB₀ s hs).trans (le_max_left B₀ 1)
  let dMax := max d₀ 1
  have hdMax_pos : 0 < dMax := lt_of_lt_of_le zero_lt_one (le_max_right d₀ 1)
  have hd_le : ∀ s ∈ Set.Icc 0 T, d s ≤ dMax := fun s hs ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hd₀ s hs).trans (le_max_left d₀ 1))
  let ε₀ : ℝ := min (E s₀ / (2 * B)) (1 / (2 * B))
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hδ_pos h2B_pos) (div_pos zero_lt_one h2B_pos)
  have hK_lin_pos : 0 < hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) :=
    hivLocalLipConst_pos P dMax 11 (hivStateBound P u₀ T)
  let C_sup := forwardSupLipConst P dMax u₀ T * B
  have hC_sup_pos : 0 < C_sup := mul_pos (forwardSupLipConst_pos P dMax u₀ T) hB_pos
  let C_quad := (2 * |P.β₁| + |P.β₂|) * C_sup ^ 2 + dMax * B * C_sup
  have hC_quad_nn : 0 ≤ C_quad := add_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (abs_nonneg _))
      (sq_nonneg C_sup))
    (mul_nonneg (mul_nonneg hdMax_pos.le hB_pos.le) hC_sup_pos.le)
  let C := T * C_quad * Real.exp (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) * T) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hT hC_quad_nn) (Real.exp_pos _).le) zero_lt_one
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun ε hε ↦ ?_⟩
  have hpert_bounds : ∀ s ∈ Set.Icc 0 T, 0 < E s + ε * EBar s ∧ E s + ε * EBar s ≤ 12 := by
    intro s hs
    have hpert_δ : |ε * EBar s| ≤ E s₀ / 2 := by
      rw [abs_mul]
      calc |ε| * |EBar s| ≤ (E s₀ / (2 * B)) * B :=
            mul_le_mul (hε.trans (min_le_left _ _)) (hEBar_le s hs)
              (abs_nonneg _) (div_nonneg hδ_pos.le h2B_pos.le)
        _ = E s₀ / 2 := by field_simp [hB_pos.ne']
    have hpert_half : |ε * EBar s| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |ε| * |EBar s| ≤ (1 / (2 * B)) * B :=
            mul_le_mul (hε.trans (min_le_right _ _)) (hEBar_le s hs)
              (abs_nonneg _) (div_nonneg zero_le_one h2B_pos.le)
        _ = 1 / 2 := by field_simp [hB_pos.ne']
    exact ⟨by linarith [hδ_le s hs, neg_le_of_abs_le hpert_δ],
      by linarith [hE_upper s hs, le_of_abs_le hpert_half]⟩
  refine ⟨hpert_bounds, fun t ht ↦ ?_⟩
  have hE_ε_cont : ContinuousOn (fun s ↦ E s + ε * EBar s) (Set.Icc 0 T) :=
    hE_cont.add (continuousOn_const.mul hEBar)
  have hE_ε_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s + ε * EBar s :=
    fun s hs ↦ (hpert_bounds s hs).1.le
  have hE_ε_twelve : ∀ s ∈ Set.Icc 0 T, E s + ε * EBar s ∈ Set.Icc (0 : ℝ) 12 :=
    fun s hs ↦ ⟨(hpert_bounds s hs).1.le, (hpert_bounds s hs).2⟩
  have hE_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s := fun s hs ↦ (hE_pos s hs).le
  have hE_twelve : ∀ s ∈ Set.Icc 0 T, E s ∈ Set.Icc (0 : ℝ) 12 :=
    fun s hs ↦ ⟨(hE_pos s hs).le, (hE_upper s hs).trans (by norm_num)⟩
  have hsol_u := isForwardSolution_forwardTrajectory P hT hd hE_cont hE_nn hu₀
  have hsol_uε := isForwardSolution_forwardTrajectory P hT hd hE_ε_cont hE_ε_nn hu₀
  have hr_cont : ContinuousOn
      (fun s ↦ ‖forwardTrajectory P d (fun τ ↦ E τ + ε * EBar τ) u₀ T s -
          forwardTrajectory P d E u₀ T s -
          ε • forwardSensitivity P d E EBar u₀ T s‖) (Set.Icc 0 T) :=
    ((hsol_uε.continuousOn.sub hsol_u.continuousOn).sub
      ((continuousOn_forwardSensitivity P d E EBar u₀ T).const_smul ε)).norm
  have hΔu_le : ∀ s ∈ Set.Icc 0 T,
      ‖forwardTrajectory P d (fun τ ↦ E τ + ε * EBar τ) u₀ T s -
          forwardTrajectory P d E u₀ T s‖ ≤ C_sup * |ε| := by
    intro s hs
    have hsup := norm_forwardTrajectory_sub_le_sup_twelve P (δ := B * |ε|) hT hd hd_le
      hE_ε_cont hE_ε_twelve hE_cont hE_twelve (mul_nonneg hB_pos.le (abs_nonneg ε))
      (fun τ hτ ↦ by
        rw [add_sub_cancel_left, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hEBar_le τ hτ) (abs_nonneg ε))
      hu₀ hs
    calc ‖forwardTrajectory P d (fun τ ↦ E τ + ε * EBar τ) u₀ T s -
            forwardTrajectory P d E u₀ T s‖
        ≤ forwardSupLipConst P dMax u₀ T * (B * |ε|) := hsup
      _ = C_sup * |ε| := (mul_assoc _ B |ε|).symm
  have hr_int_le : ∀ τ ∈ Set.Icc 0 T,
      ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T τ -
          forwardTrajectory P d E u₀ T τ -
          ε • forwardSensitivity P d E EBar u₀ T τ‖ ≤
        (T * C_quad * ε ^ 2) + hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) *
          ∫ s in (0 : ℝ)..τ,
            ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s -
                forwardTrajectory P d E u₀ T s -
                ε • forwardSensitivity P d E EBar u₀ T s‖ := by
    intro τ hτ
    have hsub_τ : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hτ.2
    have hF_u := continuousOn_hivVectorField_along P hd.1 hE_cont hsol_u.continuousOn
    have hF_uε := continuousOn_hivVectorField_along P hd.1 hE_ε_cont hsol_uε.continuousOn
    have hF_δu := continuousOn_hivLinearizedField_along P hd.1 hE_cont hsol_u.continuousOn hEBar
      (continuousOn_forwardSensitivity P d E EBar u₀ T)
    have hr_eq : forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T τ -
          forwardTrajectory P d E u₀ T τ -
          ε • forwardSensitivity P d E EBar u₀ T τ = ∫ s in (0 : ℝ)..τ,
        (hivVectorField P d (fun r ↦ E r + ε * EBar r) s
            (forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s) -
          hivVectorField P d E s (forwardTrajectory P d E u₀ T s) -
          ε • hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar s
            (forwardSensitivity P d E EBar u₀ T s)) := by
      have heq_u := hsol_u.eq_add_integral hd.1 hE_cont hτ
      have heq_uε := hsol_uε.eq_add_integral hd.1 hE_ε_cont hτ
      have heq_δu := forwardSensitivity_eq_integral P hd.1 hE_cont hEBar u₀ hτ
      have hi1 := (hF_uε.mono hsub_τ).intervalIntegrable_of_Icc (μ := volume) hτ.1
      have hi2 := (hF_u.mono hsub_τ).intervalIntegrable_of_Icc (μ := volume) hτ.1
      have hi3 := ((hF_δu.const_smul ε).mono hsub_τ).intervalIntegrable_of_Icc (μ := volume) hτ.1
      rw [heq_uε, heq_u, heq_δu, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_sub hi1 hi2]
      exact (intervalIntegral.integral_sub (hi1.sub hi2) hi3).symm
    have hpt : ∀ s ∈ Set.Icc 0 τ,
        ‖hivVectorField P d (fun r ↦ E r + ε * EBar r) s
            (forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s) -
          hivVectorField P d E s (forwardTrajectory P d E u₀ T s) -
          ε • hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar s
            (forwardSensitivity P d E EBar u₀ T s)‖ ≤
          C_quad * ε ^ 2 + hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) *
            ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s -
                forwardTrajectory P d E u₀ T s -
                ε • forwardSensitivity P d E EBar u₀ T s‖ := fun s hs ↦
      norm_hiv_taylor_remainder_le P hC_sup_pos.le hB_pos.le hdMax_pos.le
        (by rw [abs_of_pos (hd.2 s (hsub_τ hs))]; exact hd_le s (hsub_τ hs))
        (by rw [abs_of_nonneg (hE_nn s (hsub_τ hs))]; exact hE_upper s (hsub_τ hs))
        (hEBar_le s (hsub_τ hs))
        (norm_forwardTrajectory_le_of_nonneg P hT hd hE_cont hE_nn hu₀ (hsub_τ hs))
        (hΔu_le s (hsub_τ hs))
    have hint_rhs : IntervalIntegrable
        (fun s ↦ ‖hivVectorField P d (fun r ↦ E r + ε * EBar r) s
            (forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s) -
          hivVectorField P d E s (forwardTrajectory P d E u₀ T s) -
          ε • hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar s
            (forwardSensitivity P d E EBar u₀ T s)‖) volume 0 τ :=
      ((((hF_uε.sub hF_u).sub (hF_δu.const_smul ε)).norm).mono hsub_τ).intervalIntegrable_of_Icc
        hτ.1
    have hr_int_τ := (hr_cont.mono hsub_τ).intervalIntegrable_of_Icc (μ := volume) hτ.1
    have hK_int := hr_int_τ.const_mul (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T))
    calc ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T τ -
            forwardTrajectory P d E u₀ T τ -
            ε • forwardSensitivity P d E EBar u₀ T τ‖
        = ‖∫ s in (0 : ℝ)..τ,
            (hivVectorField P d (fun r ↦ E r + ε * EBar r) s
                (forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s) -
              hivVectorField P d E s (forwardTrajectory P d E u₀ T s) -
              ε • hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar s
                (forwardSensitivity P d E EBar u₀ T s))‖ := congrArg norm hr_eq
      _ ≤ ∫ s in (0 : ℝ)..τ,
            ‖hivVectorField P d (fun r ↦ E r + ε * EBar r) s
                (forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s) -
              hivVectorField P d E s (forwardTrajectory P d E u₀ T s) -
              ε • hivLinearizedField P d E (forwardTrajectory P d E u₀ T) EBar s
                (forwardSensitivity P d E EBar u₀ T s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hτ.1
      _ ≤ ∫ s in (0 : ℝ)..τ,
            (C_quad * ε ^ 2 + hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) *
              ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s -
                  forwardTrajectory P d E u₀ T s -
                  ε • forwardSensitivity P d E EBar u₀ T s‖) :=
          intervalIntegral.integral_mono_on hτ.1 hint_rhs
            ((intervalIntegrable_const (μ := volume)).add hK_int) hpt
      _ = τ * (C_quad * ε ^ 2) + hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) *
            ∫ s in (0 : ℝ)..τ,
              ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s -
                  forwardTrajectory P d E u₀ T s -
                  ε • forwardSensitivity P d E EBar u₀ T s‖ := by
          rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) hK_int,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul]
      _ ≤ (T * C_quad * ε ^ 2) + hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) *
            ∫ s in (0 : ℝ)..τ,
              ‖forwardTrajectory P d (fun r ↦ E r + ε * EBar r) u₀ T s -
                  forwardTrajectory P d E u₀ T s -
                  ε • forwardSensitivity P d E EBar u₀ T s‖ := by
          have hτT : τ * (C_quad * ε ^ 2) ≤ T * C_quad * ε ^ 2 := by
            rw [mul_assoc T]
            exact mul_le_mul_of_nonneg_right hτ.2 (mul_nonneg hC_quad_nn (sq_nonneg ε))
          exact add_le_add hτT le_rfl
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hr_cont hK_lin_pos.le hr_int_le t ht
  rw [sub_zero] at hgron
  have hexp_le : Real.exp (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) * t) ≤
      Real.exp (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK_lin_pos.le)
  calc ‖forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T t -
          forwardTrajectory P d E u₀ T t -
          ε • forwardSensitivity P d E EBar u₀ T t‖
      ≤ (T * C_quad * ε ^ 2) *
          Real.exp (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) * t) := hgron
    _ ≤ (T * C_quad * ε ^ 2) *
          Real.exp (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) * T) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (mul_nonneg hT hC_quad_nn) (sq_nonneg ε))
    _ = (T * C_quad * Real.exp (hivLocalLipConst P dMax 11 (hivStateBound P u₀ T) * T)) * ε ^ 2 :=
        by rw [mul_right_comm]
    _ ≤ C * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ε)

/-- Specialization of `exists_quadratic_remainder_forwardTrajectory` to admissible controls
$E \in M_E$, guaranteeing in addition $E(s) + \varepsilon \bar{E}(s) \in [1/2, 11]$ on $[0, T]$. -/
theorem exists_quadratic_remainder_forwardTrajectory_admissible (P : HIVRates)
    [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T) {d E EBar : ℝ → ℝ}
    (hd : IsAdmissibleDeathRate T d) (hE : E ∈ admissibleControlSet T)
    (hEBar : ContinuousOn EBar (Set.Icc 0 T)) {u₀ : StateVec}
    (hu₀ : IsAdmissibleInitState u₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, |ε| ≤ ε₀ →
      (∀ s ∈ Set.Icc 0 T, E s + ε * EBar s ∈ Set.Icc (1 / 2 : ℝ) 11) ∧
        ∀ t ∈ Set.Icc 0 T,
          ‖forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T t -
              forwardTrajectory P d E u₀ T t -
              ε • forwardSensitivity P d E EBar u₀ T t‖ ≤ C * ε ^ 2 := by
  obtain ⟨ε₁, hε₁_pos, C, hC_pos, hrem⟩ := exists_quadratic_remainder_forwardTrajectory P hT hd
    hE.1 (fun _ hs ↦ pos_of_mem_admissibleControlSet hE hs)
    (fun _ hs ↦ (le_ten_of_mem_admissibleControlSet hE hs).trans (by norm_num)) hEBar hu₀
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hEBar
  let B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  let ε₀ := min ε₁ (1 / (2 * B))
  refine ⟨ε₀, lt_min hε₁_pos (by positivity), C, hC_pos, fun ε hε ↦ ⟨fun s hs ↦ ?_, ?_⟩⟩
  · have hEs := hE.2 s hs
    have hEs_bar : |EBar s| ≤ B :=
      (by simpa [Real.norm_eq_abs] using hB₀ s hs : |EBar s| ≤ B₀).trans (le_max_left B₀ 1)
    have hpert : |ε * EBar s| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |ε| * |EBar s| ≤ (1 / (2 * B)) * B :=
            mul_le_mul (hε.trans (min_le_right _ _)) hEs_bar (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hB_pos.ne']
    exact ⟨by linarith [hEs.1, neg_le_of_abs_le hpert],
      by linarith [hEs.2, le_of_abs_le hpert]⟩
  · exact (hrem ε (hε.trans (min_le_left _ _))).2

/-- Exact Gâteaux differentiability at $\varepsilon = 0$ of the control-to-state map
$\varepsilon \mapsto \mathrm{forwardTrajectory}(P, d, E + \varepsilon \bar{E}, u_0, T)(t)$ with
derivative `forwardSensitivity P d E EBar u₀ T t`, for any strictly positive continuous control $E$
bounded above by $11$ on $[0, T]$. -/
theorem hasDerivAt_forwardTrajectory_control (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_pos : ∀ s ∈ Set.Icc 0 T, 0 < E s)
    (hE_upper : ∀ s ∈ Set.Icc 0 T, E s ≤ 11) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun ε : ℝ ↦ forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T t)
      (forwardSensitivity P d E EBar u₀ T t) 0 := by
  obtain ⟨ε₀, hε₀_pos, C, hC_pos, hrem⟩ :=
    exists_quadratic_remainder_forwardTrajectory P hT hd hE_cont hE_pos hE_upper hEBar hu₀
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hzero_ctrl : (fun s ↦ E s + (0 : ℝ) * EBar s) = E := by
    funext s
    simp
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  let δ := min ε₀ (c / C)
  have hδ_pos : 0 < δ := lt_min hε₀_pos (div_pos hc_pos hC_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε_ball
  have hε_lt : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
  have hε_ε₀ : |ε| ≤ ε₀ := hε_lt.le.trans (min_le_left _ _)
  have hε_c : C * |ε| ≤ c := by
    have : |ε| ≤ c / C := hε_lt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC_pos, mul_comm] at this
  have hbound := (hrem ε hε_ε₀).2 t ht
  simp only [zero_add, hzero_ctrl, Real.norm_eq_abs]
  calc ‖forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T t -
          forwardTrajectory P d E u₀ T t -
          ε • forwardSensitivity P d E EBar u₀ T t‖
      ≤ C * ε ^ 2 := hbound
    _ = (C * |ε|) * |ε| := by rw [← sq_abs]; ring
    _ ≤ c * |ε| := mul_le_mul_of_nonneg_right hε_c (abs_nonneg ε)

/-- Specialization of `hasDerivAt_forwardTrajectory_control` to admissible controls
$E \in M_E$. -/
theorem hasDerivAt_forwardTrajectory_control_admissible (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 ≤ T) {d E EBar : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE : E ∈ admissibleControlSet T) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun ε : ℝ ↦ forwardTrajectory P d (fun s ↦ E s + ε * EBar s) u₀ T t)
      (forwardSensitivity P d E EBar u₀ T t) 0 :=
  hasDerivAt_forwardTrajectory_control P hT hd hE.1
    (fun _ hs ↦ pos_of_mem_admissibleControlSet hE hs)
    (fun _ hs ↦ (le_ten_of_mem_admissibleControlSet hE hs).trans (by norm_num)) hEBar hu₀ ht

/-! ### 3. Clinical Benchmark Instantiation on the One-Year Horizon $[0, 363]$ -/

/-- Global existence, uniqueness, control admissibility, uniform norm bound, and strict compartment
positivity for the clinical baseline dataset (`table1Rates`, constant death rate `table1DeathRate`,
baseline unit immune response $E \equiv 1$, initial state `paperInitState`, and observation horizon
$T = 363$ days). -/
theorem table1_benchmark_forwardTrajectory :
    let d : ℝ → ℝ := fun _ ↦ table1DeathRate
    let E : ℝ → ℝ := fun _ ↦ 1
    let T : ℝ := 363
    let u : ℝ → StateVec := forwardTrajectory table1Rates d E paperInitState T
    IsAdmissibleDeathRate T d ∧
      E ∈ admissibleControlSet T ∧
      IsAdmissibleInitState paperInitState ∧
      IsForwardSolution table1Rates d E paperInitState T u ∧
      (∀ t ∈ Set.Icc 0 T, 0 < u t 0 ∧ 0 < u t 2 ∧ 0 < u t 0 + u t 1 ∧
        ‖u t‖ ≤ hivStateBound table1Rates paperInitState T) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < u t 1) := by
  intro d E T u
  have hT : (0 : ℝ) ≤ T := by norm_num [T]
  have hd : IsAdmissibleDeathRate T d := isAdmissibleDeathRate_const T table1DeathRate_pos
  have hE : E ∈ admissibleControlSet T :=
    const_mem_admissibleControlSet T ⟨le_rfl, by norm_num⟩
  have hu₀ : IsAdmissibleInitState paperInitState := isAdmissibleInitState_paperInitState
  have hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t :=
    fun _ ht ↦ (pos_of_mem_admissibleControlSet hE ht).le
  refine ⟨hd, hE, hu₀,
    isForwardSolution_forwardTrajectory table1Rates hT hd hE.1 hE_nn hu₀,
    fun t ht ↦ ⟨forwardTrajectory_zero_pos table1Rates hT hd hE.1 hE_nn hu₀ ht,
      forwardTrajectory_two_pos table1Rates hT hd hE.1 hE_nn hu₀ ht,
      forwardTrajectory_tcell_sum_pos table1Rates hT hd hE.1 hE_nn hu₀ ht,
      norm_forwardTrajectory_le table1Rates hT hd hE hu₀ ht⟩,
    fun t ht ↦ forwardTrajectory_one_pos table1Rates hd hE.1 hE_nn hu₀ ht⟩

end Papers.arxiv_2508_13123
