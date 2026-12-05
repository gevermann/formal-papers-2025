module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.RecoveryControllabilityGramian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimum-Energy Post-Outage Recovery Steering and Controllability Feasibility Ratio

Formalizes the finite-horizon minimum-energy recovery optimal control problem, closed-form optimal
steering law, Pythagorean optimality and uniqueness for piecewise-continuous $L^2$ controls,
available actuator energy and feasibility ratio $r_{\mathrm{e}} \ge 1$, discontinuous step-burn
witness, and forward-Gramian counterexample from Section 5.7 of `arXiv:2512.18984v1`
(`sections/experimental_results.tex`, `eq:recovery_bc`–`eq:rhoE_recovery`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_18984.ltvControlEnergy`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_nonneg`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_eq_zero_ae_iff`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_eq_zero_of_continuousAt`.
* `Papers.arxiv_2512_18984.ltvSteeringControl`,
  `Papers.arxiv_2512_18984.ltvMinEnergyControl`,
  `Papers.arxiv_2512_18984.continuousOn_ltvMinEnergyControl`,
  `Papers.arxiv_2512_18984.continuousAt_ltvMinEnergyControl`,
  `Papers.arxiv_2512_18984.integral_ltvSteeringControl_dotProduct`.
* `Papers.arxiv_2512_18984.ltvMinEnergyControl_steers_to_zero`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_minEnergyControl_eq`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_ge_minEnergy`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_eq_minEnergy_eq_of_continuousAt`.
* `Papers.arxiv_2512_18984.recoveryAvailableEnergy`,
  `Papers.arxiv_2512_18984.recoveryEnergyRatio`,
  `Papers.arxiv_2512_18984.ltvControlEnergy_le_availableEnergy_of_boxBound`,
  `Papers.arxiv_2512_18984.one_le_recoveryEnergyRatio_of_steering`.
* `Papers.arxiv_2512_18984.exists_piecewiseConst_steering_and_energy_witness`,
  `Papers.arxiv_2512_18984.ltvPaperForwardGramian`,
  `Papers.arxiv_2512_18984.ltvPaperForwardControl`,
  `Papers.arxiv_2512_18984.forward_gramian_counterexample`.

## Source correspondence

* `sections/experimental_results.tex`, §5.7 (`eq:gramian_continuous_recovery`, `eq:recovery_bc`,
  `eq:emin_recovery`, `eq:u_bound`, `eq:eavail_recovery`, `eq:rhoE_recovery`),
  `arXiv:2512.18984v1`.

## Formalization Notes

* Under the forward state-transition convention `(d/dt) Φ(t, s) = A_t Φ(t, s)`, `Φ(s, s) = I`
  (`eq:stm_def`), the forward-propagator Gramian printed in `eq:gramian_continuous_recovery`
  disagrees with the backward/adjoint controllability Gramian `ltvRecoveryGramian` whenever
  `A_t ≠ 0`. Theorem `forward_gramian_counterexample` demonstrates on `A = 1`, `B = 1` over
  `[0, 1]` with `ξ⁺ = 1` that `W_fwd ≠ W`, `(ξ⁺)ᵀ W_fwd⁻¹ ξ⁺ < E_min`, and the candidate
  forward-Gramian control fails to reach `0` at `t = 1` (see `README.md#formalization-notes`,
  §6).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section LTVMinEnergySteering

open scoped Matrix.Norms.L2Operator

/-- Continuous-time `L²` control energy `∫ t in τ₂..(τ₂ + Trec), ‖u(t)‖₂² dt` (`§5.7`). -/
noncomputable def ltvControlEnergy {m : ℕ} (τ₂ Trec : ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in τ₂..(τ₂ + Trec), u t ⬝ᵥ u t

/-- Definitional integral formula for `ltvControlEnergy`. -/
theorem ltvControlEnergy_def {m : ℕ} (τ₂ Trec : ℝ) (u : ℝ → Fin m → ℝ) :
    ltvControlEnergy τ₂ Trec u = ∫ t in τ₂..(τ₂ + Trec), u t ⬝ᵥ u t := by rfl

/-- On a zero-length horizon `Trec = 0`, `ltvControlEnergy` vanishes. -/
@[simp, grind =]
theorem ltvControlEnergy_zero_horizon {m : ℕ} (τ₂ : ℝ) (u : ℝ → Fin m → ℝ) :
    ltvControlEnergy τ₂ 0 u = 0 := by simp [ltvControlEnergy]

/-- Nonnegativity of `ltvControlEnergy` for `0 ≤ Trec`. -/
theorem ltvControlEnergy_nonneg {m : ℕ} (τ₂ : ℝ) {Trec : ℝ} (hT : 0 ≤ Trec)
    (u : ℝ → Fin m → ℝ) : 0 ≤ ltvControlEnergy τ₂ Trec u :=
  intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Zero `ltvControlEnergy` iff `u t = 0` almost everywhere on `(τ₂, τ₂ + Trec)`. -/
theorem ltvControlEnergy_eq_zero_ae_iff {m : ℕ} (τ₂ : ℝ) {Trec : ℝ} (hT : 0 ≤ Trec)
    {u : ℝ → Fin m → ℝ}
    (hu_l2 : IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume τ₂ (τ₂ + Trec)) :
    ltvControlEnergy τ₂ Trec u = 0 ↔
      ∀ᵐ t ∂(volume.restrict (Ioo τ₂ (τ₂ + Trec))), u t = 0 := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc τ₂ (τ₂ + Trec))] fun t ↦ u t ⬝ᵥ u t :=
    Filter.Eventually.of_forall fun t ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [ltvControlEnergy_def,
    intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle hnn hu_l2,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦ dotProduct_self_eq_zero)

private lemma ae_eq_implies_eq_of_continuousAt {m : ℕ} {a b : ℝ} {f g : ℝ → Fin m → ℝ}
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo a b)), f s = g s)
    {t : ℝ} (ht : t ∈ Ioo a b) (hf_at : ContinuousAt f t) (hg_at : ContinuousAt g t) :
    f t = g t := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hu1, hu2, hdisj⟩ := t2_separation hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1
    (Filter.inter_mem (isOpen_Ioo.mem_nhds ht)
      (Filter.inter_mem (hf_at.preimage_mem_nhds (hU₁.mem_nhds hu1))
        (hg_at.preimage_mem_nhds (hU₂.mem_nhds hu2))))
  have hvol_pos : 0 < (volume.restrict (Ioo a b)) (Metric.ball t r) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr fun s hs ↦ (hr_sub hs).1]
    exact Metric.measure_ball_pos volume t hr_pos
  have hsub : Metric.ball t r ⊆ {s | ¬ f s = g s} := fun s hs heq ↦
    Set.disjoint_left.mp hdisj (hr_sub hs).2.1 (heq ▸ (hr_sub hs).2.2)
  exact hvol_pos.ne' (measure_mono_null hsub (ae_iff.1 hae))

/-- Pointwise vanishing at every interior continuity point `t ∈ (τ₂, τ₂ + Trec)` whenever
`ltvControlEnergy = 0`. -/
theorem ltvControlEnergy_eq_zero_of_continuousAt {m : ℕ} (τ₂ : ℝ) {Trec : ℝ} (hT : 0 ≤ Trec)
    {u : ℝ → Fin m → ℝ}
    (hu_l2 : IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume τ₂ (τ₂ + Trec))
    (h0 : ltvControlEnergy τ₂ Trec u = 0)
    {t : ℝ} (ht : t ∈ Ioo τ₂ (τ₂ + Trec)) (hu_at : ContinuousAt u t) :
    u t = 0 :=
  ae_eq_implies_eq_of_continuousAt ((ltvControlEnergy_eq_zero_ae_iff τ₂ hT hu_l2).mp h0)
    ht hu_at continuousAt_const

/-- Multiplier-parameterized LTV steering control `u_η(t) = -B(t)ᵀ Φ(τ₂, t)ᵀ η`. -/
noncomputable def ltvSteeringControl {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) (η : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  -((clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η))

/-- Definitional formula for `ltvSteeringControl`. -/
theorem ltvSteeringControl_def {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) (η : Fin n → ℝ) (t : ℝ) :
    ltvSteeringControl A B τ₂ η t =
      -((clmToMatrix (B t))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η)) := by rfl

/-- At zero multiplier `η = 0`, `ltvSteeringControl` vanishes identically. -/
@[simp, grind =]
theorem ltvSteeringControl_zero {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ t : ℝ) : ltvSteeringControl A B τ₂ 0 t = 0 := by simp [ltvSteeringControl]

/-- Minimum-energy recovery control `u*(t) = -B(t)ᵀ Φ(τ₂, t)ᵀ W(τ₂, Trec)⁻¹ ξ⁺` (`§5.7`). -/
noncomputable def ltvMinEnergyControl {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) (ξPlus : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  ltvSteeringControl A B τ₂ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus) t

/-- Definitional formula for `ltvMinEnergyControl`. -/
theorem ltvMinEnergyControl_def {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) (ξPlus : Fin n → ℝ) (t : ℝ) :
    ltvMinEnergyControl A B τ₂ Trec ξPlus t =
      -((clmToMatrix (B t))ᵀ *ᵥ
        ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus))) := by rfl

/-- For zero post-outage deviation `ξPlus = 0`, `ltvMinEnergyControl` vanishes identically. -/
@[simp, grind =]
theorem ltvMinEnergyControl_zero {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec t : ℝ) : ltvMinEnergyControl A B τ₂ Trec 0 t = 0 := by simp [ltvMinEnergyControl]

/-- Local continuity of `ltvSteeringControl A B τ₂ η` on `[τ₂, τ₂ + Trec]`. -/
theorem continuousOn_ltvSteeringControl {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_cont : ContinuousOn B (Icc τ₂ (τ₂ + Trec))) (η : Fin n → ℝ) :
    ContinuousOn (ltvSteeringControl A B τ₂ η) (Icc τ₂ (τ₂ + Trec)) :=
  (continuousOn_ltvAdjointMulVec hT hA_meas hA_norm hB_cont η).neg

/-- Local continuity of `ltvMinEnergyControl A B τ₂ Trec ξPlus` on `[τ₂, τ₂ + Trec]`. -/
theorem continuousOn_ltvMinEnergyControl {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_cont : ContinuousOn B (Icc τ₂ (τ₂ + Trec))) (ξPlus : Fin n → ℝ) :
    ContinuousOn (ltvMinEnergyControl A B τ₂ Trec ξPlus) (Icc τ₂ (τ₂ + Trec)) :=
  continuousOn_ltvSteeringControl hT hA_meas hA_norm hB_cont _

private lemma continuous_matrix_mul_fin {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦
    ∑ k : Fin b, p.1 i k * p.2 k j)
  fun_prop

/-- Pointwise continuity of `ltvMinEnergyControl` at any interior continuity point of `B`. -/
theorem continuousAt_ltvMinEnergyControl {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (ξPlus : Fin n → ℝ) {t : ℝ} (ht : t ∈ Ioo τ₂ (τ₂ + Trec)) (hB_at : ContinuousAt B t) :
    ContinuousAt (ltvMinEnergyControl A B τ₂ Trec ξPlus) t := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  let η : Fin n → ℝ := (ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus
  let ev : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun M ↦ -(Mᵀ *ᵥ η)
      map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mulVec, neg_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
  have heq : ltvMinEnergyControl A B τ₂ Trec ξPlus =
      fun s ↦ ev (ltvPropagatorMat A τ₂ s * clmToMatrix (B s)) := by
    ext s i; simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, ltvMinEnergyControl_def, η,
      Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]
  have hΦ_at : ContinuousAt (fun s ↦ ltvPropagatorMat A τ₂ s) t :=
    (continuousOn_ltvPropagatorMat_right hle hA_meas hA_norm
      (left_mem_Icc.mpr hle)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hB_mat_at : ContinuousAt (fun s ↦ clmToMatrix (B s)) t :=
    (continuous_clmToMatrix (m := m) (n := n)).continuousAt.comp hB_at
  exact ev.continuous_of_finiteDimensional.continuousAt.comp
    (continuous_matrix_mul_fin.continuousAt.comp (hΦ_at.prodMk hB_mat_at))

/-- Adjoint pairing identity: `∫ t in τ₂..(τ₂ + Trec), u_η(t) ⬝ᵥ v(t) dt =
-(η ⬝ᵥ ∫ t in τ₂..(τ₂ + Trec), Φ(τ₂, t) B(t) v(t) dt)`. -/
theorem integral_ltvSteeringControl_dotProduct {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (η : Fin n → ℝ) {v : ℝ → Fin m → ℝ}
    (hBv_int : IntervalIntegrable (fun s ↦ B s (v s)) volume τ₂ (τ₂ + Trec)) :
    (∫ t in τ₂..(τ₂ + Trec), ltvSteeringControl A B τ₂ η t ⬝ᵥ v t) =
      -(η ⬝ᵥ ∫ t in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A τ₂ t (B t (v t))) := by
  let fη : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ -(η ⬝ᵥ z)
      map_add' := fun _ _ ↦ by rw [dotProduct_add, neg_add]
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hcomm := fη.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_propagator_apply_of_int hT hA_meas hA_norm hBv_int)
  change _ = fη.toContinuousLinearMap
    (∫ t in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A τ₂ t (B t (v t)))
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change ltvSteeringControl A B τ₂ η t ⬝ᵥ v t =
    -(η ⬝ᵥ ODE.l1LinearPropagator A τ₂ t (B t (v t)))
  rw [ltvSteeringControl_def, neg_dotProduct, ← clmToMatrix_mulVec (B t) (v t),
    ← ltvPropagatorMat_mulVec A τ₂ t, dotProduct_comm _ (v t), Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm ((ltvPropagatorMat A τ₂ t)ᵀ *ᵥ η) _, Matrix.dotProduct_transpose_mulVec]

private lemma norm_sq_le_dotProduct_self {m : ℕ} (v : Fin m → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hpi : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro i
    rw [Real.le_sqrt (norm_nonneg _) hnn, Real.norm_eq_abs, sq_abs, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (v ⬝ᵥ v)) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hpi 2
    _ = v ⬝ᵥ v := Real.sq_sqrt hnn

private lemma intervalIntegrable_B_apply_of_l2 {n m : ℕ}
    {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)} {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    {u : ℝ → Fin m → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hu_l2 : IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume τ₂ (τ₂ + Trec)) :
    IntervalIntegrable (fun s ↦ B s (u s)) volume τ₂ (τ₂ + Trec) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hB_iv : IntervalIntegrable (fun s ↦ ‖B s‖ ^ 2) volume τ₂ (τ₂ + Trec) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hB_sq
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle] at hB_iv hu_l2 ⊢
  refine (hB_iv.add hu_l2).mono'
    (Continuous.comp_aestronglyMeasurable
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin m → ℝ) (F := Fin n → ℝ)).continuous
      (hB_meas.prodMk hu_meas)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
  have hu_sq : ‖u s‖ ^ 2 ≤ u s ⬝ᵥ u s := norm_sq_le_dotProduct_self (u s)
  have h2ab : ‖B s‖ * ‖u s‖ ≤ ‖B s‖ ^ 2 + ‖u s‖ ^ 2 := by
    nlinarith [sq_nonneg (‖B s‖ - ‖u s‖), norm_nonneg (B s), norm_nonneg (u s)]
  calc ‖B s (u s)‖ ≤ ‖B s‖ * ‖u s‖ := (B s).le_opNorm _
    _ ≤ ‖B s‖ ^ 2 + u s ⬝ᵥ u s := by linarith

private lemma intervalIntegrable_dotProduct_of_l2 {m : ℕ}
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Fin m → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hf_l2 : IntervalIntegrable (fun t ↦ f t ⬝ᵥ f t) volume a b)
    (hg_l2 : IntervalIntegrable (fun t ↦ g t ⬝ᵥ g t) volume a b) :
    IntervalIntegrable (fun t ↦ f t ⬝ᵥ g t) volume a b := by
  have hcont : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
    change Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∑ i : Fin m, p.1 i * p.2 i); fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hf_l2 hg_l2 ⊢
  refine ((hf_l2.add hg_l2).const_mul (Fintype.card (Fin m) : ℝ)).mono'
    (hcont.comp_aestronglyMeasurable (hf_meas.prodMk hg_meas)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
  have hf_sq : ‖f t‖ ^ 2 ≤ f t ⬝ᵥ f t := norm_sq_le_dotProduct_self (f t)
  have hg_sq : ‖g t‖ ^ 2 ≤ g t ⬝ᵥ g t := norm_sq_le_dotProduct_self (g t)
  rw [Real.norm_eq_abs]
  calc |f t ⬝ᵥ g t| ≤ ∑ i : Fin m, |f t i * g t i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (‖f t‖ ^ 2 + ‖g t‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
        have hfi := norm_le_pi_norm (f t) i; have hgi := norm_le_pi_norm (g t) i
        rw [Real.norm_eq_abs] at hfi hgi
        nlinarith [sq_nonneg (‖f t‖ - ‖g t‖), abs_nonneg (f t i), abs_nonneg (g t i)]
    _ = (Fintype.card (Fin m) : ℝ) * (‖f t‖ ^ 2 + ‖g t‖ ^ 2) := by simp [nsmul_eq_mul]; ring
    _ ≤ (Fintype.card (Fin m) : ℝ) * (f t ⬝ᵥ f t + g t ⬝ᵥ g t) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma aestronglyMeasurable_and_l2_minEnergyControl {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec))) (ξPlus : Fin n → ℝ) :
    AEStronglyMeasurable (ltvMinEnergyControl A B τ₂ Trec ξPlus)
        (volume.restrict (Icc τ₂ (τ₂ + Trec))) ∧
      IntervalIntegrable (fun t ↦
        ltvMinEnergyControl A B τ₂ Trec ξPlus t ⬝ᵥ ltvMinEnergyControl A B τ₂ Trec ξPlus t)
        volume τ₂ (τ₂ + Trec) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hΦ_cont := continuousOn_ltvPropagatorMat_right hle hA_meas hA_norm (left_mem_Icc.mpr hle)
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  let CΦ : ℝ := max MΦ 0; let Cn : ℝ := (Fintype.card (Fin n) : ℝ)
  let Cm : ℝ := (Fintype.card (Fin m) : ℝ)
  let η : Fin n → ℝ := (ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus
  let ev : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun M ↦ -(Mᵀ *ᵥ η)
      map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mulVec, neg_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
  let evCLM := ev.toContinuousLinearMap
  have heq : ltvMinEnergyControl A B τ₂ Trec ξPlus =
      fun s ↦ evCLM (ltvPropagatorMat A τ₂ s * clmToMatrix (B s)) := by
    ext s i; simp only [evCLM, LinearMap.coe_toContinuousLinearMap', ev, LinearMap.coe_mk,
      AddHom.coe_mk, ltvMinEnergyControl_def, η, Matrix.transpose_mul, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  let evB (i : Fin n) (j : Fin m) : ((Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun L ↦ clmToMatrix L i j
      map_add' := fun _ _ ↦ by simp [clmToMatrix_def, LinearMap.toMatrix'_apply]
      map_smul' := fun _ _ ↦ by simp [clmToMatrix_def, LinearMap.toMatrix'_apply] }
  let evΦ (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hB_entry : ∀ i j,
      AEStronglyMeasurable (fun s ↦ clmToMatrix (B s) i j)
        (volume.restrict (Icc τ₂ (τ₂ + Trec))) := fun i j ↦
    (evB i j).continuous_of_finiteDimensional.comp_aestronglyMeasurable hB_meas
  have hΦ_entry : ∀ i j,
      AEStronglyMeasurable (fun s ↦ ltvPropagatorMat A τ₂ s i j)
        (volume.restrict (Icc τ₂ (τ₂ + Trec))) := fun i j ↦
    ((evΦ i j).continuous_of_finiteDimensional.comp_continuousOn
      hΦ_cont).aestronglyMeasurable (μ := volume) measurableSet_Icc
  let ek (k : Fin m) : Fin m → ℝ := fun q ↦ if q = k then 1 else 0
  have hu_meas : AEStronglyMeasurable (ltvMinEnergyControl A B τ₂ Trec ξPlus)
      (volume.restrict (Icc τ₂ (τ₂ + Trec))) := by
    have hbasis : ltvMinEnergyControl A B τ₂ Trec ξPlus =
        ∑ k : Fin m, fun s : ℝ ↦ (ltvMinEnergyControl A B τ₂ Trec ξPlus s k) • ek k := by
      ext s q; simp [ek, Finset.sum_apply]
    rw [hbasis]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
      AEStronglyMeasurable.smul_const ?_ (ek k)
    have hcoord : (fun s : ℝ ↦ ltvMinEnergyControl A B τ₂ Trec ξPlus s k) =
        fun s : ℝ ↦ -(∑ i : Fin n, clmToMatrix (B s) i k *
          ∑ j : Fin n, ltvPropagatorMat A τ₂ s j i * η j) := by
      ext s
      change (-((clmToMatrix (B s))ᵀ *ᵥ ((ltvPropagatorMat A τ₂ s)ᵀ *ᵥ η))) k = _
      simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcoord]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hB_entry i k).mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hΦ_entry j i).mul_const (η j))).neg
  refine ⟨hu_meas, ?_⟩
  have hB_iv : IntervalIntegrable (fun s ↦ ‖B s‖ ^ 2) volume τ₂ (τ₂ + Trec) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hB_sq
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle] at hB_iv ⊢
  refine (hB_iv.const_mul (Cm * (‖evCLM‖ * CΦ * Cn) ^ 2)).mono' ?_ ?_
  · have hcont_dot : Continuous (fun v : Fin m → ℝ ↦ v ⬝ᵥ v) := by
      change Continuous (fun v : Fin m → ℝ ↦ ∑ i : Fin m, v i * v i); fun_prop
    exact hcont_dot.comp_aestronglyMeasurable hu_meas
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hu_bd : ‖ltvMinEnergyControl A B τ₂ Trec ξPlus s‖ ≤ ‖evCLM‖ * CΦ * Cn * ‖B s‖ := by
      rw [heq]
      calc ‖evCLM (ltvPropagatorMat A τ₂ s * clmToMatrix (B s))‖
          ≤ ‖evCLM‖ * ‖ltvPropagatorMat A τ₂ s * clmToMatrix (B s)‖ := evCLM.le_opNorm _
        _ ≤ ‖evCLM‖ * (‖ltvPropagatorMat A τ₂ s‖ * ‖clmToMatrix (B s)‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ‖evCLM‖ * (CΦ * (Cn * ‖B s‖)) := mul_le_mul_of_nonneg_left
            (mul_le_mul ((hMΦ s hs).trans (le_max_left _ _)) (norm_clmToMatrix_le (B s))
              (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
        _ = ‖evCLM‖ * CΦ * Cn * ‖B s‖ := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)]
    calc ltvMinEnergyControl A B τ₂ Trec ξPlus s ⬝ᵥ ltvMinEnergyControl A B τ₂ Trec ξPlus s
        ≤ ∑ _i : Fin m, ‖ltvMinEnergyControl A B τ₂ Trec ξPlus s‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := norm_le_pi_norm (ltvMinEnergyControl A B τ₂ Trec ξPlus s) i
            rw [Real.norm_eq_abs] at hi
            nlinarith [abs_nonneg (ltvMinEnergyControl A B τ₂ Trec ξPlus s i),
              sq_abs (ltvMinEnergyControl A B τ₂ Trec ξPlus s i)]
      _ = Cm * ‖ltvMinEnergyControl A B τ₂ Trec ξPlus s‖ ^ 2 := by simp [Cm, nsmul_eq_mul]
      _ ≤ Cm * (‖evCLM‖ * CΦ * Cn * ‖B s‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_bd 2) (Nat.cast_nonneg _)
      _ = Cm * (‖evCLM‖ * CΦ * Cn) ^ 2 * ‖B s‖ ^ 2 := by ring

private lemma intervalIntegrable_B_minEnergyControl {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec))) (ξPlus : Fin n → ℝ) :
    IntervalIntegrable (fun s ↦ B s (ltvMinEnergyControl A B τ₂ Trec ξPlus s))
      volume τ₂ (τ₂ + Trec) :=
  have ⟨hm, hl2⟩ :=
    aestronglyMeasurable_and_l2_minEnergyControl hT hA_meas hA_norm hB_meas hB_sq ξPlus
  intervalIntegrable_B_apply_of_l2 hT hB_meas hB_sq hm hl2

private lemma integral_propagator_minEnergyControl_eq_neg {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    (hW : (ltvRecoveryGramian A B τ₂ Trec).PosDef) (ξPlus : Fin n → ℝ) :
    (∫ s in τ₂..(τ₂ + Trec),
      ODE.l1LinearPropagator A τ₂ s (B s (ltvMinEnergyControl A B τ₂ Trec ξPlus s))) =
      -ξPlus := by
  let W := ltvRecoveryGramian A B τ₂ Trec; let η : Fin n → ℝ := W⁻¹ *ᵥ ξPlus
  let ev : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun M ↦ -(M *ᵥ η)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, neg_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  have hcomm := ev.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_ltvGramianIntegrand hT hA_meas hA_norm hB_meas hB_sq)
  have heq : (∫ s in τ₂..(τ₂ + Trec),
      ODE.l1LinearPropagator A τ₂ s (B s (ltvMinEnergyControl A B τ₂ Trec ξPlus s))) =
      ev.toContinuousLinearMap W := by
    dsimp only [W]; rw [ltvRecoveryGramian_def, ← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change ODE.l1LinearPropagator A τ₂ s
      (B s (ltvMinEnergyControl A B τ₂ Trec ξPlus s)) =
      -((ltvPropagatorMat A τ₂ s * clmToMatrix (B s) * (clmToMatrix (B s))ᵀ *
        (ltvPropagatorMat A τ₂ s)ᵀ) *ᵥ η)
    rw [ltvMinEnergyControl_def, ← clmToMatrix_mulVec (B s), ← ltvPropagatorMat_mulVec A τ₂ s,
      Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]; change -(W *ᵥ (W⁻¹ *ᵥ ξPlus)) = -ξPlus
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit), Matrix.one_mulVec]

/-- Exact zero-terminal steering (`eq:recovery_bc`): when `W.PosDef`, `ltvMinEnergyControl`
drives `ltvStateTrajectory` and every trajectory differentiable off a finite `F : Finset ℝ`
from `ξ τ₂ = ξPlus` to `ξ (τ₂ + Trec) = 0`. -/
theorem ltvMinEnergyControl_steers_to_zero {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    (hW : (ltvRecoveryGramian A B τ₂ Trec).PosDef) (ξPlus : Fin n → ℝ) :
    ltvStateTrajectory A B τ₂ ξPlus (ltvMinEnergyControl A B τ₂ Trec ξPlus) (τ₂ + Trec) = 0 ∧
      ∀ (ξ : ℝ → Fin n → ℝ) (F : Finset ℝ),
        ξ τ₂ = ξPlus → ContinuousOn ξ (Icc τ₂ (τ₂ + Trec)) →
        (∀ t ∈ Ioo τ₂ (τ₂ + Trec) \ (F : Set ℝ),
          HasDerivAt ξ
            (A t (ξ t) + B t (ltvMinEnergyControl A B τ₂ Trec ξPlus t)) t) →
        ξ (τ₂ + Trec) = 0 := by
  have hBuOpt_int := intervalIntegrable_B_minEnergyControl hT hA_meas hA_norm hB_meas hB_sq ξPlus
  have hint_eq :=
    integral_propagator_minEnergyControl_eq_neg hT hA_meas hA_norm hB_meas hB_sq hW ξPlus
  refine ⟨?_, fun ξ F hξ0 hξ_cont hξ_deriv ↦
    (ltv_steering_integral_eq_neg_iff hT hA_meas hA_norm hBuOpt_int hξ0 hξ_cont hξ_deriv).mpr
      hint_eq⟩
  rw [ltvStateTrajectory_eq_propagator_apply hT hA_meas hA_norm ξPlus hBuOpt_int
    (right_mem_Icc.mpr (by linarith)), hint_eq, add_neg_cancel, map_zero]

/-- Closed-form minimum recovery energy (`eq:emin_recovery`):
`ltvControlEnergy τ₂ Trec u_opt = ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus)`. -/
theorem ltvControlEnergy_minEnergyControl_eq {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    (hW : (ltvRecoveryGramian A B τ₂ Trec).PosDef) (ξPlus : Fin n → ℝ) :
    ltvControlEnergy τ₂ Trec (ltvMinEnergyControl A B τ₂ Trec ξPlus) =
      ξPlus ⬝ᵥ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus) := by
  have hBuOpt_int := intervalIntegrable_B_minEnergyControl hT hA_meas hA_norm hB_meas hB_sq ξPlus
  rw [ltvControlEnergy_def]
  change (∫ t in τ₂..(τ₂ + Trec),
    ltvSteeringControl A B τ₂ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus) t ⬝ᵥ _) = _
  rw [integral_ltvSteeringControl_dotProduct hT hA_meas hA_norm _ hBuOpt_int,
    integral_propagator_minEnergyControl_eq_neg hT hA_meas hA_norm hB_meas hB_sq hW ξPlus,
    dotProduct_neg, neg_neg, dotProduct_comm]

/-- Minimum-energy Pythagorean identity, optimality, and a.e. uniqueness (`§5.7`) for
piecewise-continuous $L^2$ steering controls `u` with trajectories differentiable off `F`. -/
theorem ltvControlEnergy_ge_minEnergy {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    (hW : (ltvRecoveryGramian A B τ₂ Trec).PosDef) (ξPlus : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hu_pc : IsPiecewiseContinuousOn u (Icc τ₂ (τ₂ + Trec)))
    (hu_l2 : IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume τ₂ (τ₂ + Trec))
    {ξ : ℝ → Fin n → ℝ} (hξ_init : ξ τ₂ = ξPlus)
    (hξ_cont : ContinuousOn ξ (Icc τ₂ (τ₂ + Trec))) {F : Finset ℝ}
    (hξ_deriv : ∀ t ∈ Ioo τ₂ (τ₂ + Trec) \ (F : Set ℝ),
      HasDerivAt ξ (A t (ξ t) + B t (u t)) t)
    (hξ_end : ξ (τ₂ + Trec) = 0) :
    let uOpt := ltvMinEnergyControl A B τ₂ Trec ξPlus
    let W := ltvRecoveryGramian A B τ₂ Trec
    ltvControlEnergy τ₂ Trec u = ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) + ltvControlEnergy τ₂ Trec (u - uOpt) ∧
      ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) ≤ ltvControlEnergy τ₂ Trec u ∧
      (ltvControlEnergy τ₂ Trec u = ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) ↔
        ∀ᵐ t ∂(volume.restrict (Ioo τ₂ (τ₂ + Trec))), u t = uOpt t) := by
  intro uOpt W
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hu_meas := IsPiecewiseContinuousOn.aestronglyMeasurable_of_Icc hu_pc
  have hBu_int := intervalIntegrable_B_apply_of_l2 hT hB_meas hB_sq hu_meas hu_l2
  have hBuOpt_int := intervalIntegrable_B_minEnergyControl hT hA_meas hA_norm hB_meas hB_sq ξPlus
  obtain ⟨huOpt_meas, huOpt_l2⟩ :=
    aestronglyMeasurable_and_l2_minEnergyControl hT hA_meas hA_norm hB_meas hB_sq ξPlus
  let w : ℝ → Fin m → ℝ := u - uOpt
  have hw_meas := hu_meas.sub huOpt_meas
  have hcross_int := intervalIntegrable_dotProduct_of_l2 hle hu_meas huOpt_meas hu_l2 huOpt_l2
  have hw_l2 : IntervalIntegrable (fun t ↦ w t ⬝ᵥ w t) volume τ₂ (τ₂ + Trec) := by
    have heq : (fun t ↦ w t ⬝ᵥ w t) =
        fun t ↦ u t ⬝ᵥ u t + uOpt t ⬝ᵥ uOpt t - (2 : ℝ) * (u t ⬝ᵥ uOpt t) := by
      ext t; simp only [w, Pi.sub_apply, sub_dotProduct, dotProduct_sub, dotProduct_comm (uOpt t)]
      ring
    rw [heq]; exact (hu_l2.add huOpt_l2).sub (hcross_int.const_mul 2)
  have hw_int : (∫ s in τ₂..(τ₂ + Trec), ODE.l1LinearPropagator A τ₂ s (B s (w s))) = 0 := by
    have hsub : (fun s ↦ ODE.l1LinearPropagator A τ₂ s (B s (w s))) =
        fun s ↦ ODE.l1LinearPropagator A τ₂ s (B s (u s)) -
          ODE.l1LinearPropagator A τ₂ s (B s (uOpt s)) := by ext s i; simp [w, map_sub]
    rw [hsub, intervalIntegral.integral_sub
        (intervalIntegrable_propagator_apply_of_int hT hA_meas hA_norm hBu_int)
        (intervalIntegrable_propagator_apply_of_int hT hA_meas hA_norm hBuOpt_int),
      (ltv_steering_integral_eq_neg_iff hT hA_meas hA_norm hBu_int hξ_init hξ_cont hξ_deriv).mp
        hξ_end,
      integral_propagator_minEnergyControl_eq_neg hT hA_meas hA_norm hB_meas hB_sq hW ξPlus,
      sub_self]
  have hBw_int : IntervalIntegrable (fun s ↦ B s (w s)) volume τ₂ (τ₂ + Trec) := by
    have hsub : (fun s ↦ B s (w s)) = fun s ↦ B s (u s) - B s (uOpt s) := by
      ext s i; simp [w, map_sub]
    rw [hsub]; exact hBu_int.sub hBuOpt_int
  have horth : (∫ t in τ₂..(τ₂ + Trec), uOpt t ⬝ᵥ w t) = 0 := by
    change (∫ t in τ₂..(τ₂ + Trec), ltvSteeringControl A B τ₂ (W⁻¹ *ᵥ ξPlus) t ⬝ᵥ w t) = 0
    rw [integral_ltvSteeringControl_dotProduct hT hA_meas hA_norm (W⁻¹ *ᵥ ξPlus) hBw_int,
      hw_int, dotProduct_zero, neg_zero]
  have hexpand : (fun t ↦ u t ⬝ᵥ u t) =
      fun t ↦ uOpt t ⬝ᵥ uOpt t + w t ⬝ᵥ w t + (2 : ℝ) * (uOpt t ⬝ᵥ w t) := by
    ext t; rw [show u t = uOpt t + w t by simp [w], add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (w t) (uOpt t)]; ring
  have h3 := intervalIntegrable_dotProduct_of_l2 hle huOpt_meas hw_meas huOpt_l2 hw_l2
  have hpyth : ltvControlEnergy τ₂ Trec u =
      ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) + ltvControlEnergy τ₂ Trec w := by
    rw [ltvControlEnergy_def, hexpand,
      intervalIntegral.integral_add (huOpt_l2.add hw_l2) (h3.const_mul 2),
      intervalIntegral.integral_add huOpt_l2 hw_l2, intervalIntegral.integral_const_mul,
      horth, mul_zero, add_zero, ← ltvControlEnergy_def τ₂ Trec uOpt,
      ltvControlEnergy_minEnergyControl_eq hT hA_meas hA_norm hB_meas hB_sq hW ξPlus]; rfl
  refine ⟨hpyth, ?_, ?_⟩
  · rw [hpyth]; exact le_add_of_nonneg_right (ltvControlEnergy_nonneg τ₂ hT w)
  · rw [hpyth, add_eq_left, ltvControlEnergy_eq_zero_ae_iff τ₂ hT hw_l2]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦ by simp [w, sub_eq_zero])

/-- Pointwise optimality uniqueness at any interior continuity point of `B` and `u` (`§5.7`). -/
theorem ltvControlEnergy_eq_minEnergy_eq_of_continuousAt {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    (hW : (ltvRecoveryGramian A B τ₂ Trec).PosDef) (ξPlus : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hu_pc : IsPiecewiseContinuousOn u (Icc τ₂ (τ₂ + Trec)))
    (hu_l2 : IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume τ₂ (τ₂ + Trec))
    {ξ : ℝ → Fin n → ℝ} (hξ_init : ξ τ₂ = ξPlus)
    (hξ_cont : ContinuousOn ξ (Icc τ₂ (τ₂ + Trec))) {F : Finset ℝ}
    (hξ_deriv : ∀ t ∈ Ioo τ₂ (τ₂ + Trec) \ (F : Set ℝ),
      HasDerivAt ξ (A t (ξ t) + B t (u t)) t)
    (hξ_end : ξ (τ₂ + Trec) = 0)
    (hE_eq : ltvControlEnergy τ₂ Trec u =
      ξPlus ⬝ᵥ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus))
    {t : ℝ} (ht : t ∈ Ioo τ₂ (τ₂ + Trec))
    (hB_at : ContinuousAt B t) (hu_at : ContinuousAt u t) :
    u t = ltvMinEnergyControl A B τ₂ Trec ξPlus t :=
  ae_eq_implies_eq_of_continuousAt
    (((ltvControlEnergy_ge_minEnergy hT hA_meas hA_norm hB_meas hB_sq hW ξPlus
      hu_pc hu_l2 hξ_init hξ_cont hξ_deriv hξ_end).2.2).mp hE_eq)
    ht hu_at (continuousAt_ltvMinEnergyControl hT hA_meas hA_norm ξPlus ht hB_at)

/-- Available recovery energy `E_ava(Trec) = Trec * ‖uBar‖₂²` (`eq:eavail_recovery`). -/
noncomputable def recoveryAvailableEnergy {m : ℕ} (Trec : ℝ) (uBar : Fin m → ℝ) : ℝ :=
  Trec * (uBar ⬝ᵥ uBar)

/-- Definitional formula for `recoveryAvailableEnergy`. -/
theorem recoveryAvailableEnergy_def {m : ℕ} (Trec : ℝ) (uBar : Fin m → ℝ) :
    recoveryAvailableEnergy Trec uBar = Trec * (uBar ⬝ᵥ uBar) := by rfl

/-- On a zero-length horizon `Trec = 0`, `recoveryAvailableEnergy` vanishes. -/
@[simp, grind =]
theorem recoveryAvailableEnergy_zero {m : ℕ} (uBar : Fin m → ℝ) :
    recoveryAvailableEnergy 0 uBar = 0 := by simp [recoveryAvailableEnergy]

/-- Controllability energy feasibility ratio `r_e = E_ava / E_min` (`eq:rhoE_recovery`). -/
noncomputable def recoveryEnergyRatio (Eava Emin : ℝ) : ℝ := Eava / Emin

/-- Definitional formula for `recoveryEnergyRatio`. -/
theorem recoveryEnergyRatio_def (Eava Emin : ℝ) :
    recoveryEnergyRatio Eava Emin = Eava / Emin := by rfl

/-- When available energy is `0`, `recoveryEnergyRatio` vanishes. -/
@[simp, grind =]
theorem recoveryEnergyRatio_zero_left (Emin : ℝ) :
    recoveryEnergyRatio 0 Emin = 0 := by simp [recoveryEnergyRatio]

private lemma dotProduct_le_of_boxBound {m : ℕ} {v uBar : Fin m → ℝ}
    (hb : ∀ i : Fin m, |v i| ≤ uBar i) : v ⬝ᵥ v ≤ uBar ⬝ᵥ uBar := by
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : v i * v i = |v i| ^ 2 := by rw [← sq, sq_abs]
  have hsq' : uBar i * uBar i = uBar i ^ 2 := (sq (uBar i)).symm
  rw [hsq, hsq']
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb i))).mpr (hb i)

private lemma intervalIntegrable_dotProduct_of_boxBound {m : ℕ} {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    {u : ℝ → Fin m → ℝ} (hu_pc : IsPiecewiseContinuousOn u (Icc τ₂ (τ₂ + Trec)))
    {uBar : Fin m → ℝ} (hbound : ∀ t ∈ Icc τ₂ (τ₂ + Trec), ∀ i : Fin m, |u t i| ≤ uBar i) :
    IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume τ₂ (τ₂ + Trec) := by
  have hle : τ₂ ≤ τ₂ + Trec := by linarith
  have hcont : Continuous (fun v : Fin m → ℝ ↦ v ⬝ᵥ v) := by
    change Continuous (fun v : Fin m → ℝ ↦ ∑ i : Fin m, v i * v i); fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
  refine (integrableOn_const (C := uBar ⬝ᵥ uBar) (hs := measure_Icc_lt_top.ne)).mono'
    (hcont.comp_aestronglyMeasurable
      (IsPiecewiseContinuousOn.aestronglyMeasurable_of_Icc hu_pc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hnn : 0 ≤ u t ⬝ᵥ u t := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u t i)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact dotProduct_le_of_boxBound (hbound t ht)

/-- Available-energy upper bound under elementwise box bounds (`eq:eavail_recovery`) for any
piecewise-continuous control. -/
theorem ltvControlEnergy_le_availableEnergy_of_boxBound {m : ℕ} {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    {u : ℝ → Fin m → ℝ} (hu_pc : IsPiecewiseContinuousOn u (Icc τ₂ (τ₂ + Trec)))
    {uBar : Fin m → ℝ} (hbound : ∀ t ∈ Icc τ₂ (τ₂ + Trec), ∀ i : Fin m, |u t i| ≤ uBar i) :
    ltvControlEnergy τ₂ Trec u ≤ recoveryAvailableEnergy Trec uBar := by
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_dotProduct_of_boxBound hT hu_pc hbound)
    (intervalIntegrable_const (c := uBar ⬝ᵥ uBar))
    (fun t ht ↦ dotProduct_le_of_boxBound (hbound t ht))
  simpa [ltvControlEnergy_def, recoveryAvailableEnergy_def, intervalIntegral.integral_const,
    smul_eq_mul] using hmono

/-- Feasibility ratio criterion (`eq:rhoE_recovery`): `1 ≤ recoveryEnergyRatio` whenever a
piecewise-continuous box-bounded control steers `ξPlus` to `0` on `[τ₂, τ₂ + Trec]`. -/
theorem one_le_recoveryEnergyRatio_of_steering {n m : ℕ}
    {A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    {τ₂ Trec : ℝ} (hT : 0 ≤ Trec)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₂ (τ₂ + Trec)))
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc τ₂ (τ₂ + Trec))))
    (hB_sq : IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc τ₂ (τ₂ + Trec)))
    (hW : (ltvRecoveryGramian A B τ₂ Trec).PosDef) (ξPlus : Fin n → ℝ)
    (hEmin_pos : 0 < ξPlus ⬝ᵥ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus))
    {u : ℝ → Fin m → ℝ} (hu_pc : IsPiecewiseContinuousOn u (Icc τ₂ (τ₂ + Trec)))
    {uBar : Fin m → ℝ} (hbound : ∀ t ∈ Icc τ₂ (τ₂ + Trec), ∀ i : Fin m, |u t i| ≤ uBar i)
    {ξ : ℝ → Fin n → ℝ} (hξ_init : ξ τ₂ = ξPlus)
    (hξ_cont : ContinuousOn ξ (Icc τ₂ (τ₂ + Trec))) {F : Finset ℝ}
    (hξ_deriv : ∀ t ∈ Ioo τ₂ (τ₂ + Trec) \ (F : Set ℝ),
      HasDerivAt ξ (A t (ξ t) + B t (u t)) t)
    (hξ_end : ξ (τ₂ + Trec) = 0) :
    1 ≤ recoveryEnergyRatio (recoveryAvailableEnergy Trec uBar)
      (ξPlus ⬝ᵥ ((ltvRecoveryGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus)) := by
  have hu_l2 := intervalIntegrable_dotProduct_of_boxBound hT hu_pc hbound
  have hge := (ltvControlEnergy_ge_minEnergy hT hA_meas hA_norm hB_meas hB_sq hW ξPlus
    hu_pc hu_l2 hξ_init hξ_cont hξ_deriv hξ_end).2.1
  rw [recoveryEnergyRatio_def, one_le_div hEmin_pos]
  exact hge.trans (ltvControlEnergy_le_availableEnergy_of_boxBound hT hu_pc hbound)

end LTVMinEnergySteering

section WitnessesAndCounterexamples

open scoped Matrix.Norms.L2Operator

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hnp ↦ (hnp h).elim

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma exp_smul_one_fin_one (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp c) := by
  have hsmul : c • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hsmul, Matrix.exp_diagonal]; congr 1; ext i
  change NormedSpace.exp (fun _ : Fin 1 ↦ c) i = Real.exp c
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hsum : Summable (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (fun _ : Fin 1 ↦ c) ^ k) :=
    (NormedSpace.expSeries_summable (𝕂 := ℝ) (fun _ : Fin 1 ↦ c)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq (fun _ : Fin 1 ↦ c) k
  have htsum := (ContinuousLinearMap.proj (R := ℝ) i : (Fin 1 → ℝ) →L[ℝ] ℝ).map_tsum hsum
  dsimp only [ContinuousLinearMap.proj_apply] at htsum; dsimp only; rw [htsum]
  exact tsum_congr fun k ↦ by simp

private lemma intervalIntegral_exp_mul_zero_one {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (c * t) = (Real.exp c - 1) / c := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul c).exp).div_const c |>.congr_deriv ?_
    dsimp only [id]; field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]; ring

private lemma intervalIntegral_smul_one_fin_one (c a b : ℝ) :
    ∫ t in a..b, Real.exp (c * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (∫ t in a..b, Real.exp (c * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let sc : ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
    { toFun := fun r ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      map_add' := fun _ _ ↦ add_smul _ _ 1
      map_smul' := fun _ _ ↦ mul_smul _ _ 1 }
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (c * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  exact sc.toContinuousLinearMap.intervalIntegral_comp_comm hint

private lemma ltvPropagatorMat_id_fin1 (t s : ℝ) :
    ltvPropagatorMat (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) t s =
      Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (t - s)) := by
  have hA_eq : (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) =
      fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin.toContinuousLinearMap := by
    ext _ x i; simp
  rw [hA_eq, ltvPropagatorMat_const, exp_smul_one_fin_one]

private lemma fin1_diag_mulVec_apply (a b : ℝ) :
    ((Matrix.diagonal (fun _ : Fin 1 ↦ a))ᵀ *ᵥ (b • (fun _ : Fin 1 ↦ (1 : ℝ)))) 0 = a * b := by
  simp [Matrix.mulVec, dotProduct]

private lemma ltvRecoveryGramian_id_fin1 :
    let A : ℝ → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let B : ℝ → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let W := ltvRecoveryGramian A B 0 1
    W = ((1 - Real.exp (-2)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ W.PosDef ∧
      W⁻¹ = ((1 - Real.exp (-2)) / 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      AEStronglyMeasurable A (volume.restrict (Icc (0 : ℝ) (0 + 1))) ∧
      IntegrableOn (fun τ ↦ ‖A τ‖) (Icc (0 : ℝ) (0 + 1)) ∧
      AEStronglyMeasurable B (volume.restrict (Icc (0 : ℝ) (0 + 1))) ∧
      IntegrableOn (fun τ ↦ ‖B τ‖ ^ 2) (Icc (0 : ℝ) (0 + 1)) := by
  intro A B W
  have hW_eq : W = ((1 - Real.exp (-2)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp [W]; rw [ltvRecoveryGramian_def, zero_add]
    have hcongr : (fun t : ℝ ↦ ltvPropagatorMat A 0 t * clmToMatrix (B t) *
        (clmToMatrix (B t))ᵀ * (ltvPropagatorMat A 0 t)ᵀ) =
        fun t : ℝ ↦ Real.exp ((-2 : ℝ) * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext t i j; fin_cases i; fin_cases j
      simp [A, B, ltvPropagatorMat_id_fin1 0 t, Matrix.mul_apply, ← Real.exp_add]; ring_nf
    rw [hcongr, intervalIntegral_smul_one_fin_one (-2) 0 1,
      intervalIntegral_exp_mul_zero_one (by norm_num : (-2 : ℝ) ≠ 0)]
    congr 1; ring
  have hexpm2_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hWval_pos : 0 < (1 - Real.exp (-2)) / 2 := by linarith
  have hW_inv : W⁻¹ = ((1 - Real.exp (-2)) / 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hW_eq]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp; linarith)
  exact ⟨hW_eq, by rw [hW_eq]; exact Matrix.PosDef.smul Matrix.PosDef.one hWval_pos, hW_inv,
    aestronglyMeasurable_const,
    integrableOn_const (C := ‖ContinuousLinearMap.id ℝ (Fin 1 → ℝ)‖)
      (hs := measure_Icc_lt_top.ne),
    aestronglyMeasurable_const,
    integrableOn_const (C := ‖ContinuousLinearMap.id ℝ (Fin 1 → ℝ)‖ ^ 2)
      (hs := measure_Icc_lt_top.ne)⟩

private lemma idFin1_minEnergyControl_apply (t : ℝ) :
    ltvMinEnergyControl (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 1 (fun _ ↦ 1) t 0 =
      -(Real.exp (0 - t) * ((1 - Real.exp (-2)) / 2)⁻¹) := by
  obtain ⟨_, _, hW_inv, _, _, _, _⟩ := ltvRecoveryGramian_id_fin1
  rw [ltvMinEnergyControl_def, hW_inv, ltvPropagatorMat_id_fin1 0 t, clmToMatrix_id,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.neg_apply, fin1_diag_mulVec_apply]

/-- Concrete discontinuous piecewise-constant finite-burn control witness (`§5.7`):
on `[0, 1]` with `A = 1`, `B = 1`, and `ξPlus = 1`, a half-horizon constant burn on `[0, 1/2)`
followed by coast on `[1/2, 1]` is discontinuous, belongs to `IsPiecewiseContinuousOn`, steers
`ξ(0) = 1` to `ξ(1) = 0`, incurs strictly more energy than `ltvMinEnergyControl`, and achieves
`1 ≤ recoveryEnergyRatio` under box bound `uBar = 3`. -/
theorem exists_piecewiseConst_steering_and_energy_witness :
    let A : ℝ → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let B : ℝ → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let ξPlus : Fin 1 → ℝ := fun _ ↦ 1
    let c : ℝ := -(Real.exp (1 / 2) / (Real.exp (1 / 2) - 1))
    let u : ℝ → Fin 1 → ℝ := fun t _ ↦ if t < 1 / 2 then c else 0
    let ξ : ℝ → Fin 1 → ℝ := fun t _ ↦
      if t < 1 / 2 then Real.exp t + c * (Real.exp t - 1) else 0
    let uBar : Fin 1 → ℝ := fun _ ↦ 3
    let W := ltvRecoveryGramian A B 0 1
    ¬ ContinuousOn u (Icc 0 1) ∧ IsPiecewiseContinuousOn u (Icc 0 1) ∧
      ξ 0 = ξPlus ∧ ContinuousOn ξ (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) (0 + 1) \ ({1 / 2} : Finset ℝ),
        HasDerivAt ξ (A t (ξ t) + B t (u t)) t) ∧
      ξ (0 + 1) = 0 ∧ ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) < ltvControlEnergy 0 1 u ∧
      1 ≤ recoveryEnergyRatio (recoveryAvailableEnergy 1 uBar) (ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus)) := by
  intro A B ξPlus c u ξ uBar W
  obtain ⟨_, hW_posdef, hW_inv, hA_meas, hA_norm, hB_meas, hB_sq⟩ := ltvRecoveryGramian_id_fin1
  have hexpm2_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hWval_pos : 0 < (1 - Real.exp (-2)) / 2 := by linarith
  have hexp12_gt : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hexp12_sub_pos : 0 < Real.exp (1 / 2) - 1 := by linarith
  have hc_ne : c ≠ 0 := by
    dsimp [c]; exact neg_ne_zero.mpr (div_ne_zero (Real.exp_pos _).ne' hexp12_sub_pos.ne')
  have hc_val : Real.exp (1 / 2) + c * (Real.exp (1 / 2) - 1) = 0 := by
    dsimp [c]; field_simp [hexp12_sub_pos.ne']; ring
  have hu_not_cont : ¬ ContinuousOn u (Icc 0 1) := by
    intro hcont
    have hwithin := ((continuous_apply (0 : Fin 1)).comp_continuousOn hcont) (1 / 2)
      ⟨by norm_num, by norm_num⟩
    rw [Metric.continuousWithinAt_iff] at hwithin
    obtain ⟨δ, hδ_pos, hδ⟩ := hwithin (|c| / 2) (half_pos (abs_pos.mpr hc_ne))
    let t₁ : ℝ := max (1 / 4) (1 / 2 - δ / 2)
    have ht₁_lt : t₁ < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hlt := hδ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_left _ _),
      ht₁_lt.le.trans (by norm_num)⟩ (by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : 1 / 2 - δ / 2 ≤ t₁ := le_max_right _ _
        linarith)
    change dist (u t₁ 0) (u (1 / 2) 0) < |c| / 2 at hlt
    have hu_t₁ : u t₁ 0 = c := ite_true_of ht₁_lt _ _
    have hu_12 : u (1 / 2) 0 = 0 := ite_false_of (lt_irrefl _) _ _
    rw [hu_t₁, hu_12, dist_zero_right, Real.norm_eq_abs] at hlt; linarith [abs_pos.mpr hc_ne]
  have hu_pc : IsPiecewiseContinuousOn u (Icc 0 1) := by
    refine ⟨({1 / 2} : Finset ℝ), continuousOn_pi.2 fun i t ht ↦ ?_⟩; fin_cases i
    simp only [Set.mem_sdiff, mem_Icc, Finset.mem_coe, Finset.mem_singleton] at ht
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · refine (continuousAt_const (y := c)).congr ?_ |>.continuousWithinAt
      filter_upwards [Iio_mem_nhds hlt] with r hr; exact (ite_true_of (mem_Iio.mp hr) _ _).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      exact (ite_false_of (not_lt.mpr (mem_Ioi.mp hr).le) _ _).symm
  have hξ_init : ξ 0 = ξPlus := by ext i; fin_cases i; simp [ξ, ξPlus]
  have hξ_cont : ContinuousOn ξ (Icc 0 1) := by
    refine continuousOn_pi.2 fun i ↦ ?_; fin_cases i
    have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
      ext t; simp only [mem_Icc, mem_union]
      exact ⟨fun h ↦ (le_or_gt t (1 / 2)).elim (fun ht ↦ .inl ⟨h.1, ht⟩)
          (fun ht ↦ .inr ⟨ht.le, h.2⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans (by norm_num)⟩)
          (fun h2 ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h2.1, h2.2⟩)⟩
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      ((Real.continuous_exp.add ((continuous_const (y := c)).mul
        (Real.continuous_exp.sub (continuous_const (y := (1 : ℝ)))))).continuousOn.congr
        fun t ht ↦ ?_)
      ((continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ ite_false_of (not_lt.mpr ht.1) _ _)
      isClosed_Icc isClosed_Icc
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · dsimp [ξ]; rw [ite_false_of (lt_irrefl _) _ _]; exact hc_val.symm
    · exact ite_true_of hlt _ _
  have hξ_deriv : ∀ t ∈ Ioo (0 : ℝ) (0 + 1) \ ({1 / 2} : Finset ℝ),
      HasDerivAt ξ (A t (ξ t) + B t (u t)) t := by
    intro t ht; simp only [Set.mem_sdiff, mem_Ioo, Finset.mem_coe, Finset.mem_singleton] at ht
    refine hasDerivAt_pi.2 fun i ↦ ?_; fin_cases i
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · refine (((Real.hasDerivAt_exp t).add
        (((Real.hasDerivAt_exp t).sub_const 1).const_mul c)).congr_of_eventuallyEq ?_
        ).congr_deriv ?_
      · filter_upwards [Iio_mem_nhds hlt] with r hr; exact ite_true_of (mem_Iio.mp hr) _ _
      · dsimp [A, B, ξ, u]; rw [ite_true_of hlt _ _, ite_true_of hlt _ _]; ring
    · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hgt] with r hr
        exact ite_false_of (not_lt.mpr (mem_Ioi.mp hr).le) _ _
      · dsimp [A, B, ξ, u]
        rw [ite_false_of (not_lt.mpr hgt.le) _ _, ite_false_of (not_lt.mpr hgt.le) _ _]
        simp
  have hξ_end : ξ (0 + 1) = 0 := by
    ext i; fin_cases i; dsimp [ξ]; exact ite_false_of (by norm_num) _ _
  have hbound : ∀ t ∈ Icc (0 : ℝ) (0 + 1), ∀ i : Fin 1, |u t i| ≤ uBar i := by
    intro t _ i; fin_cases i
    have hc_le3 : |c| ≤ 3 := by
      dsimp [c]; rw [abs_neg, abs_of_pos (div_pos (Real.exp_pos _) hexp12_sub_pos),
        div_le_iff₀ hexp12_sub_pos]; linarith
    dsimp [u, uBar]
    split_ifs with hlt
    · exact hc_le3
    · rw [abs_zero]; norm_num
  have hu_pc' : IsPiecewiseContinuousOn u (Icc 0 (0 + 1)) := by rw [zero_add]; exact hu_pc
  have hξ_cont' : ContinuousOn ξ (Icc 0 (0 + 1)) := by rw [zero_add]; exact hξ_cont
  have hu_l2 := intervalIntegrable_dotProduct_of_boxBound (τ₂ := 0) (Trec := 1) zero_le_one
    hu_pc' hbound
  have hge_all := ltvControlEnergy_ge_minEnergy (τ₂ := 0) (Trec := 1) zero_le_one
    hA_meas hA_norm hB_meas hB_sq hW_posdef ξPlus hu_pc' hu_l2 hξ_init hξ_cont' hξ_deriv hξ_end
  have hE_ne : ltvControlEnergy 0 1 u ≠ ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) := by
    intro hEq
    have hu_at34 : ContinuousAt u (3 / 4) := continuousAt_pi.2 fun i ↦ by
      fin_cases i; refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with r hr
      exact (ite_false_of (not_lt.mpr (mem_Ioi.mp hr).le) _ _).symm
    have hpt := ltvControlEnergy_eq_minEnergy_eq_of_continuousAt (τ₂ := 0) (Trec := 1) zero_le_one
      hA_meas hA_norm hB_meas hB_sq hW_posdef ξPlus hu_pc' hu_l2 hξ_init hξ_cont' hξ_deriv hξ_end
      hEq (t := 3 / 4) (by norm_num) continuousAt_const hu_at34
    have hcoord := congrFun hpt 0
    change u (3 / 4) 0 = _ at hcoord
    rw [idFin1_minEnergyControl_apply (3 / 4)] at hcoord
    dsimp [u] at hcoord; rw [ite_false_of (by norm_num) _ _] at hcoord
    have hprod_pos : 0 < Real.exp (0 - (3 / 4 : ℝ)) * ((1 - Real.exp (-2)) / 2)⁻¹ :=
      mul_pos (Real.exp_pos _) (inv_pos.mpr hWval_pos)
    linarith
  have hEmin_pos : 0 < ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) := by
    rw [hW_inv]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul, ξPlus, mul_one, one_mul]
    exact inv_pos.mpr hWval_pos
  exact ⟨hu_not_cont, hu_pc, hξ_init, hξ_cont, hξ_deriv, hξ_end,
    lt_of_le_of_ne hge_all.2.1 hE_ne.symm,
    one_le_recoveryEnergyRatio_of_steering (τ₂ := 0) (Trec := 1) zero_le_one
      hA_meas hA_norm hB_meas hB_sq hW_posdef ξPlus hEmin_pos hu_pc' hbound
      hξ_init hξ_cont' hξ_deriv hξ_end⟩

/-- The forward-propagator Gramian integral written in `eq:gramian_continuous_recovery`:
`∫ t in τ₂..(τ₂ + Trec), Φ(t, τ₂) B(t) B(t)ᵀ Φ(t, τ₂)ᵀ dt`. -/
noncomputable def ltvPaperForwardGramian {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ t in τ₂..(τ₂ + Trec),
    let Φ := ltvPropagatorMat A t τ₂; let Bt := clmToMatrix (B t); Φ * Bt * Btᵀ * Φᵀ

/-- Definitional integral formula for `ltvPaperForwardGramian`. -/
theorem ltvPaperForwardGramian_def {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) :
    ltvPaperForwardGramian A B τ₂ Trec =
      ∫ t in τ₂..(τ₂ + Trec),
        ltvPropagatorMat A t τ₂ * clmToMatrix (B t) * (clmToMatrix (B t))ᵀ *
          (ltvPropagatorMat A t τ₂)ᵀ := by rfl

/-- On a zero-length horizon `Trec = 0`, `ltvPaperForwardGramian` vanishes. -/
@[simp, grind =]
theorem ltvPaperForwardGramian_zero {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ : ℝ) : ltvPaperForwardGramian A B τ₂ 0 = 0 := by simp [ltvPaperForwardGramian]

/-- Candidate steering law formed with the forward-propagator Gramian `ltvPaperForwardGramian`. -/
noncomputable def ltvPaperForwardControl {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) (ξPlus : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  -((clmToMatrix (B t))ᵀ *ᵥ
    ((ltvPropagatorMat A t τ₂)ᵀ *ᵥ ((ltvPaperForwardGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus)))

/-- Definitional formula for `ltvPaperForwardControl`. -/
theorem ltvPaperForwardControl_def {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec : ℝ) (ξPlus : Fin n → ℝ) (t : ℝ) :
    ltvPaperForwardControl A B τ₂ Trec ξPlus t =
      -((clmToMatrix (B t))ᵀ *ᵥ
        ((ltvPropagatorMat A t τ₂)ᵀ *ᵥ
          ((ltvPaperForwardGramian A B τ₂ Trec)⁻¹ *ᵥ ξPlus))) := by rfl

/-- At `ξPlus = 0`, `ltvPaperForwardControl` vanishes identically. -/
@[simp, grind =]
theorem ltvPaperForwardControl_zero {n m : ℕ}
    (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B : ℝ → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (τ₂ Trec t : ℝ) : ltvPaperForwardControl A B τ₂ Trec 0 t = 0 := by simp [ltvPaperForwardControl]

private lemma idFin1_forwardGramian :
    ltvPaperForwardGramian (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 1 =
      ((Real.exp 2 - 1) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [ltvPaperForwardGramian_def, zero_add]
  have hcongr : (fun t : ℝ ↦
      ltvPropagatorMat (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) t 0 *
      clmToMatrix (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) *
      (clmToMatrix (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)))ᵀ *
      (ltvPropagatorMat (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) t 0)ᵀ) =
      fun t : ℝ ↦ Real.exp ((2 : ℝ) * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext t i j; fin_cases i; fin_cases j
    simp [ltvPropagatorMat_id_fin1 t 0, Matrix.mul_apply, ← Real.exp_add]; ring_nf
  rw [hcongr, intervalIntegral_smul_one_fin_one 2 0 1,
    intervalIntegral_exp_mul_zero_one (by norm_num : (2 : ℝ) ≠ 0)]

private lemma idFin1_forwardControl_apply (t : ℝ) :
    ltvPaperForwardControl (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 1 (fun _ ↦ 1) t 0 =
      -(Real.exp t * ((Real.exp 2 - 1) / 2)⁻¹) := by
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hWfwd_pos : 0 < (Real.exp 2 - 1) / 2 := by linarith
  have hWfwd_inv : (ltvPaperForwardGramian (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 1)⁻¹ =
      ((Real.exp 2 - 1) / 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [idFin1_forwardGramian]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp; linarith)
  rw [ltvPaperForwardControl_def, hWfwd_inv, ltvPropagatorMat_id_fin1 t 0,
    clmToMatrix_id, Matrix.transpose_one, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.neg_apply, fin1_diag_mulVec_apply, sub_zero]

/-- Counterexample for `eq:gramian_continuous_recovery`: on `A = 1`, `B = 1` over `[0, 1]` with
`ξ⁺ = 1`, `W_fwd = (exp 2 - 1)/2 ≠ W = (1 - exp(-2))/2`, `(ξ⁺)² / W_fwd < E_min`, and
`ltvPaperForwardControl` fails to reach `0` at `t = 1`. -/
theorem forward_gramian_counterexample :
    let A : ℝ → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let B : ℝ → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let ξPlus : Fin 1 → ℝ := fun _ ↦ 1
    let W := ltvRecoveryGramian A B 0 1
    let Wfwd := ltvPaperForwardGramian A B 0 1
    W.PosDef ∧ W = ((1 - Real.exp (-2)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      Wfwd = ((Real.exp 2 - 1) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ Wfwd ≠ W ∧
      ξPlus ⬝ᵥ (Wfwd⁻¹ *ᵥ ξPlus) < ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) ∧
      ltvStateTrajectory A B 0 ξPlus (ltvMinEnergyControl A B 0 1 ξPlus) 1 = 0 ∧
      ltvStateTrajectory A B 0 ξPlus (ltvPaperForwardControl A B 0 1 ξPlus) 1 ≠ 0 := by
  intro A B ξPlus W Wfwd
  obtain ⟨hW_eq, hW_posdef, hW_inv, hA_meas, hA_norm, hB_meas, hB_sq⟩ := ltvRecoveryGramian_id_fin1
  have hWfwd_eq : Wfwd = ((Real.exp 2 - 1) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    idFin1_forwardGramian
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexpm2_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hWval_pos : 0 < (1 - Real.exp (-2)) / 2 := by linarith
  have hWfwd_pos : 0 < (Real.exp 2 - 1) / 2 := by linarith
  have hWfwd_inv : Wfwd⁻¹ = ((Real.exp 2 - 1) / 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hWfwd_eq]; exact Matrix.inv_eq_right_inv
      (by ext i j; fin_cases i; fin_cases j; simp; linarith)
  have hne_mat : Wfwd ≠ W := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    dsimp [W] at h00; rw [hWfwd_eq, hW_eq] at h00; simp at h00
    linarith [Real.exp_pos (-2)]
  have hE_lt : ξPlus ⬝ᵥ (Wfwd⁻¹ *ᵥ ξPlus) < ξPlus ⬝ᵥ (W⁻¹ *ᵥ ξPlus) := by
    rw [hWfwd_inv, hW_inv]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul, ξPlus, mul_one, one_mul]
    exact (inv_lt_inv₀ hWfwd_pos hWval_pos).mpr (by linarith [Real.exp_pos (-2)])
  have hmin_steers :
      ltvStateTrajectory A B 0 ξPlus (ltvMinEnergyControl A B 0 1 ξPlus) 1 = 0 := by
    have h1 := (ltvMinEnergyControl_steers_to_zero zero_le_one hA_meas hA_norm hB_meas hB_sq
      hW_posdef ξPlus).1
    rw [zero_add] at h1; exact h1
  have hfwd_steers_ne :
      ltvStateTrajectory A B 0 ξPlus (ltvPaperForwardControl A B 0 1 ξPlus) 1 ≠ 0 := by
    intro hzero
    have hzero' :
        ltvStateTrajectory A B 0 ξPlus (ltvPaperForwardControl A B 0 1 ξPlus) (0 + 1) = 0 := by
      rw [zero_add]; exact hzero
    have hufwd_cont : Continuous (ltvPaperForwardControl A B 0 1 ξPlus) := by
      refine continuous_pi fun i ↦ ?_; fin_cases i
      change Continuous fun t ↦ ltvPaperForwardControl
        (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
        (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 1 (fun _ ↦ 1) t 0
      simp_rw [idFin1_forwardControl_apply]
      exact (Real.continuous_exp.mul continuous_const).neg
    have hBufwd_int : IntervalIntegrable (fun s ↦ B s (ltvPaperForwardControl A B 0 1 ξPlus s))
        volume 0 (0 + 1) :=
      (continuous_const.clm_apply hufwd_cont).intervalIntegrable 0 (0 + 1)
    have hint_neg := (ltv_steering_integral_eq_neg_iff zero_le_one hA_meas hA_norm hBufwd_int
      (ltvStateTrajectory_init A B 0 ξPlus _)
      (continuousOn_ltvStateTrajectory zero_le_one hA_meas hA_norm ξPlus hBufwd_int) (F := ∅)
      (fun t ht ↦ hasDerivAt_ltvStateTrajectory_of_continuousAt zero_le_one hA_meas hA_norm ξPlus
        hBufwd_int ht.1 continuousAt_const continuousAt_const
        hufwd_cont.continuousAt)).mp hzero'
    have hcoord := congrFun hint_neg 0
    have hcongr : (fun s : ℝ ↦
        ODE.l1LinearPropagator A 0 s (B s (ltvPaperForwardControl A B 0 1 ξPlus s)) 0) =
        fun _ : ℝ ↦ -(((Real.exp 2 - 1) / 2)⁻¹) := by
      ext s
      rw [← ltvPropagatorMat_mulVec A 0 s, ← clmToMatrix_mulVec (B s),
        ltvPropagatorMat_id_fin1 0 s, show B s = ContinuousLinearMap.id ℝ (Fin 1 → ℝ) from rfl,
        clmToMatrix_id, Matrix.one_mulVec, Matrix.mulVec_diagonal, zero_sub]
      change Real.exp (-s) * ltvPaperForwardControl (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
        (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 1 (fun _ ↦ 1) s 0 = _
      rw [idFin1_forwardControl_apply s]
      calc Real.exp (-s) * -(Real.exp s * ((Real.exp 2 - 1) / 2)⁻¹)
          = -(Real.exp (-s + s) * ((Real.exp 2 - 1) / 2)⁻¹) := by rw [Real.exp_add]; ring
        _ = -(((Real.exp 2 - 1) / 2)⁻¹) := by simp
    have hcomm := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) :
      (Fin 1 → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_propagator_apply_of_int (τ₂ := 0) (Trec := 1)
        zero_le_one hA_meas hA_norm hBufwd_int)
    dsimp only [ContinuousLinearMap.proj_apply] at hcomm
    change _ = -1 at hcoord; rw [zero_add] at hcoord hcomm
    rw [← hcomm, hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      at hcoord
    have hinv_eq : ((Real.exp 2 - 1) / 2)⁻¹ = 1 := by linarith
    have hexp2_eq : (Real.exp 2 - 1) / 2 = 1 := by
      rw [← inv_inv ((Real.exp 2 - 1) / 2), hinv_eq, inv_one]
    linarith
  exact ⟨hW_posdef, hW_eq, hWfwd_eq, hne_mat, hE_lt, hmin_steers, hfwd_steers_ne⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2512_18984
