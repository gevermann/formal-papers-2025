module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.MLSurrogate

/-!
# Certified A Posteriori Error Bounds for Machine-Learning Surrogate Models

Establishes the residual-based a posteriori error bounds for the machine-learning primal state
trajectory $u_{\mathrm{ML}}(\mu)$, its parameter partial derivative trajectories
$d_{\mu_i} u_{\mathrm{ML}}(\mu)$, the surrogate objective functional $\mathcal{J}_{\mathrm{ML}}$,
and its parameter partial derivatives $d_{\mu_i} \mathcal{J}_{\mathrm{ML}}$.

## Main declarations

- `Papers.arxiv_2503_21252.ParabolicProblem.mlPrimalErrBound`,
  `Papers.arxiv_2503_21252.ParabolicProblem.timeSpaceNorm_mlPrimalErr_le`
- `Papers.arxiv_2503_21252.ParabolicProblem.mlSensitivityResidual`,
  `Papers.arxiv_2503_21252.ParabolicProblem.mlPrimalDerivErrBound`,
  `Papers.arxiv_2503_21252.ParabolicProblem.timeSpaceNorm_mlPrimalDerivErr_le`
- `Papers.arxiv_2503_21252.ParabolicProblem.mlObjErrBound`,
  `Papers.arxiv_2503_21252.ParabolicProblem.mlGradErrBound`
- `Papers.arxiv_2503_21252.ParabolicProblem.abs_mlObjective_sub_le`,
  `Papers.arxiv_2503_21252.ParabolicProblem.abs_mlPartialDeriv_sub_le`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Subsection 4.1
  (`ssec:error_est_ML`) and Appendix A (`sec:appendix_proofs`).

## Formalization notes

See `Papers/arxiv_2503_21252/README.md` (`## Formalization Notes`) for the factor
$2 \|F\| = 2 \sqrt{\gamma_d}$ on the reference trajectory term
$\mathcal{S}_{\mathbb{D}}(g_{\mathrm{ref}})$
in `mlObjErrBound` and `mlGradErrBound`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2503_21252

namespace ParabolicProblem

variable {V L D : Type*} {P K N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-! ### 1. State and Parameter-Sensitivity Trajectory Error Bounds -/

/-- Certified primal state error estimator $\Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu) :=
\Delta^{\mathrm{pr}}(u_{\mathrm{ML}}(\mu), \mu)$. -/
def mlPrimalErrBound (prob : ParabolicProblem V L D P K) (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  prob.primalErrBound (ml.stateTrajectory μ) μ

theorem mlPrimalErrBound_def (prob : ParabolicProblem V L D P K) (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.mlPrimalErrBound ml μ = prob.primalErrBound (ml.stateTrajectory μ) μ := by rfl

theorem mlPrimalErrBound_nonneg (prob : ParabolicProblem V L D P K) (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) : 0 ≤ prob.mlPrimalErrBound ml μ := by
  rw [mlPrimalErrBound_def]
  exact prob.primalErrBound_nonneg _ _

/-- Certified primal trajectory error bound for an ML surrogate:
$\mathcal{S}(u_h(\mu) - u_{\mathrm{ML}}(\mu)) \le \Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu)$. -/
theorem timeSpaceNorm_mlPrimalErr_le (prob : ParabolicProblem V L D P K)
    (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P)) :
    timeSpaceNorm prob.dt (prob.primalTrajectory μ - ml.stateTrajectory μ).step ≤
      prob.mlPrimalErrBound ml μ := by
  rw [mlPrimalErrBound_def]
  exact prob.timeSpaceNorm_primalErr_le (ml.stateTrajectory μ) μ

/-- Residual functional $\mathcal{R}^k_{\mathrm{ML}}(\cdot; \mu) \in V_h'$ for the linearized
primal parameter sensitivity equation along coordinate $i$. -/
def mlSensitivityResidual (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P)
    (k : Fin K) : StrongDual ℝ V :=
  let dμ : EuclideanSpace ℝ (Fin P) := EuclideanSpace.single i 1
  let du := ml.partialDerivTrajectory μ i
  prob.b (gridTime prob.T K (k.val + 1)) • (fDeriv dμ) -
    (aDeriv dμ) ((ml.stateTrajectory μ).step k) -
    (prob.a μ) (du.step k) -
    prob.massFunctional (du.step k - du.prevStep k)

@[simp, grind =] theorem mlSensitivityResidual_apply (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P)
    (k : Fin K) (v : V) :
    prob.mlSensitivityResidual aDeriv fDeriv ml μ i k v =
      prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv (EuclideanSpace.single i 1)) v -
        (aDeriv (EuclideanSpace.single i 1)) ((ml.stateTrajectory μ).step k) v -
        prob.a μ ((ml.partialDerivTrajectory μ i).step k) v -
        prob.dt⁻¹ * ⟪prob.ι ((ml.partialDerivTrajectory μ i).step k -
          (ml.partialDerivTrajectory μ i).prevStep k), prob.ι v⟫_ℝ := by
  simp [mlSensitivityResidual, smul_eq_mul]

/-- Certified a posteriori sensitivity error estimator
$\Delta^{d_{\mu_i} u}_{\mathrm{ML}}(\mu) := \alpha_{\mathrm{LB}}(\mu)^{-1}
\bigl(\mathcal{T}(\mathcal{R}_{\mathrm{ML}}(\cdot; \mu)) +
\gamma_{a_{\mu_i}}(\mu) \Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu)\bigr)$. -/
def mlPrimalDerivErrBound (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) (gammaA : ℝ) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) : ℝ :=
  (prob.alphaLB μ)⁻¹ *
    (dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) +
      gammaA * prob.mlPrimalErrBound ml μ)

theorem mlPrimalDerivErrBound_def (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) (gammaA : ℝ) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i =
      (prob.alphaLB μ)⁻¹ *
        (dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) +
          gammaA * prob.mlPrimalErrBound ml μ) := by rfl

theorem mlPrimalDerivErrBound_nonneg (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) {gammaA : ℝ} (hγ : 0 ≤ gammaA)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    0 ≤ prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i := by
  rw [mlPrimalDerivErrBound_def]
  exact mul_nonneg (inv_nonneg.mpr (prob.alphaLB_pos μ).le)
    (add_nonneg (dualTimeSpaceNorm_nonneg _ _) (mul_nonneg hγ (prob.mlPrimalErrBound_nonneg _ _)))

/-- Certified error bound for the ML partial-derivative trajectory:
$\mathcal{S}(d_{\mu_i} u_h(\mu) - d_{\mu_i} u_{\mathrm{ML}}(\mu)) \le
\Delta^{d_{\mu_i} u}_{\mathrm{ML}}(\mu)$. -/
theorem timeSpaceNorm_mlPrimalDerivErr_le (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ)
    (ml : MLSurrogate V P K N) {i : Fin P} {gammaA : ℝ} (hγ : 0 ≤ gammaA)
    (ha_bd : ∀ w v : V, |(aDeriv (EuclideanSpace.single i 1)) w v| ≤ gammaA * ‖w‖ * ‖v‖) :
    timeSpaceNorm prob.dt
        ((prob.primalSensitivityTrajectory μ i - ml.partialDerivTrajectory μ i).step) ≤
      prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i := by
  let dμ : EuclideanSpace ℝ (Fin P) := EuclideanSpace.single i 1
  let duH := prob.primalSensitivityTrajectory μ i
  let duML := ml.partialDerivTrajectory μ i
  let ePr := prob.primalTrajectory μ - ml.stateTrajectory μ
  let eDeriv := duH - duML
  let uDeriv : Fin K → EuclideanSpace ℝ (Fin P) →L[ℝ] V :=
    fun k ↦ fderiv ℝ (fun ν ↦ (prob.primalTrajectory ν).step k) μ
  have huDeriv : ∀ k : Fin K, HasFDerivAt (fun ν ↦ (prob.primalTrajectory ν).step k)
      (uDeriv k) μ :=
    fun k ↦ (prob.differentiableAt_primalTrajectory_step ha hf k).hasFDerivAt
  let R : Fin K → StrongDual ℝ V := fun k ↦
    prob.mlSensitivityResidual aDeriv fDeriv ml μ i k - (aDeriv dμ) (ePr.step k)
  have hineq : ∀ k : Fin K,
      prob.dt⁻¹ * ⟪prob.ι (eDeriv.step k - eDeriv.prevStep k), prob.ι (eDeriv.step k)⟫_ℝ +
        prob.a μ (eDeriv.step k) (eDeriv.step k) ≤ R k (eDeriv.step k) := by
    intro k
    have hdu := prob.stepForm_primalDeriv ha hf huDeriv k dμ (eDeriv.step k)
    have hdu_step : duH.step k = uDeriv k dμ := prob.primalSensitivityTrajectory_step μ i k
    have hdu_prev : duH.prevStep k =
        if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ dμ else 0 :=
      prob.primalSensitivityTrajectory_prevStep μ i k
    have hs1 : eDeriv.step k = duH.step k - duML.step k := rfl
    have hs2 : eDeriv.prevStep k = duH.prevStep k - duML.prevStep k := rfl
    have hR : R k (eDeriv.step k) =
        prob.mlSensitivityResidual aDeriv fDeriv ml μ i k (eDeriv.step k) -
          (aDeriv dμ) (ePr.step k) (eDeriv.step k) := rfl
    rw [hR, mlSensitivityResidual_apply, hs1, hs2,
      show (duH.step k - duML.step k) - (duH.prevStep k - duML.prevStep k) =
        (duH.step k - duH.prevStep k) - (duML.step k - duML.prevStep k) by abel,
      prob.ι.map_sub, inner_sub_left, (prob.a μ).map_sub, sub_apply]
    have hadd : (prob.primalTrajectory μ).step k =
        (ml.stateTrajectory μ).step k + ePr.step k := by
      change (prob.primalTrajectory μ).step k = (ml.stateTrajectory μ).step k +
        ((prob.primalTrajectory μ).step k - (ml.stateTrajectory μ).step k)
      abel
    have hePr_split : (aDeriv dμ) ((prob.primalTrajectory μ).step k) (eDeriv.step k) =
        (aDeriv dμ) ((ml.stateTrajectory μ).step k) (eDeriv.step k) +
          (aDeriv dμ) (ePr.step k) (eDeriv.step k) := by
      rw [hadd, (aDeriv dμ).map_add, add_apply]
    rw [← hdu_step, ← hdu_prev, hePr_split, hs1] at hdu
    change prob.dt⁻¹ *
          (⟪prob.ι (duH.step k - duH.prevStep k), prob.ι (duH.step k - duML.step k)⟫_ℝ -
            ⟪prob.ι (duML.step k - duML.prevStep k), prob.ι (duH.step k - duML.step k)⟫_ℝ) +
        (prob.a μ (duH.step k) (duH.step k - duML.step k) -
          prob.a μ (duML.step k) (duH.step k - duML.step k)) ≤
      prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (duH.step k - duML.step k) -
        (aDeriv dμ) ((ml.stateTrajectory μ).step k) (duH.step k - duML.step k) -
        prob.a μ (duML.step k) (duH.step k - duML.step k) -
        prob.dt⁻¹ * ⟪prob.ι (duML.step k - duML.prevStep k),
          prob.ι (duH.step k - duML.step k)⟫_ℝ -
        (aDeriv dμ) (ePr.step k) (duH.step k - duML.step k)
    rw [mul_sub]
    linarith
  have hbase := prob.timeSpaceNorm_le_of_primalStepIneq μ eDeriv R hineq
  have hT : dualTimeSpaceNorm prob.dt R ≤
      dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) +
        gammaA * prob.mlPrimalErrBound ml μ := by
    have htri1 : ∀ k : Fin K, ‖R k‖ ≤
        ‖prob.mlSensitivityResidual aDeriv fDeriv ml μ i k‖ +
          ‖(aDeriv dμ) (ePr.step k)‖ := fun k ↦ by
      simpa only [R] using norm_sub_le (prob.mlSensitivityResidual aDeriv fDeriv ml μ i k)
        ((aDeriv dμ) (ePr.step k))
    have hbd2 : ∀ k : Fin K, ‖(aDeriv dμ) (ePr.step k)‖ ≤ gammaA * ‖ePr.step k‖ := fun k ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hγ (norm_nonneg _)) fun v ↦ by
        rw [Real.norm_eq_abs]; exact ha_bd (ePr.step k) v
    have hnorm_sum : dualTimeSpaceNorm prob.dt R ≤
        dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) +
          gammaA * timeSpaceNorm prob.dt ePr.step := by
      let u1 : Fin K → ℝ := fun k ↦ ‖prob.mlSensitivityResidual aDeriv fDeriv ml μ i k‖
      let u2 : Fin K → ℝ := fun k ↦ gammaA * ‖ePr.step k‖
      have hle_k : ∀ k : Fin K, ‖R k‖ ≤ u1 k + u2 k := fun k ↦
        (htri1 k).trans (add_le_add le_rfl (hbd2 k))
      have hsq_R : dualTimeSpaceNorm prob.dt R ^ 2 ≤
          (dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) +
            gammaA * timeSpaceNorm prob.dt ePr.step) ^ 2 := by
        rw [dualTimeSpaceNorm_def, sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def]
        have hsum_le : ∑ k : Fin K, ‖R k‖ ^ 2 ≤ ∑ k : Fin K, (u1 k + u2 k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle_k k) 2
        have hexpand : ∑ k : Fin K, (u1 k + u2 k) ^ 2 =
            ∑ k : Fin K, u1 k ^ 2 + 2 * ∑ k : Fin K, u1 k * u2 k + ∑ k : Fin K, u2 k ^ 2 := by
          have hterm : ∀ k : Fin K, (u1 k + u2 k) ^ 2 =
              u1 k ^ 2 + 2 * (u1 k * u2 k) + u2 k ^ 2 := fun _ ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hu1_sq : prob.dt * ∑ k : Fin K, u1 k ^ 2 =
            dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) ^ 2 := by
          rw [dualTimeSpaceNorm_def, sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def]
        have hu2_sq : prob.dt * ∑ k : Fin K, u2 k ^ 2 =
            (gammaA * timeSpaceNorm prob.dt ePr.step) ^ 2 := by
          rw [mul_pow, sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def]
          simp only [u2, mul_pow]
          rw [← Finset.mul_sum]; ring
        have hcross : prob.dt * ∑ k : Fin K, u1 k * u2 k ≤
            dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) *
              (gammaA * timeSpaceNorm prob.dt ePr.step) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u1 u2
          have hsq : (prob.dt * ∑ k : Fin K, u1 k * u2 k) ^ 2 ≤
              (dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) *
                (gammaA * timeSpaceNorm prob.dt ePr.step)) ^ 2 := by
            rw [mul_pow, mul_pow, ← hu1_sq, ← hu2_sq]
            calc prob.dt ^ 2 * (∑ k : Fin K, u1 k * u2 k) ^ 2
                ≤ prob.dt ^ 2 * ((∑ k : Fin K, u1 k ^ 2) * ∑ k : Fin K, u2 k ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
              _ = (prob.dt * ∑ k : Fin K, u1 k ^ 2) * (prob.dt * ∑ k : Fin K, u2 k ^ 2) := by ring
          exact (sq_le_sq₀ (mul_nonneg prob.dt_pos.le
            (Finset.sum_nonneg fun k _ ↦
              mul_nonneg (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))))
            (mul_nonneg (dualTimeSpaceNorm_nonneg _ _)
              (mul_nonneg hγ (timeSpaceNorm_nonneg _ _)))).mp hsq
        calc prob.dt * ∑ k : Fin K, ‖R k‖ ^ 2
            ≤ prob.dt * ∑ k : Fin K, (u1 k + u2 k) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_le prob.dt_pos.le
          _ = prob.dt * ∑ k : Fin K, u1 k ^ 2 + 2 * (prob.dt * ∑ k : Fin K, u1 k * u2 k) +
                prob.dt * ∑ k : Fin K, u2 k ^ 2 := by rw [hexpand]; ring
          _ ≤ dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) ^ 2 +
                2 * (dualTimeSpaceNorm prob.dt (prob.mlSensitivityResidual aDeriv fDeriv ml μ i) *
                  (gammaA * timeSpaceNorm prob.dt ePr.step)) +
                (gammaA * timeSpaceNorm prob.dt ePr.step) ^ 2 := by
              rw [hu1_sq, hu2_sq]; linarith
          _ = _ := by ring
      exact (sq_le_sq₀ (dualTimeSpaceNorm_nonneg _ _)
        (add_nonneg (dualTimeSpaceNorm_nonneg _ _)
          (mul_nonneg hγ (timeSpaceNorm_nonneg _ _)))).mp hsq_R
    have hml := mul_le_mul_of_nonneg_left (prob.timeSpaceNorm_mlPrimalErr_le ml μ) hγ
    linarith
  rw [mlPrimalDerivErrBound_def]
  exact hbase.trans (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr (prob.alphaLB_pos μ).le))

/-! ### 2. Certified Objective and Partial-Derivative Error Bounds for ML Surrogates -/

/-- Certified ML objective error estimator $\Delta^{\mathcal{J}_{\mathrm{ML}}}(\mu)$:
$\bigl(2 \|F\|^2 \mathcal{S}(u_{\mathrm{ML}}(\mu)) +
2 \|F\| \mathcal{S}_{\mathbb{D}}(g_{\mathrm{ref}})\bigr) \Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu)
+ \|F\|^2 (\Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu))^2$. -/
def mlObjErrBound (prob : ParabolicProblem V L D P K) (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (2 * prob.outputBilinBound * timeSpaceNorm prob.dt (ml.stateTrajectory μ).step +
      2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef) * prob.mlPrimalErrBound ml μ +
    prob.outputBilinBound * prob.mlPrimalErrBound ml μ ^ 2

theorem mlObjErrBound_def (prob : ParabolicProblem V L D P K) (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.mlObjErrBound ml μ =
      (2 * prob.outputBilinBound * timeSpaceNorm prob.dt (ml.stateTrajectory μ).step +
          2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef) * prob.mlPrimalErrBound ml μ +
        prob.outputBilinBound * prob.mlPrimalErrBound ml μ ^ 2 := by rfl

/-- Certified ML partial-derivative error estimator
$\Delta^{d_{\mu_i} \mathcal{J}_{\mathrm{ML}}}(\mu)$:
$\bigl(2 \|F\|^2 \Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu) +
2 \|F\|^2 \mathcal{S}(u_{\mathrm{ML}}(\mu)) +
2 \|F\| \mathcal{S}_{\mathbb{D}}(g_{\mathrm{ref}})\bigr)
\Delta^{d_{\mu_i} u}_{\mathrm{ML}}(\mu) +
2 \|F\|^2 \mathcal{S}(d_{\mu_i} u_{\mathrm{ML}}(\mu)) \Delta^{\mathrm{pr}}_{\mathrm{ML}}(\mu)$. -/
def mlGradErrBound (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) (gammaA : ℝ) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) : ℝ :=
  (2 * prob.outputBilinBound * prob.mlPrimalErrBound ml μ +
      2 * prob.outputBilinBound * timeSpaceNorm prob.dt (ml.stateTrajectory μ).step +
      2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef) *
      prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i +
    2 * prob.outputBilinBound * timeSpaceNorm prob.dt (ml.partialDerivTrajectory μ i).step *
      prob.mlPrimalErrBound ml μ

theorem mlGradErrBound_def (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (ml : MLSurrogate V P K N) (gammaA : ℝ) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    prob.mlGradErrBound aDeriv fDeriv ml gammaA μ i =
      (2 * prob.outputBilinBound * prob.mlPrimalErrBound ml μ +
          2 * prob.outputBilinBound * timeSpaceNorm prob.dt (ml.stateTrajectory μ).step +
          2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef) *
          prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i +
        2 * prob.outputBilinBound * timeSpaceNorm prob.dt (ml.partialDerivTrajectory μ i).step *
          prob.mlPrimalErrBound ml μ := by rfl

private lemma abs_sum_outputLinear_le (prob : ParabolicProblem V L D P K) (w : Fin K → V) :
    |prob.dt * ∑ k : Fin K, prob.outputLinear k (w k)| ≤
      2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef * timeSpaceNorm prob.dt w := by
  let fw : Fin K → D := fun k ↦ prob.F (w k)
  let B_id : D →L[ℝ] D →L[ℝ] ℝ := innerSL ℝ
  have hB : ∀ x y : D, |B_id x y| ≤ 1 * ‖x‖ * ‖y‖ := fun x y ↦ by
    change |⟪x, y⟫_ℝ| ≤ 1 * ‖x‖ * ‖y‖
    rw [one_mul]
    exact abs_real_inner_le_norm x y
  have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le zero_le_one B_id hB fw prob.gRef
  have hS_fw : timeSpaceNorm prob.dt fw ≤ ‖prob.F‖ * timeSpaceNorm prob.dt w := by
    rw [timeSpaceNorm_def prob.dt fw]
    have hsq : timeSpaceNormSq prob.dt fw ≤ (‖prob.F‖ * timeSpaceNorm prob.dt w) ^ 2 := by
      rw [timeSpaceNormSq_def, mul_pow, sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def,
        Finset.mul_sum]
      calc ∑ k : Fin K, prob.dt * ‖fw k‖ ^ 2
          = prob.dt * ∑ k : Fin K, ‖prob.F (w k)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ prob.dt * ∑ k : Fin K, (‖prob.F‖ * ‖w k‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) prob.dt_pos.le
            exact pow_le_pow_left₀ (norm_nonneg _) (prob.F.le_opNorm (w k)) 2
        _ = ‖prob.F‖ ^ 2 * (prob.dt * ∑ k : Fin K, ‖w k‖ ^ 2) := by
            simp_rw [mul_pow, ← Finset.mul_sum]; ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) (timeSpaceNorm_nonneg _ _), hsq⟩
  have heq : prob.dt * ∑ k : Fin K, prob.outputLinear k (w k) =
      (-2 : ℝ) * (prob.dt * ∑ k : Fin K, B_id (fw k) (prob.gRef k)) := by
    have hterm : ∀ k : Fin K, prob.outputLinear k (w k) =
        (-2 : ℝ) * B_id (fw k) (prob.gRef k) := fun k ↦ by
      rw [outputLinear_apply]
      dsimp only [B_id, fw]
      rw [innerSL_apply_apply ℝ]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  calc 2 * |prob.dt * ∑ k : Fin K, B_id (fw k) (prob.gRef k)|
      ≤ 2 * (1 * timeSpaceNorm prob.dt fw * timeSpaceNorm prob.dt prob.gRef) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 2 * timeSpaceNorm prob.dt fw * timeSpaceNorm prob.dt prob.gRef := by ring
    _ ≤ 2 * (‖prob.F‖ * timeSpaceNorm prob.dt w) * timeSpaceNorm prob.dt prob.gRef :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_fw (by norm_num)) (timeSpaceNorm_nonneg _ _)
    _ = 2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef * timeSpaceNorm prob.dt w := by ring

/-- Certified a posteriori objective error bound for ML surrogates:
$|\mathcal{J}_h(\mu) - \mathcal{J}_{\mathrm{ML}}(\mu)| \le \Delta^{\mathcal{J}_{\mathrm{ML}}}(\mu)$.
-/
theorem abs_mlObjective_sub_le (prob : ParabolicProblem V L D P K)
    (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P)) :
    |prob.reducedObjective μ - ml.objectiveVal prob μ| ≤ prob.mlObjErrBound ml μ := by
  let uH := prob.primalTrajectory μ
  let uML := ml.stateTrajectory μ
  let e := uH - uML
  have he_step : ∀ k : Fin K, e.step k = uH.step k - uML.step k := fun _ ↦ rfl
  have hdiff : prob.reducedObjective μ - ml.objectiveVal prob μ =
      2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (e.step k)) +
        prob.dt * ∑ k : Fin K, prob.outputLinear k (e.step k) +
        prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k) := by
    rw [reducedObjective_def, MLSurrogate.objectiveVal_def, objectiveVal_eq_expanded,
      objectiveVal_eq_expanded]
    have hterm : ∀ k : Fin K,
        (prob.outputBilin (uH.step k) (uH.step k) + prob.outputLinear k (uH.step k) +
          ⟪prob.gRef k, prob.gRef k⟫_ℝ) -
        (prob.outputBilin (uML.step k) (uML.step k) + prob.outputLinear k (uML.step k) +
          ⟪prob.gRef k, prob.gRef k⟫_ℝ) =
        2 * prob.outputBilin (uML.step k) (e.step k) + prob.outputLinear k (e.step k) +
          prob.outputBilin (e.step k) (e.step k) := fun k ↦ by
      have hsub : uH.step k = uML.step k + e.step k := by rw [he_step k]; abel
      rw [hsub, (prob.outputBilin).map_add, add_apply, (prob.outputBilin (uML.step k)).map_add,
        (prob.outputBilin (e.step k)).map_add, (prob.outputLinear k).map_add,
        prob.outputBilin_symm (e.step k) (uML.step k)]
      ring
    calc (prob.dt * ∑ k : Fin K, (prob.outputBilin (uH.step k) (uH.step k) +
            prob.outputLinear k (uH.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ) +
            prob.lam * prob.reg μ) -
          (prob.dt * ∑ k : Fin K, (prob.outputBilin (uML.step k) (uML.step k) +
            prob.outputLinear k (uML.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ) +
            prob.lam * prob.reg μ)
        = prob.dt * (∑ k : Fin K, (prob.outputBilin (uH.step k) (uH.step k) +
              prob.outputLinear k (uH.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ) -
            ∑ k : Fin K, (prob.outputBilin (uML.step k) (uML.step k) +
              prob.outputLinear k (uML.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ)) := by ring
      _ = prob.dt * ∑ k : Fin K, (2 * prob.outputBilin (uML.step k) (e.step k) +
            prob.outputLinear k (e.step k) + prob.outputBilin (e.step k) (e.step k)) := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
          ring
  have hpr : timeSpaceNorm prob.dt e.step ≤ prob.mlPrimalErrBound ml μ :=
    prob.timeSpaceNorm_mlPrimalErr_le ml μ
  have h1 : |2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (e.step k))| ≤
      2 * prob.outputBilinBound * timeSpaceNorm prob.dt uML.step * prob.mlPrimalErrBound ml μ := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le prob.outputBilinBound_nonneg
      prob.outputBilin prob.abs_outputBilin_le uML.step e.step
    calc 2 * |prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (e.step k)|
        ≤ 2 * (prob.outputBilinBound * timeSpaceNorm prob.dt uML.step *
            timeSpaceNorm prob.dt e.step) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (prob.outputBilinBound * timeSpaceNorm prob.dt uML.step *
            prob.mlPrimalErrBound ml μ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpr
              (mul_nonneg prob.outputBilinBound_nonneg (timeSpaceNorm_nonneg _ _)))
            (by norm_num)
      _ = _ := by ring
  have h2 : |prob.dt * ∑ k : Fin K, prob.outputLinear k (e.step k)| ≤
      2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef * prob.mlPrimalErrBound ml μ :=
    (prob.abs_sum_outputLinear_le e.step).trans
      (mul_le_mul_of_nonneg_left hpr (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
        (timeSpaceNorm_nonneg _ _)))
  have h3 : |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k)| ≤
      prob.outputBilinBound * prob.mlPrimalErrBound ml μ ^ 2 := by
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le prob.outputBilinBound_nonneg
      prob.outputBilin prob.abs_outputBilin_le e.step e.step
    have hsq : timeSpaceNorm prob.dt e.step * timeSpaceNorm prob.dt e.step ≤
        prob.mlPrimalErrBound ml μ ^ 2 := by
      rw [← sq]
      exact pow_le_pow_left₀ (timeSpaceNorm_nonneg _ _) hpr 2
    calc |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k)|
        ≤ prob.outputBilinBound *
            (timeSpaceNorm prob.dt e.step * timeSpaceNorm prob.dt e.step) := by linarith
      _ ≤ prob.outputBilinBound * prob.mlPrimalErrBound ml μ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq prob.outputBilinBound_nonneg
  have htri1 := abs_add_le
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (e.step k)) +
      prob.dt * ∑ k : Fin K, prob.outputLinear k (e.step k))
    (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k))
  have htri2 := abs_add_le
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (e.step k)))
    (prob.dt * ∑ k : Fin K, prob.outputLinear k (e.step k))
  rw [hdiff, mlObjErrBound_def]
  linarith

/-- Certified a posteriori partial-derivative error bound for ML surrogates:
$|d_{\mu_i} \mathcal{J}_h(\mu) - d_{\mu_i} \mathcal{J}_{\mathrm{ML}}(\mu)| \le
\Delta^{d_{\mu_i} \mathcal{J}_{\mathrm{ML}}}(\mu)$. -/
theorem abs_mlPartialDeriv_sub_le (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ)
    (ml : MLSurrogate V P K N) {i : Fin P} {gammaA : ℝ} (hγ : 0 ≤ gammaA)
    (ha_bd : ∀ w v : V, |(aDeriv (EuclideanSpace.single i 1)) w v| ≤ gammaA * ‖w‖ * ‖v‖) :
    |fderiv ℝ prob.reducedObjective μ (EuclideanSpace.single i 1) -
        fderiv ℝ (ml.objectiveVal prob) μ (EuclideanSpace.single i 1)| ≤
      prob.mlGradErrBound aDeriv fDeriv ml gammaA μ i := by
  let dμ : EuclideanSpace ℝ (Fin P) := EuclideanSpace.single i 1
  let uH := prob.primalTrajectory μ
  let uML := ml.stateTrajectory μ
  let duH := prob.primalSensitivityTrajectory μ i
  let duML := ml.partialDerivTrajectory μ i
  let e := uH - uML
  let de := duH - duML
  let uDeriv : Fin K → EuclideanSpace ℝ (Fin P) →L[ℝ] V :=
    fun k ↦ fderiv ℝ (fun ν ↦ (prob.primalTrajectory ν).step k) μ
  have huDeriv : ∀ k : Fin K, HasFDerivAt (fun ν ↦ (prob.primalTrajectory ν).step k)
      (uDeriv k) μ :=
    fun k ↦ (prob.differentiableAt_primalTrajectory_step ha hf k).hasFDerivAt
  have hFOM : fderiv ℝ prob.reducedObjective μ dμ =
      prob.dt * ∑ k : Fin K,
        (2 * prob.outputBilin (uH.step k) (duH.step k) + prob.outputLinear k (duH.step k)) +
        prob.lam * regDeriv dμ := by
    have hterm : ∀ k : Fin K,
        HasFDerivAt (fun ν ↦ ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2)
          ((2 : ℝ) • ((innerSL ℝ (prob.F (uH.step k) - prob.gRef k)).comp
            (prob.F.comp (uDeriv k)))) μ := fun k ↦ by
      have h1 : HasFDerivAt (fun ν ↦ prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k)
          (prob.F.comp (uDeriv k)) μ :=
        (prob.F.hasFDerivAt.comp μ (huDeriv k)).sub_const (prob.gRef k)
      exact h1.norm_sq.congr_fderiv (by ext d; simp [uH, two_smul])
    have hsum : HasFDerivAt
        (fun ν ↦ prob.dt * ∑ k : Fin K,
          ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2)
        (prob.dt • ∑ k : Fin K,
          (2 : ℝ) • ((innerSL ℝ (prob.F (uH.step k) - prob.gRef k)).comp
            (prob.F.comp (uDeriv k)))) μ := by
      have h0 := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      convert h0.const_smul prob.dt using 1
      ext d; simp [Finset.sum_apply]
    have hJ : HasFDerivAt prob.reducedObjective
        (prob.dt • ∑ k : Fin K,
          (2 : ℝ) • ((innerSL ℝ (prob.F (uH.step k) - prob.gRef k)).comp
            (prob.F.comp (uDeriv k))) +
          prob.lam • regDeriv) μ := by
      convert hsum.add (hreg.const_smul prob.lam) using 1
      funext ν; rw [reducedObjective_def, objectiveVal_def]; rfl
    rw [hJ.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, sum_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdu_eq : duH.step k = uDeriv k dμ := prob.primalSensitivityTrajectory_step μ i k
    rw [hdu_eq, outputBilin_apply, outputLinear_apply, inner_sub_left,
      real_inner_comm (prob.gRef k)]
    ring
  have hML : fderiv ℝ (ml.objectiveVal prob) μ dμ =
      ml.partialDerivFormula prob regDeriv μ i :=
    ml.fderiv_objectiveVal_eq_partialDerivFormula prob hreg i
  have hdiff : fderiv ℝ prob.reducedObjective μ dμ - fderiv ℝ (ml.objectiveVal prob) μ dμ =
      2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (de.step k)) +
        2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (de.step k)) +
        prob.dt * ∑ k : Fin K, prob.outputLinear k (de.step k) +
        2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (duML.step k)) := by
    rw [hFOM, hML, MLSurrogate.partialDerivFormula_def]
    have hterm : ∀ k : Fin K,
        (2 * prob.outputBilin (uH.step k) (duH.step k) + prob.outputLinear k (duH.step k)) -
        (2 * prob.outputBilin (uML.step k) (duML.step k) + prob.outputLinear k (duML.step k)) =
        2 * prob.outputBilin (e.step k) (de.step k) +
          2 * prob.outputBilin (uML.step k) (de.step k) +
          prob.outputLinear k (de.step k) +
          2 * prob.outputBilin (e.step k) (duML.step k) := fun k ↦ by
      have hu : uH.step k = e.step k + uML.step k := by
        change uH.step k = (uH.step k - uML.step k) + uML.step k; abel
      have hdu : duH.step k = de.step k + duML.step k := by
        change duH.step k = (duH.step k - duML.step k) + duML.step k; abel
      rw [hu, hdu, (prob.outputBilin).map_add, add_apply,
        (prob.outputBilin (e.step k)).map_add, (prob.outputBilin (uML.step k)).map_add,
        (prob.outputLinear k).map_add]
      ring
    calc (prob.dt * ∑ k : Fin K,
            (2 * prob.outputBilin (uH.step k) (duH.step k) + prob.outputLinear k (duH.step k)) +
            prob.lam * regDeriv dμ) -
          (prob.dt * ∑ k : Fin K,
            (2 * prob.outputBilin (uML.step k) (duML.step k) +
              prob.outputLinear k (duML.step k)) +
            prob.lam * regDeriv dμ)
        = prob.dt * ((∑ k : Fin K,
              (2 * prob.outputBilin (uH.step k) (duH.step k) + prob.outputLinear k (duH.step k))) -
            (∑ k : Fin K,
              (2 * prob.outputBilin (uML.step k) (duML.step k) +
                prob.outputLinear k (duML.step k)))) := by ring
      _ = prob.dt * ∑ k : Fin K,
            (2 * prob.outputBilin (e.step k) (de.step k) +
              2 * prob.outputBilin (uML.step k) (de.step k) +
              prob.outputLinear k (de.step k) +
              2 * prob.outputBilin (e.step k) (duML.step k)) := by
            rw [← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = _ := by
            simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
            ring
  have hpr : timeSpaceNorm prob.dt e.step ≤ prob.mlPrimalErrBound ml μ :=
    prob.timeSpaceNorm_mlPrimalErr_le ml μ
  have hder : timeSpaceNorm prob.dt de.step ≤
      prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i :=
    prob.timeSpaceNorm_mlPrimalDerivErr_le ha hf ml hγ ha_bd
  have h1 : |2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (de.step k))| ≤
      2 * prob.outputBilinBound * prob.mlPrimalErrBound ml μ *
        prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le prob.outputBilinBound_nonneg
      prob.outputBilin prob.abs_outputBilin_le e.step de.step
    calc 2 * |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (de.step k)|
        ≤ 2 * (prob.outputBilinBound * timeSpaceNorm prob.dt e.step *
            timeSpaceNorm prob.dt de.step) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (prob.outputBilinBound * prob.mlPrimalErrBound ml μ *
            timeSpaceNorm prob.dt de.step) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpr prob.outputBilinBound_nonneg)
              (timeSpaceNorm_nonneg _ _))
            (by norm_num)
      _ ≤ 2 * (prob.outputBilinBound * prob.mlPrimalErrBound ml μ *
            prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hder
              (mul_nonneg prob.outputBilinBound_nonneg (prob.mlPrimalErrBound_nonneg _ _)))
            (by norm_num)
      _ = _ := by ring
  have h2 : |2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (de.step k))| ≤
      2 * prob.outputBilinBound * timeSpaceNorm prob.dt uML.step *
        prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le prob.outputBilinBound_nonneg
      prob.outputBilin prob.abs_outputBilin_le uML.step de.step
    calc 2 * |prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (de.step k)|
        ≤ 2 * (prob.outputBilinBound * timeSpaceNorm prob.dt uML.step *
            timeSpaceNorm prob.dt de.step) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (prob.outputBilinBound * timeSpaceNorm prob.dt uML.step *
            prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hder
              (mul_nonneg prob.outputBilinBound_nonneg (timeSpaceNorm_nonneg _ _)))
            (by norm_num)
      _ = _ := by ring
  have h3 : |prob.dt * ∑ k : Fin K, prob.outputLinear k (de.step k)| ≤
      2 * ‖prob.F‖ * timeSpaceNorm prob.dt prob.gRef *
        prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ i :=
    (prob.abs_sum_outputLinear_le de.step).trans
      (mul_le_mul_of_nonneg_left hder (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
        (timeSpaceNorm_nonneg _ _)))
  have h4 : |2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (duML.step k))| ≤
      2 * prob.outputBilinBound * timeSpaceNorm prob.dt duML.step *
        prob.mlPrimalErrBound ml μ := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le prob.outputBilinBound_nonneg
      prob.outputBilin prob.abs_outputBilin_le e.step duML.step
    calc 2 * |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (duML.step k)|
        ≤ 2 * (prob.outputBilinBound * timeSpaceNorm prob.dt e.step *
            timeSpaceNorm prob.dt duML.step) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (prob.outputBilinBound * prob.mlPrimalErrBound ml μ *
            timeSpaceNorm prob.dt duML.step) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpr prob.outputBilinBound_nonneg)
              (timeSpaceNorm_nonneg _ _))
            (by norm_num)
      _ = _ := by ring
  have ht1 := abs_add_le
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (de.step k)) +
      2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (de.step k)) +
      prob.dt * ∑ k : Fin K, prob.outputLinear k (de.step k))
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (duML.step k)))
  have ht2 := abs_add_le
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (de.step k)) +
      2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (de.step k)))
    (prob.dt * ∑ k : Fin K, prob.outputLinear k (de.step k))
  have ht3 := abs_add_le
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (de.step k)))
    (2 * (prob.dt * ∑ k : Fin K, prob.outputBilin (uML.step k) (de.step k)))
  rw [hdiff, mlGradErrBound_def]
  dsimp only [dμ, uML, duML]
  linarith

end ParabolicProblem

end Papers.arxiv_2503_21252
