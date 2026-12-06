module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Lucian Toma, and Ion Necoara,
"Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to
power flow analysis", arXiv:2504.00783 (v1), https://arxiv.org/abs/2504.00783 (DOI:
10.23919/ECC57647.2023.10178179). Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nodal AC Power Flow Model, Polar Residual Equivalence, Smoothness, and Jacobian Nullspace

Formalizes the $N$-bus alternating-current (AC) power flow model in complex and polar coordinates
and its constrained nonlinear least-squares reformulation on `EuclideanSpace ℝ (Fin (2 * N))`:
admittance matrices $Y = G + \mathrm{i} B$, polar voltages $v_i = u_i \exp(\mathrm{i} \theta_i)$,
nodal complex power injection $F(v) = \mathrm{diag}(v v^{\mathsf{H}} Y^{\mathsf{H}}) = p(u, \theta)
+ \mathrm{i} q(u, \theta)$, state packing and the compact convex box $[u_{\min}, u_{\max}]^N
\times [-\pi, \pi]^N$, residual norm and minimizer equivalence, analytical gradients, $C^\infty$
smoothness, Lipschitz continuity of the Fréchet Jacobian on the box, merit gradients, universal
angle-shift Jacobian non-injectivity ($N \ge 1$), a $2$-bus singular-Jacobian witness, and $2$-bus
feasible counterexamples for five Section IV statement discrepancies.

## Main declarations

- `Papers.arxiv_2504_00783.admittanceMatrix`, `Papers.arxiv_2504_00783.polarVoltage`,
  `Papers.arxiv_2504_00783.complexLoad`, `Papers.arxiv_2504_00783.complexPowerInjection`,
  `Papers.arxiv_2504_00783.activePower`, `Papers.arxiv_2504_00783.reactivePower`,
  `Papers.arxiv_2504_00783.complexPowerInjection_apply`,
  `Papers.arxiv_2504_00783.complexPowerInjection_polar_eq`.
- `Papers.arxiv_2504_00783.voltageCoord`, `Papers.arxiv_2504_00783.angleCoord`,
  `Papers.arxiv_2504_00783.packPowerFlowState`, `Papers.arxiv_2504_00783.voltageProjL`,
  `Papers.arxiv_2504_00783.angleProjL`, `Papers.arxiv_2504_00783.powerFlowStateEquivL`,
  `Papers.arxiv_2504_00783.norm_packPowerFlowState_sq`, `Papers.arxiv_2504_00783.powerFlowBox`,
  `Papers.arxiv_2504_00783.powerFlowResidual`,
  `Papers.arxiv_2504_00783.norm_complexPowerInjection_sub_eq_norm_powerFlowResidual`,
  `Papers.arxiv_2504_00783.isMinOn_norm_powerFlowResidual_packPowerFlowState_iff`.
- `Papers.arxiv_2504_00783.dpDuDiag`, `Papers.arxiv_2504_00783.dpDuOffDiag`,
  `Papers.arxiv_2504_00783.dpDthetaDiag`, `Papers.arxiv_2504_00783.dpDthetaOffDiag`,
  `Papers.arxiv_2504_00783.dqDuDiag`, `Papers.arxiv_2504_00783.dqDuOffDiag`,
  `Papers.arxiv_2504_00783.dqDthetaDiag`, `Papers.arxiv_2504_00783.dqDthetaOffDiag`,
  `Papers.arxiv_2504_00783.activePowerGrad`, `Papers.arxiv_2504_00783.reactivePowerGrad`,
  `Papers.arxiv_2504_00783.hasGradientAt_activePower`,
  `Papers.arxiv_2504_00783.hasGradientAt_reactivePower`,
  `Papers.arxiv_2504_00783.powerFlowJacobian`, `Papers.arxiv_2504_00783.contDiff_powerFlowResidual`,
  `Papers.arxiv_2504_00783.hasFDerivAt_powerFlowResidual`,
  `Papers.arxiv_2504_00783.exists_lipschitz_fderiv_powerFlowResidual_on_box`,
  `Papers.arxiv_2504_00783.powerFlowHalfSqSumGrad`,
  `Papers.arxiv_2504_00783.hasGradientAt_half_norm_powerFlowResidual_sq`,
  `Papers.arxiv_2504_00783.hasGradientAt_norm_powerFlowResidual`.
- `Papers.arxiv_2504_00783.fderiv_powerFlowResidual_angle_shift_eq_zero`,
  `Papers.arxiv_2504_00783.not_injective_fderiv_powerFlowResidual`,
  `Papers.arxiv_2504_00783.exists_two_bus_singular_jacobian_in_box`,
  `Papers.arxiv_2504_00783.erratum_reactivePower_sign_counterexample`,
  `Papers.arxiv_2504_00783.erratum_dp_du_diag_counterexample`,
  `Papers.arxiv_2504_00783.erratum_dp_dtheta_offdiag_counterexample`,
  `Papers.arxiv_2504_00783.erratum_dq_du_diag_counterexample`,
  `Papers.arxiv_2504_00783.erratum_powerFlow_grad_norm_counterexample`.

## Source correspondence

Section IV (Eqs. (14)–(15), lines 432–478) of Yassine Nabou, Lucian Toma, and Ion Necoara,
*Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to
power flow analysis*, `arXiv:2504.00783v1`.
-/

public section

open scoped Matrix ComplexConjugate RealInnerProductSpace ContDiff

namespace Papers.arxiv_2504_00783

/-! ### 1. Complex and Polar $N$-Bus AC Power Flow Model -/

section ComplexPolarModel
variable {N : ℕ}

/-- Complex $N \times N$ bus admittance matrix $Y = G + \mathrm{i} B$. -/
@[expose] noncomputable def admittanceMatrix (G B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i k ↦ (G i k : ℂ) + Complex.I * (B i k : ℂ)
lemma admittanceMatrix_def (G B : Matrix (Fin N) (Fin N) ℝ) :
    admittanceMatrix G B = Matrix.of fun i k ↦ (G i k : ℂ) + Complex.I * (B i k : ℂ) := rfl
@[simp, grind =] lemma admittanceMatrix_apply (G B : Matrix (Fin N) (Fin N) ℝ) (i k : Fin N) :
    admittanceMatrix G B i k = (G i k : ℂ) + Complex.I * (B i k : ℂ) := rfl
lemma star_admittanceMatrix_apply (G B : Matrix (Fin N) (Fin N) ℝ) (i k : Fin N) :
    star (admittanceMatrix G B i k) = (G i k : ℂ) - Complex.I * (B i k : ℂ) := by
  simp [sub_eq_add_neg]

/-- Polar complex bus voltage $v_i = u_i \exp(\mathrm{i} \theta_i)$ at bus `i`. -/
@[expose] noncomputable def polarVoltage (u θ : Fin N → ℝ) (i : Fin N) : ℂ :=
  (u i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))
lemma polarVoltage_def (u θ : Fin N → ℝ) :
    polarVoltage u θ = fun i ↦ (u i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) := rfl
@[simp, grind =] lemma polarVoltage_apply (u θ : Fin N → ℝ) (i : Fin N) :
    polarVoltage u θ i = (u i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) := rfl

/-- Complex nodal power load vector $s = s_R + \mathrm{i} s_I$ in `EuclideanSpace ℂ (Fin N)`. -/
@[expose] noncomputable def complexLoad (sR sI : Fin N → ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (sR i : ℂ) + Complex.I * (sI i : ℂ)
lemma complexLoad_def (sR sI : Fin N → ℝ) :
    complexLoad sR sI = WithLp.toLp 2 fun i ↦ (sR i : ℂ) + Complex.I * (sI i : ℂ) := rfl
@[simp, grind =] lemma complexLoad_apply (sR sI : Fin N → ℝ) (i : Fin N) :
    complexLoad sR sI i = (sR i : ℂ) + Complex.I * (sI i : ℂ) := rfl

/-- Nodal complex power injection $\mathrm{diag}(v v^{\mathsf{H}} Y^{\mathsf{H}})$. -/
@[expose] noncomputable def complexPowerInjection (Y : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Matrix.diag (Matrix.vecMulVec v (star v) * Yᴴ))
lemma complexPowerInjection_def (Y : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    complexPowerInjection Y v = WithLp.toLp 2 (Matrix.diag (Matrix.vecMulVec v (star v) * Yᴴ)) :=
  rfl
/-- Pointwise formula $\mathrm{diag}(v v^{\mathsf{H}} Y^{\mathsf{H}})_i =
\sum_k v_i \overline{v_k} \overline{Y_{ik}}$. -/
@[simp, grind =] theorem complexPowerInjection_apply (Y : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) (i : Fin N) :
    complexPowerInjection Y v i = ∑ k : Fin N, v i * star (v k) * star (Y i k) := by
  simp [complexPowerInjection_def, Matrix.mul_apply, Matrix.vecMulVec_apply]

section AdmittancePolar
variable (G B : Matrix (Fin N) (Fin N) ℝ) (u θ : Fin N → ℝ)

/-- Polar active power injection $p_i(u, \theta)$ at bus `i`. -/
@[expose] noncomputable def activePower (i : Fin N) : ℝ :=
  ∑ k : Fin N, u i * u k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))
lemma activePower_def (i : Fin N) : activePower G B u θ i =
    ∑ k : Fin N, u i * u k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := rfl
/-- Polar reactive power injection $q_i(u, \theta)$ at bus `i`. -/
@[expose] noncomputable def reactivePower (i : Fin N) : ℝ :=
  -∑ k : Fin N, u i * u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k))
lemma reactivePower_def (i : Fin N) : reactivePower G B u θ i =
    -∑ k : Fin N, u i * u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k)) := rfl
/-- Admittance-rotation duality $q_i(G, B, u, \theta) = p_i(-B, G, u, \theta)$. -/
theorem reactivePower_eq_activePower_neg_swap (i : Fin N) :
    reactivePower G B u θ i = activePower (-B) G u θ i := by
  rw [reactivePower_def, activePower_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.neg_apply]; ring

/-- Exact polar identity $\mathrm{diag}(v v^{\mathsf{H}} Y^{\mathsf{H}})_i = p_i(u, \theta) +
\mathrm{i} q_i(u, \theta)$. -/
theorem complexPowerInjection_polar_eq (i : Fin N) :
    complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) i =
      (activePower G B u θ i : ℂ) + Complex.I * (reactivePower G B u θ i : ℂ) := by
  have hterm (k : Fin N) :
      polarVoltage u θ i * star (polarVoltage u θ k) * star (admittanceMatrix G B i k) =
        ((u i * u k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) : ℝ) : ℂ) +
          Complex.I * ((-(u i * u k *
            (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k))) : ℝ) : ℂ) := by
    have hexp (φ : ℝ) : Complex.exp (Complex.I * (φ : ℂ)) =
        (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I]; simp [mul_comm]
    rw [polarVoltage_apply, polarVoltage_apply, hexp (θ i), hexp (θ k),
      star_admittanceMatrix_apply]
    apply Complex.ext <;>
      (simp only [RCLike.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_sub, Real.sin_sub]; ring)
  simp_rw [complexPowerInjection_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [activePower_def, reactivePower_def, ← Finset.sum_neg_distrib]; simp
lemma complexPowerInjection_polar_re (i : Fin N) :
    (complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) i).re =
      activePower G B u θ i := by rw [complexPowerInjection_polar_eq]; simp
lemma complexPowerInjection_polar_im (i : Fin N) :
    (complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) i).im =
      reactivePower G B u θ i := by rw [complexPowerInjection_polar_eq]; simp

end AdmittancePolar
end ComplexPolarModel

/-! ### 2. Real State Packing, Feasible Box, and Optimization Equivalence -/

section StatePackingAndBox
variable {N : ℕ}

private def powerFlowIdxEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr i => ⟨N + i.1, by omega⟩
  invFun idx := if h : idx.1 < N then .inl ⟨idx.1, h⟩ else .inr ⟨idx.1 - N, by omega⟩
  left_inv
    | .inl i => by simp [i.2]
    | .inr i => by
      have hnot : ¬ (N + i.1 < N) := by omega
      simp [hnot]
  right_inv idx := by
    by_cases h : idx.1 < N
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by change N + (idx.1 - N) = idx.1; omega)
private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (g : Fin (2 * N) → M) :
    (∑ idx : Fin (2 * N), g idx) =
      (∑ i : Fin N, g ⟨i.1, by omega⟩) + (∑ i : Fin N, g ⟨N + i.1, by omega⟩) := by
  rw [← Equiv.sum_comp (powerFlowIdxEquiv N) g, Fintype.sum_sum_type]; rfl

/-- Voltage-magnitude coordinate vector $u \in \mathbb{R}^N$ extracted from `x`. -/
@[expose] def voltageCoord (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) : ℝ := x ⟨i.1, by omega⟩
lemma voltageCoord_def (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    voltageCoord x i = x ⟨i.1, by omega⟩ := rfl
/-- Voltage-angle coordinate vector $\theta \in \mathbb{R}^N$ extracted from `x`. -/
@[expose] def angleCoord (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) : ℝ :=
  x ⟨N + i.1, by omega⟩
lemma angleCoord_def (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    angleCoord x i = x ⟨N + i.1, by omega⟩ := rfl
/-- Packing of `u` and `θ` into `EuclideanSpace ℝ (Fin (2 * N))`. -/
@[expose] noncomputable def packPowerFlowState (u θ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun idx ↦ if h : idx.1 < N then u ⟨idx.1, h⟩ else θ ⟨idx.1 - N, by omega⟩
lemma packPowerFlowState_def (u θ : Fin N → ℝ) : packPowerFlowState u θ =
    WithLp.toLp 2 fun idx ↦ if h : idx.1 < N then u ⟨idx.1, h⟩ else θ ⟨idx.1 - N, by omega⟩ := rfl
lemma packPowerFlowState_apply (u θ : Fin N → ℝ) (idx : Fin (2 * N)) : packPowerFlowState u θ idx =
    if h : idx.1 < N then u ⟨idx.1, h⟩ else θ ⟨idx.1 - N, by omega⟩ := rfl
@[simp, grind =] theorem voltageCoord_packPowerFlowState (u θ : Fin N → ℝ) :
    voltageCoord (packPowerFlowState u θ) = u := by
  ext i; simp [voltageCoord_def, packPowerFlowState_apply, i.2]
@[simp, grind =] theorem angleCoord_packPowerFlowState (u θ : Fin N → ℝ) :
    angleCoord (packPowerFlowState u θ) = θ := by
  ext i
  have hnot : ¬ (N + i.1 < N) := by omega
  simp [angleCoord_def, packPowerFlowState_apply, hnot]
@[simp] theorem packPowerFlowState_voltageCoord_angleCoord (x : EuclideanSpace ℝ (Fin (2 * N))) :
    packPowerFlowState (voltageCoord x) (angleCoord x) = x := by
  refine PiLp.ext fun idx ↦ ?_
  rw [packPowerFlowState_apply]; split_ifs with h
  · rfl
  · rw [angleCoord_def]; exact congr_arg x.ofLp (Fin.ext (by change N + (idx.1 - N) = idx.1; omega))
@[simp] lemma voltageCoord_zero : voltageCoord (0 : EuclideanSpace ℝ (Fin (2 * N))) = 0 := rfl
@[simp] lemma angleCoord_zero : angleCoord (0 : EuclideanSpace ℝ (Fin (2 * N))) = 0 := rfl
@[simp] lemma voltageCoord_add (x y : EuclideanSpace ℝ (Fin (2 * N))) :
    voltageCoord (x + y) = voltageCoord x + voltageCoord y := rfl
@[simp] lemma angleCoord_add (x y : EuclideanSpace ℝ (Fin (2 * N))) :
    angleCoord (x + y) = angleCoord x + angleCoord y := rfl
@[simp] lemma voltageCoord_sub (x y : EuclideanSpace ℝ (Fin (2 * N))) :
    voltageCoord (x - y) = voltageCoord x - voltageCoord y := rfl
@[simp] lemma angleCoord_sub (x y : EuclideanSpace ℝ (Fin (2 * N))) :
    angleCoord (x - y) = angleCoord x - angleCoord y := rfl
@[simp] lemma voltageCoord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    voltageCoord (c • x) = c • voltageCoord x := rfl
@[simp] lemma angleCoord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    angleCoord (c • x) = c • angleCoord x := rfl
@[simp] lemma packPowerFlowState_zero :
    packPowerFlowState (0 : Fin N → ℝ) (0 : Fin N → ℝ) = 0 :=
  PiLp.ext fun idx ↦ by simp [packPowerFlowState_apply]
lemma packPowerFlowState_add (u₁ θ₁ u₂ θ₂ : Fin N → ℝ) :
    packPowerFlowState (u₁ + u₂) (θ₁ + θ₂) =
      packPowerFlowState u₁ θ₁ + packPowerFlowState u₂ θ₂ :=
  PiLp.ext fun idx ↦ by
    simp only [packPowerFlowState_apply, PiLp.add_apply, Pi.add_apply]; split_ifs <;> rfl
lemma packPowerFlowState_smul (c : ℝ) (u θ : Fin N → ℝ) :
    packPowerFlowState (c • u) (c • θ) = c • packPowerFlowState u θ :=
  PiLp.ext fun idx ↦ by
    simp only [packPowerFlowState_apply, PiLp.smul_apply, Pi.smul_apply]; split_ifs <;> rfl

/-- Continuous linear map extracting `voltageCoord x`. -/
@[expose] noncomputable def voltageProjL : EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj ⟨i.1, by omega⟩
lemma voltageProjL_def :
    voltageProjL (N := N) = ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj ⟨i.1, by omega⟩ :=
  rfl
@[simp, grind =] lemma voltageProjL_apply (x : EuclideanSpace ℝ (Fin (2 * N))) :
    voltageProjL x = voltageCoord x := rfl
/-- Continuous linear map extracting `angleCoord x`. -/
@[expose] noncomputable def angleProjL : EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj ⟨N + i.1, by omega⟩
lemma angleProjL_def : angleProjL (N := N) =
    ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj ⟨N + i.1, by omega⟩ := rfl
@[simp, grind =] lemma angleProjL_apply (x : EuclideanSpace ℝ (Fin (2 * N))) :
    angleProjL x = angleCoord x := rfl
/-- Continuous linear state isomorphism `EuclideanSpace ℝ (Fin (2 * N)) ≃L[ℝ] (Fin N → ℝ) × ...`. -/
@[expose] noncomputable def powerFlowStateEquivL :
    EuclideanSpace ℝ (Fin (2 * N)) ≃L[ℝ] (Fin N → ℝ) × (Fin N → ℝ) where
  toFun x := (voltageCoord x, angleCoord x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := packPowerFlowState p.1 p.2
  left_inv := packPowerFlowState_voltageCoord_angleCoord
  right_inv p := Prod.ext (voltageCoord_packPowerFlowState p.1 p.2)
    (angleCoord_packPowerFlowState p.1 p.2)
  continuous_toFun := (voltageProjL.prod angleProjL).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 fun _ : Fin (2 * N) ↦ ℝ).comp <|
    continuous_pi fun idx ↦ by
      by_cases h : idx.1 < N
      · simp only [h, ↓reduceDIte]
        exact (continuous_apply (⟨idx.1, h⟩ : Fin N)).comp continuous_fst
      · simp only [h, ↓reduceDIte]
        exact (continuous_apply (⟨idx.1 - N, by omega⟩ : Fin N)).comp continuous_snd
@[simp, grind =] lemma powerFlowStateEquivL_apply (x : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowStateEquivL x = (voltageCoord x, angleCoord x) := rfl
@[simp, grind =] lemma powerFlowStateEquivL_symm_apply (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    powerFlowStateEquivL.symm p = packPowerFlowState p.1 p.2 := rfl

/-- Euclidean inner product of `packPowerFlowState u θ` with `y`. -/
theorem inner_packPowerFlowState_left (u θ : Fin N → ℝ) (y : EuclideanSpace ℝ (Fin (2 * N))) :
    ⟪packPowerFlowState u θ, y⟫ =
      (∑ i : Fin N, u i * voltageCoord y i) + (∑ i : Fin N, θ i * angleCoord y i) := by
  rw [PiLp.inner_apply, sum_fin_two_mul]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change y ⟨i.1, _⟩ * packPowerFlowState u θ ⟨i.1, _⟩ = u i * voltageCoord y i
    simp [packPowerFlowState_apply, i.2, voltageCoord_def, mul_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (N + i.1 < N) := by omega
    change y ⟨N + i.1, _⟩ * packPowerFlowState u θ ⟨N + i.1, _⟩ = θ i * angleCoord y i
    simp [packPowerFlowState_apply, hnot, angleCoord_def, mul_comm]
/-- Euclidean inner product of two packed power-flow states. -/
theorem inner_packPowerFlowState (u₁ θ₁ u₂ θ₂ : Fin N → ℝ) :
    ⟪packPowerFlowState u₁ θ₁, packPowerFlowState u₂ θ₂⟫ =
      (∑ i : Fin N, u₁ i * u₂ i) + (∑ i : Fin N, θ₁ i * θ₂ i) := by
  simp [inner_packPowerFlowState_left]
/-- Isometric squared-norm identity $\|(u, \theta)\|^2 = \sum_i u_i^2 + \sum_i \theta_i^2$. -/
theorem norm_packPowerFlowState_sq (u θ : Fin N → ℝ) :
    ‖packPowerFlowState u θ‖ ^ 2 = (∑ i : Fin N, u i ^ 2) + (∑ i : Fin N, θ i ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_packPowerFlowState]; simp [sq]

/-- Box constraint set $[u_{\min}, u_{\max}]^N \times [-\pi, \pi]^N$. -/
@[expose] def powerFlowBox (N : ℕ) (uMin uMax : ℝ) : Set (EuclideanSpace ℝ (Fin (2 * N))) :=
  {x | (∀ i : Fin N, uMin ≤ voltageCoord x i ∧ voltageCoord x i ≤ uMax) ∧
    (∀ i : Fin N, -Real.pi ≤ angleCoord x i ∧ angleCoord x i ≤ Real.pi)}
lemma powerFlowBox_def (N : ℕ) (uMin uMax : ℝ) : powerFlowBox N uMin uMax =
    {x | (∀ i : Fin N, uMin ≤ voltageCoord x i ∧ voltageCoord x i ≤ uMax) ∧
      (∀ i : Fin N, -Real.pi ≤ angleCoord x i ∧ angleCoord x i ≤ Real.pi)} := rfl
@[simp, grind =] lemma mem_powerFlowBox_iff {uMin uMax : ℝ} {x : EuclideanSpace ℝ (Fin (2 * N))} :
    x ∈ powerFlowBox N uMin uMax ↔
      (∀ i : Fin N, uMin ≤ voltageCoord x i ∧ voltageCoord x i ≤ uMax) ∧
        (∀ i : Fin N, -Real.pi ≤ angleCoord x i ∧ angleCoord x i ≤ Real.pi) := Iff.rfl
@[grind =] lemma packPowerFlowState_mem_powerFlowBox_iff {uMin uMax : ℝ}
    {u θ : Fin N → ℝ} : packPowerFlowState u θ ∈ powerFlowBox N uMin uMax ↔
      (∀ i : Fin N, uMin ≤ u i ∧ u i ≤ uMax) ∧ (∀ i : Fin N, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) := by
  simp [mem_powerFlowBox_iff]
private lemma powerFlowBox_eq_preimage (N : ℕ) (uMin uMax : ℝ) :
    powerFlowBox N uMin uMax = powerFlowStateEquivL ⁻¹'
      ((Set.pi Set.univ fun _ : Fin N ↦ Set.Icc uMin uMax) ×ˢ
        (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi)) := by
  ext x; simp only [mem_powerFlowBox_iff, Set.mem_preimage, powerFlowStateEquivL_apply,
    Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc]
/-- Whenever `uMin ≤ uMax`, `powerFlowBox N uMin uMax` is nonempty. -/
theorem nonempty_powerFlowBox {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    (powerFlowBox N uMin uMax).Nonempty :=
  ⟨packPowerFlowState (fun _ ↦ uMin) (fun _ ↦ 0), packPowerFlowState_mem_powerFlowBox_iff.mpr
    ⟨fun _ ↦ ⟨le_rfl, hu⟩, fun _ ↦ ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩⟩
/-- `powerFlowBox N uMin uMax` is compact in `EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem isCompact_powerFlowBox (N : ℕ) (uMin uMax : ℝ) : IsCompact (powerFlowBox N uMin uMax) := by
  rw [powerFlowBox_eq_preimage]
  exact powerFlowStateEquivL.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
/-- `powerFlowBox N uMin uMax` is closed in `EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem isClosed_powerFlowBox (N : ℕ) (uMin uMax : ℝ) : IsClosed (powerFlowBox N uMin uMax) :=
  (isCompact_powerFlowBox N uMin uMax).isClosed
/-- `powerFlowBox N uMin uMax` is bounded in `EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem isBounded_powerFlowBox (N : ℕ) (uMin uMax : ℝ) :
    Bornology.IsBounded (powerFlowBox N uMin uMax) := (isCompact_powerFlowBox N uMin uMax).isBounded
/-- `powerFlowBox N uMin uMax` is convex in `EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem convex_powerFlowBox (N : ℕ) (uMin uMax : ℝ) : Convex ℝ (powerFlowBox N uMin uMax) := by
  rw [powerFlowBox_eq_preimage]
  exact ((convex_pi fun _ _ ↦ convex_Icc uMin uMax).prod
    (convex_pi fun _ _ ↦ convex_Icc (-Real.pi) Real.pi)).linear_preimage
    powerFlowStateEquivL.toLinearEquiv.toLinearMap

section ResidualEquivalence
variable (G B : Matrix (Fin N) (Fin N) ℝ) (sR sI : Fin N → ℝ)

/-- Stacked real power-flow residual $(p(u, \theta) - s_R,\; q(u, \theta) - s_I)$. -/
@[expose] noncomputable def powerFlowResidual (x : EuclideanSpace ℝ (Fin (2 * N))) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  packPowerFlowState (fun i ↦ activePower G B (voltageCoord x) (angleCoord x) i - sR i)
    (fun i ↦ reactivePower G B (voltageCoord x) (angleCoord x) i - sI i)
lemma powerFlowResidual_def (x : EuclideanSpace ℝ (Fin (2 * N))) : powerFlowResidual G B sR sI x =
    packPowerFlowState (fun i ↦ activePower G B (voltageCoord x) (angleCoord x) i - sR i)
      (fun i ↦ reactivePower G B (voltageCoord x) (angleCoord x) i - sI i) := rfl
@[simp, grind =] lemma voltageCoord_powerFlowResidual (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i : Fin N) : voltageCoord (powerFlowResidual G B sR sI x) i =
      activePower G B (voltageCoord x) (angleCoord x) i - sR i := by simp [powerFlowResidual_def]
@[simp, grind =] lemma angleCoord_powerFlowResidual (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i : Fin N) : angleCoord (powerFlowResidual G B sR sI x) i =
      reactivePower G B (voltageCoord x) (angleCoord x) i - sI i := by simp [powerFlowResidual_def]

/-- Exact Euclidean norm equality between $F(v) - s$ and $F_{\mathrm{PF}}(u, \theta)$. -/
theorem norm_complexPowerInjection_sub_eq_norm_powerFlowResidual (u θ : Fin N → ℝ) :
    ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) - complexLoad sR sI‖ =
      ‖powerFlowResidual G B sR sI (packPowerFlowState u θ)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    powerFlowResidual_def, norm_packPowerFlowState_sq, ← Finset.sum_add_distrib]
  simp only [voltageCoord_packPowerFlowState, angleCoord_packPowerFlowState]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) -
      complexLoad sR sI) i = ((activePower G B u θ i - sR i : ℝ) : ℂ) +
        Complex.I * ((reactivePower G B u θ i - sI i : ℝ) : ℂ) := by
    rw [PiLp.sub_apply, complexPowerInjection_polar_eq, complexLoad_apply]; push_cast; ring
  rw [hsub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

/-- Equivalence between constrained global minimization of $\|F_{\mathrm{PF}}(x)\|$ and
$\|F(v(u', \theta')) - s\|$. -/
theorem isMinOn_norm_powerFlowResidual_packPowerFlowState_iff (u θ : Fin N → ℝ) (uMin uMax : ℝ) :
    IsMinOn (fun x ↦ ‖powerFlowResidual G B sR sI x‖) (powerFlowBox N uMin uMax)
        (packPowerFlowState u θ) ↔
      ∀ u' θ' : Fin N → ℝ, (∀ i : Fin N, uMin ≤ u' i ∧ u' i ≤ uMax) →
        (∀ i : Fin N, -Real.pi ≤ θ' i ∧ θ' i ≤ Real.pi) →
          ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) - complexLoad sR sI‖ ≤
            ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u' θ') -
              complexLoad sR sI‖ := by
  rw [isMinOn_iff]; refine ⟨fun hmin u' θ' hu' hθ' ↦ ?_, fun hmin x hx ↦ ?_⟩
  · rw [norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
      norm_complexPowerInjection_sub_eq_norm_powerFlowResidual]
    exact hmin _ (packPowerFlowState_mem_powerFlowBox_iff.mpr ⟨hu', hθ'⟩)
  · rw [← packPowerFlowState_voltageCoord_angleCoord x,
      ← norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
      ← norm_complexPowerInjection_sub_eq_norm_powerFlowResidual]
    exact hmin (voltageCoord x) (angleCoord x) hx.1 hx.2

/-- Characterization of constrained global minimizers `x ∈ powerFlowBox N uMin uMax` of
`‖powerFlowResidual G B sR sI x‖`. -/
theorem isMinOn_norm_powerFlowResidual_iff (uMin uMax : ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    (x ∈ powerFlowBox N uMin uMax ∧
        IsMinOn (fun z ↦ ‖powerFlowResidual G B sR sI z‖) (powerFlowBox N uMin uMax) x) ↔
      (∀ i : Fin N, uMin ≤ voltageCoord x i ∧ voltageCoord x i ≤ uMax) ∧
      (∀ i : Fin N, -Real.pi ≤ angleCoord x i ∧ angleCoord x i ≤ Real.pi) ∧
      ∀ u' θ' : Fin N → ℝ, (∀ i : Fin N, uMin ≤ u' i ∧ u' i ≤ uMax) →
        (∀ i : Fin N, -Real.pi ≤ θ' i ∧ θ' i ≤ Real.pi) →
          ‖complexPowerInjection (admittanceMatrix G B)
              (polarVoltage (voltageCoord x) (angleCoord x)) - complexLoad sR sI‖ ≤
            ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u' θ') -
              complexLoad sR sI‖ := by
  conv_lhs => rw [← packPowerFlowState_voltageCoord_angleCoord x]
  rw [packPowerFlowState_mem_powerFlowBox_iff,
    isMinOn_norm_powerFlowResidual_packPowerFlowState_iff, and_assoc]

end ResidualEquivalence
end StatePackingAndBox

/-! ### 3. Partial Derivatives, Fréchet Jacobian, Lipschitz Bound, and Gradients -/

section DerivativesAndJacobian
variable {N : ℕ}

section Partials
variable (G B : Matrix (Fin N) (Fin N) ℝ) (u θ : Fin N → ℝ)

/-- Diagonal voltage partial derivative $\partial p_i / \partial u_i$ of active power at bus `i`. -/
@[expose] noncomputable def dpDuDiag (i : Fin N) : ℝ := 2 * G i i * u i +
  ∑ k ∈ Finset.univ.erase i, u k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))
lemma dpDuDiag_def (i : Fin N) : dpDuDiag G B u θ i = 2 * G i i * u i +
    ∑ k ∈ Finset.univ.erase i,
      u k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := rfl
/-- Off-diagonal voltage partial derivative $\partial p_i / \partial u_k$ ($k \neq i$). -/
@[expose] noncomputable def dpDuOffDiag (i k : Fin N) : ℝ :=
  u i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))
lemma dpDuOffDiag_def (i k : Fin N) : dpDuOffDiag G B u θ i k =
    u i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := rfl
/-- Diagonal angle partial derivative $\partial p_i / \partial \theta_i$ of active power. -/
@[expose] noncomputable def dpDthetaDiag (i : Fin N) : ℝ := ∑ k ∈ Finset.univ.erase i,
  u k * u i * (-G i k * Real.sin (θ i - θ k) + B i k * Real.cos (θ i - θ k))
lemma dpDthetaDiag_def (i : Fin N) : dpDthetaDiag G B u θ i = ∑ k ∈ Finset.univ.erase i,
    u k * u i * (-G i k * Real.sin (θ i - θ k) + B i k * Real.cos (θ i - θ k)) := rfl
/-- Off-diagonal angle partial derivative $\partial p_i / \partial \theta_k$ ($k \neq i$). -/
@[expose] noncomputable def dpDthetaOffDiag (i k : Fin N) : ℝ :=
  -u i * u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k))
lemma dpDthetaOffDiag_def (i k : Fin N) : dpDthetaOffDiag G B u θ i k =
    -u i * u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k)) := rfl
/-- Diagonal voltage partial derivative $\partial q_i / \partial u_i$ of reactive power. -/
@[expose] noncomputable def dqDuDiag (i : Fin N) : ℝ := -2 * B i i * u i -
  ∑ k ∈ Finset.univ.erase i, u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k))
lemma dqDuDiag_def (i : Fin N) : dqDuDiag G B u θ i = -2 * B i i * u i -
    ∑ k ∈ Finset.univ.erase i,
      u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k)) := rfl
/-- Off-diagonal voltage partial derivative $\partial q_i / \partial u_k$ ($k \neq i$). -/
@[expose] noncomputable def dqDuOffDiag (i k : Fin N) : ℝ :=
  -u i * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k))
lemma dqDuOffDiag_def (i k : Fin N) : dqDuOffDiag G B u θ i k =
    -u i * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k)) := rfl
/-- Diagonal angle partial derivative $\partial q_i / \partial \theta_i$ of reactive power. -/
@[expose] noncomputable def dqDthetaDiag (i : Fin N) : ℝ := ∑ k ∈ Finset.univ.erase i,
  u k * u i * (B i k * Real.sin (θ i - θ k) + G i k * Real.cos (θ i - θ k))
lemma dqDthetaDiag_def (i : Fin N) : dqDthetaDiag G B u θ i = ∑ k ∈ Finset.univ.erase i,
    u k * u i * (B i k * Real.sin (θ i - θ k) + G i k * Real.cos (θ i - θ k)) := rfl
/-- Off-diagonal angle partial derivative $\partial q_i / \partial \theta_k$ ($k \neq i$). -/
@[expose] noncomputable def dqDthetaOffDiag (i k : Fin N) : ℝ :=
  -u k * u i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))
lemma dqDthetaOffDiag_def (i k : Fin N) : dqDthetaOffDiag G B u θ i k =
    -u k * u i * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)) := rfl

end Partials

section Gradients
variable (G B : Matrix (Fin N) (Fin N) ℝ)

/-- Analytical Euclidean gradient $\nabla p_i(x) \in \mathbb{R}^{2N}$ of active power at bus `i`. -/
@[expose] noncomputable def activePowerGrad (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  packPowerFlowState
    (fun k ↦ if k = i then dpDuDiag G B (voltageCoord x) (angleCoord x) i
      else dpDuOffDiag G B (voltageCoord x) (angleCoord x) i k)
    (fun k ↦ if k = i then dpDthetaDiag G B (voltageCoord x) (angleCoord x) i
      else dpDthetaOffDiag G B (voltageCoord x) (angleCoord x) i k)
lemma activePowerGrad_def (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    activePowerGrad G B x i = packPowerFlowState
      (fun k ↦ if k = i then dpDuDiag G B (voltageCoord x) (angleCoord x) i
        else dpDuOffDiag G B (voltageCoord x) (angleCoord x) i k)
      (fun k ↦ if k = i then dpDthetaDiag G B (voltageCoord x) (angleCoord x) i
        else dpDthetaOffDiag G B (voltageCoord x) (angleCoord x) i k) := rfl
@[simp, grind =] lemma voltageCoord_activePowerGrad (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i k : Fin N) : voltageCoord (activePowerGrad G B x i) k =
      if k = i then dpDuDiag G B (voltageCoord x) (angleCoord x) i
      else dpDuOffDiag G B (voltageCoord x) (angleCoord x) i k := by simp [activePowerGrad_def]
@[simp, grind =] lemma angleCoord_activePowerGrad (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i k : Fin N) : angleCoord (activePowerGrad G B x i) k =
      if k = i then dpDthetaDiag G B (voltageCoord x) (angleCoord x) i
      else dpDthetaOffDiag G B (voltageCoord x) (angleCoord x) i k := by simp [activePowerGrad_def]

/-- Analytical Euclidean gradient $\nabla q_i(x) \in \mathbb{R}^{2N}$ of reactive power at `i`. -/
@[expose] noncomputable def reactivePowerGrad (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  packPowerFlowState
    (fun k ↦ if k = i then dqDuDiag G B (voltageCoord x) (angleCoord x) i
      else dqDuOffDiag G B (voltageCoord x) (angleCoord x) i k)
    (fun k ↦ if k = i then dqDthetaDiag G B (voltageCoord x) (angleCoord x) i
      else dqDthetaOffDiag G B (voltageCoord x) (angleCoord x) i k)
lemma reactivePowerGrad_def (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    reactivePowerGrad G B x i = packPowerFlowState
      (fun k ↦ if k = i then dqDuDiag G B (voltageCoord x) (angleCoord x) i
        else dqDuOffDiag G B (voltageCoord x) (angleCoord x) i k)
      (fun k ↦ if k = i then dqDthetaDiag G B (voltageCoord x) (angleCoord x) i
        else dqDthetaOffDiag G B (voltageCoord x) (angleCoord x) i k) := rfl
@[simp, grind =] lemma voltageCoord_reactivePowerGrad (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i k : Fin N) : voltageCoord (reactivePowerGrad G B x i) k =
      if k = i then dqDuDiag G B (voltageCoord x) (angleCoord x) i
      else dqDuOffDiag G B (voltageCoord x) (angleCoord x) i k := by simp [reactivePowerGrad_def]
@[simp, grind =] lemma angleCoord_reactivePowerGrad (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i k : Fin N) : angleCoord (reactivePowerGrad G B x i) k =
      if k = i then dqDthetaDiag G B (voltageCoord x) (angleCoord x) i
      else dqDthetaOffDiag G B (voltageCoord x) (angleCoord x) i k := by
  simp [reactivePowerGrad_def]
lemma reactivePowerGrad_eq_activePowerGrad_neg_swap (x : EuclideanSpace ℝ (Fin (2 * N)))
    (i : Fin N) : reactivePowerGrad G B x i = activePowerGrad (-B) G x i := by
  rw [reactivePowerGrad_def, activePowerGrad_def]
  congr 1 <;> ext k <;> split_ifs with hk
  · rw [dqDuDiag_def, dpDuDiag_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congr_arg₂ (· + ·) (by simp only [Matrix.neg_apply]; ring)
      (Finset.sum_congr rfl fun m _ ↦ by simp only [Matrix.neg_apply]; ring)
  · rw [dqDuOffDiag_def, dpDuOffDiag_def]; simp only [Matrix.neg_apply]; ring
  · rw [dqDthetaDiag_def, dpDthetaDiag_def]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [Matrix.neg_apply]; ring
  · rw [dqDthetaOffDiag_def, dpDthetaOffDiag_def]; simp only [Matrix.neg_apply]; ring

private lemma contDiff_activePower_state {n : ℕ∞ω} (i : Fin N) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin (2 * N)) ↦
      activePower G B (voltageCoord x) (angleCoord x) i) := by
  refine ContDiff.sum fun k _ ↦ ?_
  have hu (m : Fin N) : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin (2 * N)) ↦ voltageCoord x m) :=
    ((ContinuousLinearMap.proj m).comp voltageProjL).contDiff
  have hθ (m : Fin N) : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin (2 * N)) ↦ angleCoord x m) :=
    ((ContinuousLinearMap.proj m).comp angleProjL).contDiff
  exact ((hu i).mul (hu k)).mul
    ((contDiff_const.mul (Real.contDiff_cos.comp ((hθ i).sub (hθ k)))).add
      (contDiff_const.mul (Real.contDiff_sin.comp ((hθ i).sub (hθ k)))))

/-- Exact Euclidean gradient of $z \mapsto p_i(u(z), \theta(z))$ at `x`. -/
theorem hasGradientAt_activePower (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    HasGradientAt (fun z ↦ activePower G B (voltageCoord z) (angleCoord z) i)
      (activePowerGrad G B x i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let uL (m : Fin N) : EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj m).comp voltageProjL
  let θL (m : Fin N) : EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj m).comp angleProjL
  have hθd (k : Fin N) : HasFDerivAt (fun z ↦ angleCoord z i - angleCoord z k) (θL i - θL k) x :=
    (θL i).hasFDerivAt.sub (θL k).hasFDerivAt
  have hcos (k : Fin N) : HasFDerivAt (fun z ↦ Real.cos (angleCoord z i - angleCoord z k))
      ((-Real.sin (angleCoord x i - angleCoord x k)) • (θL i - θL k)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (angleCoord x i - angleCoord x k)).comp_hasFDerivAt x (hθd k)
  have hsin (k : Fin N) : HasFDerivAt (fun z ↦ Real.sin (angleCoord z i - angleCoord z k))
      (Real.cos (angleCoord x i - angleCoord x k) • (θL i - θL k)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (angleCoord x i - angleCoord x k)).comp_hasFDerivAt x (hθd k)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
    ((uL i).hasFDerivAt (x := x) |>.mul ((uL k).hasFDerivAt (x := x))).mul
      (((hcos k).const_mul (G i k)).add ((hsin k).const_mul (B i k)))
  have hsum_fn : (∑ k : Fin N, ((⇑(uL i) * ⇑(uL k)) *
      ((fun z ↦ G i k * Real.cos (angleCoord z i - angleCoord z k)) +
        fun z ↦ B i k * Real.sin (angleCoord z i - angleCoord z k)))) =
      fun z ↦ activePower G B (voltageCoord z) (angleCoord z) i := by
    ext z; simp [uL, activePower_def]
  rw [hsum_fn] at hsum; refine hsum.congr_fderiv ?_; ext h
  have hsplit (d : ℝ) (f w : Fin N → ℝ) : (∑ k : Fin N, (if k = i then d else f k) * w k) =
      d * w i + ∑ k ∈ Finset.univ.erase i, f k * w k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [↓reduceIte]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  have hmerge (a : ℝ) (f₁ f₂ f₃ f₄ : Fin N → ℝ) :
      a + (∑ k ∈ Finset.univ.erase i, f₁ k) + (∑ k ∈ Finset.univ.erase i, f₂ k) +
          ((∑ k ∈ Finset.univ.erase i, f₃ k) + ∑ k ∈ Finset.univ.erase i, f₄ k) =
        a + ∑ k ∈ Finset.univ.erase i, (f₁ k + f₂ k + f₃ k + f₄ k) := by
    simp only [Finset.sum_add_distrib]; abel
  rw [InnerProductSpace.toDual_apply_apply, activePowerGrad_def, inner_packPowerFlowState_left,
    hsplit, hsplit, dpDuDiag_def, dpDthetaDiag_def, add_mul, Finset.sum_mul, Finset.sum_mul,
    hmerge]
  simp only [uL, θL, sum_apply, add_apply, sub_apply, smul_apply, Pi.mul_apply, Pi.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, voltageProjL_apply,
    angleProjL_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, Real.cos_zero, Real.sin_zero]
  exact congr_arg₂ (· + ·) (by ring)
    (Finset.sum_congr rfl fun k _ ↦ by rw [dpDuOffDiag_def, dpDthetaOffDiag_def]; ring)

/-- Exact Euclidean gradient of $z \mapsto q_i(u(z), \theta(z))$ at `x`. -/
theorem hasGradientAt_reactivePower (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    HasGradientAt (fun z ↦ reactivePower G B (voltageCoord z) (angleCoord z) i)
      (reactivePowerGrad G B x i) x := by
  have hfun : (fun z ↦ reactivePower G B (voltageCoord z) (angleCoord z) i) =
      fun z ↦ activePower (-B) G (voltageCoord z) (angleCoord z) i :=
    funext fun z ↦ reactivePower_eq_activePower_neg_swap G B (voltageCoord z) (angleCoord z) i
  rw [hfun, reactivePowerGrad_eq_activePowerGrad_neg_swap]
  exact hasGradientAt_activePower (-B) G x i
@[simp] lemma gradient_activePower (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    gradient (fun z ↦ activePower G B (voltageCoord z) (angleCoord z) i) x =
      activePowerGrad G B x i := (hasGradientAt_activePower G B x i).gradient
@[simp] lemma gradient_reactivePower (x : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin N) :
    gradient (fun z ↦ reactivePower G B (voltageCoord z) (angleCoord z) i) x =
      reactivePowerGrad G B x i := (hasGradientAt_reactivePower G B x i).gradient

end Gradients

private lemma hasDerivAt_grad_line {f : EuclideanSpace ℝ (Fin (2 * N)) → ℝ}
    {x g dir : EuclideanSpace ℝ (Fin (2 * N))} (hf : HasGradientAt f g x) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + (t - t₀) • dir)) ⟪g, dir⟫ t₀ := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + (t - t₀) • dir) dir t₀ := by
    simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const dir).const_add x
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (2 * N))) g)
      (x + (t₀ - t₀) • dir) := by rw [sub_self, zero_smul, add_zero]; exact hf.hasFDerivAt
  simpa [Function.comp_def] using hf'.comp_hasDerivAt t₀ hcurve
private lemma pack_update_voltage_eq (u θ : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    packPowerFlowState (Function.update u k t) θ =
      packPowerFlowState u θ + (t - u k) • packPowerFlowState (Pi.single k 1) 0 :=
  PiLp.ext fun idx ↦ by
    simp only [packPowerFlowState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs with h
    · rcases eq_or_ne (⟨idx.1, h⟩ : Fin N) k with rfl | hki <;> simp [*]
    · simp
private lemma pack_update_angle_eq (u θ : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    packPowerFlowState u (Function.update θ k t) =
      packPowerFlowState u θ + (t - θ k) • packPowerFlowState 0 (Pi.single k 1) :=
  PiLp.ext fun idx ↦ by
    simp only [packPowerFlowState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs with h
    · simp
    · rcases eq_or_ne (⟨idx.1 - N, by omega⟩ : Fin N) k with rfl | hki <;> simp [*]
private lemma inner_single_voltage (g : EuclideanSpace ℝ (Fin (2 * N))) (k : Fin N) :
    ⟪g, packPowerFlowState (Pi.single k 1) 0⟫ = voltageCoord g k := by
  rw [real_inner_comm, inner_packPowerFlowState_left]; simp [Pi.single_apply]
private lemma inner_single_angle (g : EuclideanSpace ℝ (Fin (2 * N))) (k : Fin N) :
    ⟪g, packPowerFlowState 0 (Pi.single k 1)⟫ = angleCoord g k := by
  rw [real_inner_comm, inner_packPowerFlowState_left]; simp [Pi.single_apply]
private lemma hasDerivAt_activePower_voltage (G B : Matrix (Fin N) (Fin N) ℝ)
    (u θ : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t ↦ activePower G B (Function.update u k t) θ i)
      (if k = i then dpDuDiag G B u θ i else dpDuOffDiag G B u θ i k) (u k) := by
  have hd := hasDerivAt_grad_line (dir := packPowerFlowState (Pi.single k 1) 0)
    (hasGradientAt_activePower G B (packPowerFlowState u θ) i) (u k)
  simp_rw [← pack_update_voltage_eq, voltageCoord_packPowerFlowState,
    angleCoord_packPowerFlowState] at hd
  rw [inner_single_voltage] at hd; simpa using hd
private lemma hasDerivAt_activePower_angle (G B : Matrix (Fin N) (Fin N) ℝ)
    (u θ : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t ↦ activePower G B u (Function.update θ k t) i)
      (if k = i then dpDthetaDiag G B u θ i else dpDthetaOffDiag G B u θ i k) (θ k) := by
  have hd := hasDerivAt_grad_line (dir := packPowerFlowState 0 (Pi.single k 1))
    (hasGradientAt_activePower G B (packPowerFlowState u θ) i) (θ k)
  simp_rw [← pack_update_angle_eq, voltageCoord_packPowerFlowState,
    angleCoord_packPowerFlowState] at hd
  rw [inner_single_angle] at hd; simpa using hd
private lemma hasDerivAt_reactivePower_voltage (G B : Matrix (Fin N) (Fin N) ℝ)
    (u θ : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t ↦ reactivePower G B (Function.update u k t) θ i)
      (if k = i then dqDuDiag G B u θ i else dqDuOffDiag G B u θ i k) (u k) := by
  have hd := hasDerivAt_grad_line (dir := packPowerFlowState (Pi.single k 1) 0)
    (hasGradientAt_reactivePower G B (packPowerFlowState u θ) i) (u k)
  simp_rw [← pack_update_voltage_eq, voltageCoord_packPowerFlowState,
    angleCoord_packPowerFlowState] at hd
  rw [inner_single_voltage] at hd; simpa using hd

section JacobianAndMerit
variable (G B : Matrix (Fin N) (Fin N) ℝ)

/-- Explicit Fréchet Jacobian operator $DF_{\mathrm{PF}}(x)$ at state `x`. -/
@[expose] noncomputable def powerFlowJacobian (x : EuclideanSpace ℝ (Fin (2 * N))) :
    EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * N)) :=
  powerFlowStateEquivL.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i ↦ InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin (2 * N))) (activePowerGrad G B x i)).prod
      (ContinuousLinearMap.pi fun i ↦ InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin (2 * N))) (reactivePowerGrad G B x i)))
lemma powerFlowJacobian_def (x : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowJacobian G B x = powerFlowStateEquivL.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun i ↦ InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin (2 * N))) (activePowerGrad G B x i)).prod
        (ContinuousLinearMap.pi fun i ↦ InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin (2 * N))) (reactivePowerGrad G B x i))) := rfl
@[simp, grind =] lemma powerFlowJacobian_apply (x h : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowJacobian G B x h = packPowerFlowState (fun i ↦ ⟪activePowerGrad G B x i, h⟫)
      (fun i ↦ ⟪reactivePowerGrad G B x i, h⟫) := rfl
variable (sR sI : Fin N → ℝ)
/-- Smooth regularity of `powerFlowResidual G B sR sI` on `EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem contDiff_powerFlowResidual : ContDiff ℝ ⊤ (powerFlowResidual G B sR sI) := by
  change ContDiff ℝ ⊤ (powerFlowStateEquivL.symm ∘ fun x ↦
    (fun i ↦ activePower G B (voltageCoord x) (angleCoord x) i - sR i,
     fun i ↦ reactivePower G B (voltageCoord x) (angleCoord x) i - sI i))
  refine powerFlowStateEquivL.symm.contDiff.comp
    (ContDiff.prodMk (contDiff_pi.mpr fun i ↦ (contDiff_activePower_state G B i).sub contDiff_const)
      (contDiff_pi.mpr fun i ↦ ?_))
  simpa only [reactivePower_eq_activePower_neg_swap] using
    (contDiff_activePower_state (-B) G i).sub contDiff_const
/-- Exact Fréchet derivative of `powerFlowResidual G B sR sI` at any state `x`. -/
theorem hasFDerivAt_powerFlowResidual (x : EuclideanSpace ℝ (Fin (2 * N))) :
    HasFDerivAt (powerFlowResidual G B sR sI) (powerFlowJacobian G B x) x :=
  powerFlowStateEquivL.symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((hasFDerivAt_pi.mpr fun i ↦
        (hasGradientAt_activePower G B x i).hasFDerivAt.sub_const (sR i)).prodMk
      (hasFDerivAt_pi.mpr fun i ↦
        (hasGradientAt_reactivePower G B x i).hasFDerivAt.sub_const (sI i)))
@[simp] lemma fderiv_powerFlowResidual (x : EuclideanSpace ℝ (Fin (2 * N))) :
    fderiv ℝ (powerFlowResidual G B sR sI) x = powerFlowJacobian G B x :=
  (hasFDerivAt_powerFlowResidual G B sR sI x).fderiv
/-- Global Fréchet differentiability of `powerFlowResidual G B sR sI`. -/
theorem differentiable_powerFlowResidual : Differentiable ℝ (powerFlowResidual G B sR sI) :=
  fun x ↦ (hasFDerivAt_powerFlowResidual G B sR sI x).differentiableAt
/-- Existence of a constrained global minimizer of `‖powerFlowResidual G B sR sI x‖` on the box. -/
theorem exists_isMinOn_norm_powerFlowResidual {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    ∃ xStar ∈ powerFlowBox N uMin uMax,
      IsMinOn (fun x ↦ ‖powerFlowResidual G B sR sI x‖) (powerFlowBox N uMin uMax) xStar :=
  (isCompact_powerFlowBox N uMin uMax).exists_isMinOn (nonempty_powerFlowBox hu)
    (continuous_norm.comp (differentiable_powerFlowResidual G B sR sI).continuous).continuousOn
/-- Lipschitz continuity of `fderiv ℝ (powerFlowResidual G B sR sI)` on `powerFlowBox`. -/
theorem exists_lipschitz_fderiv_powerFlowResidual_on_box (uMin uMax : ℝ) :
    ∃ L_PF > 0, ∀ x ∈ powerFlowBox N uMin uMax, ∀ y ∈ powerFlowBox N uMin uMax,
      ‖fderiv ℝ (powerFlowResidual G B sR sI) x -
        fderiv ℝ (powerFlowResidual G B sR sI) y‖ ≤ L_PF * ‖x - y‖ := by
  let J := fderiv ℝ (powerFlowResidual G B sR sI)
  have hJ_smooth : ContDiff ℝ (2 : ℕ∞ω) J :=
    (contDiff_powerFlowResidual G B sR sI).fderiv_right le_top
  have hD2_cont : Continuous (fun z ↦ ‖fderiv ℝ J z‖) :=
    continuous_norm.comp (hJ_smooth.continuous_fderiv (by decide))
  obtain ⟨M, hM⟩ := ((isCompact_powerFlowBox N uMin uMax).image hD2_cont).bddAbove
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx y hy ↦ ?_⟩
  simpa [J] using (convex_powerFlowBox N uMin uMax).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hJ_smooth.differentiable (by decide) z)
    (fun z hz ↦ (hM ⟨z, hz, rfl⟩).trans (le_max_left M 1)) hy hx

/-- Analytical gradient of $\frac{1}{2}\|F_{\mathrm{PF}}(x)\|^2$. -/
@[expose] noncomputable def powerFlowHalfSqSumGrad (x : EuclideanSpace ℝ (Fin (2 * N))) :
    EuclideanSpace ℝ (Fin (2 * N)) := ∑ i : Fin N,
  ((activePower G B (voltageCoord x) (angleCoord x) i - sR i) • activePowerGrad G B x i +
    (reactivePower G B (voltageCoord x) (angleCoord x) i - sI i) • reactivePowerGrad G B x i)
lemma powerFlowHalfSqSumGrad_def (x : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowHalfSqSumGrad G B sR sI x = ∑ i : Fin N,
      ((activePower G B (voltageCoord x) (angleCoord x) i - sR i) • activePowerGrad G B x i +
        (reactivePower G B (voltageCoord x) (angleCoord x) i - sI i) • reactivePowerGrad G B x i) :=
  rfl
/-- Adjoint-Jacobian identity $(DF_{\mathrm{PF}}(x))^* F_{\mathrm{PF}}(x) =
\mathrm{powerFlowHalfSqSumGrad}(x)$. -/
theorem adjoint_fderiv_powerFlowResidual_apply (x : EuclideanSpace ℝ (Fin (2 * N))) :
    (ContinuousLinearMap.adjoint (fderiv ℝ (powerFlowResidual G B sR sI) x))
        (powerFlowResidual G B sR sI x) = powerFlowHalfSqSumGrad G B sR sI x :=
  ext_inner_right ℝ fun h ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, fderiv_powerFlowResidual, powerFlowResidual_def,
      powerFlowJacobian_apply, inner_packPowerFlowState, powerFlowHalfSqSumGrad_def, sum_inner,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
/-- Exact Euclidean gradient of $z \mapsto \frac{1}{2}\|F_{\mathrm{PF}}(z)\|^2$. -/
theorem hasGradientAt_half_norm_powerFlowResidual_sq (x : EuclideanSpace ℝ (Fin (2 * N))) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖powerFlowResidual G B sR sI z‖ ^ 2)
      (powerFlowHalfSqSumGrad G B sR sI x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_powerFlowResidual G B sR sI x).norm_sq).const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_; ext h
  rw [InnerProductSpace.toDual_apply_apply, ← adjoint_fderiv_powerFlowResidual_apply,
    ContinuousLinearMap.adjoint_inner_left, fderiv_powerFlowResidual]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; ring
/-- Exact Euclidean gradient of $z \mapsto \|F_{\mathrm{PF}}(z)\|$ when $F(x) \neq 0$. -/
theorem hasGradientAt_norm_powerFlowResidual {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : powerFlowResidual G B sR sI x ≠ 0) :
    HasGradientAt (fun z ↦ ‖powerFlowResidual G B sR sI z‖)
      (‖powerFlowResidual G B sR sI x‖⁻¹ • powerFlowHalfSqSumGrad G B sR sI x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm_ne : ‖powerFlowResidual G B sR sI x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_ne)).comp_hasFDerivAt x
    (hasFDerivAt_powerFlowResidual G B sR sI x).norm_sq
  have hfun : (Real.sqrt ∘ fun z ↦ ‖powerFlowResidual G B sR sI z‖ ^ 2) =
      fun z ↦ ‖powerFlowResidual G B sR sI z‖ := funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _)] at hcomp
  refine hcomp.congr_fderiv ?_; ext h
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    ← adjoint_fderiv_powerFlowResidual_apply, ContinuousLinearMap.adjoint_inner_left,
    fderiv_powerFlowResidual]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hnorm_ne]
lemma gradient_norm_powerFlowResidual {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : powerFlowResidual G B sR sI x ≠ 0) :
    gradient (fun z ↦ ‖powerFlowResidual G B sR sI z‖) x =
      ‖powerFlowResidual G B sR sI x‖⁻¹ • powerFlowHalfSqSumGrad G B sR sI x :=
  (hasGradientAt_norm_powerFlowResidual G B sR sI hx).gradient
end JacobianAndMerit
end DerivativesAndJacobian

/-! ### 4. Universal Angle-Shift Jacobian Nullspace, 2-Bus Witness, and Errata Counterexamples -/

section AngleShiftNullspace
variable {N : ℕ}

/-- Uniform shift of all bus voltage phase angles leaves active power injections invariant. -/
@[simp] theorem activePower_angle_shift (G B : Matrix (Fin N) (Fin N) ℝ) (u θ : Fin N → ℝ)
    (c : ℝ) (i : Fin N) : activePower G B u (fun k ↦ θ k + c) i = activePower G B u θ i := by
  simp only [activePower_def, add_sub_add_right_eq_sub]
/-- Uniform shift of all bus voltage phase angles leaves reactive power injections invariant. -/
@[simp] theorem reactivePower_angle_shift (G B : Matrix (Fin N) (Fin N) ℝ) (u θ : Fin N → ℝ)
    (c : ℝ) (i : Fin N) : reactivePower G B u (fun k ↦ θ k + c) i = reactivePower G B u θ i := by
  simp only [reactivePower_def, add_sub_add_right_eq_sub]
/-- Translating `x` along `packPowerFlowState 0 (fun _ ↦ 1)` leaves `powerFlowResidual` constant. -/
@[simp] theorem powerFlowResidual_add_smul_angle_shift (G B : Matrix (Fin N) (Fin N) ℝ)
    (sR sI : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) (t : ℝ) :
    powerFlowResidual G B sR sI (x + t • packPowerFlowState 0 (fun _ ↦ 1)) =
      powerFlowResidual G B sR sI x := by
  have hv : voltageCoord (x + t • packPowerFlowState 0 (fun _ : Fin N ↦ (1 : ℝ))) =
      voltageCoord x := by ext k; simp
  have hθ : angleCoord (x + t • packPowerFlowState 0 (fun _ : Fin N ↦ (1 : ℝ))) =
      fun k ↦ angleCoord x k + t := by ext k; simp
  simp only [powerFlowResidual_def, hv, hθ, activePower_angle_shift, reactivePower_angle_shift]
/-- At every `x`, `packPowerFlowState 0 (fun _ ↦ 1)` lies in the kernel of `fderiv`. -/
theorem fderiv_powerFlowResidual_angle_shift_eq_zero (G B : Matrix (Fin N) (Fin N) ℝ)
    (sR sI : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    fderiv ℝ (powerFlowResidual G B sR sI) x (packPowerFlowState 0 (fun _ ↦ 1)) = 0 := by
  let dir : EuclideanSpace ℝ (Fin (2 * N)) := packPowerFlowState 0 (fun _ ↦ 1)
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • dir) dir 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ powerFlowResidual G B sR sI (x + t • dir))
      (fderiv ℝ (powerFlowResidual G B sR sI) x dir) 0 := by
    have hf := (hasFDerivAt_powerFlowResidual G B sR sI (x + (0 : ℝ) • dir)).comp_hasDerivAt
      (0 : ℝ) hcurve
    rw [zero_smul, add_zero, ← fderiv_powerFlowResidual G B sR sI x] at hf
    simpa [Function.comp_def] using hf
  refine hcomp.unique ?_
  simp_rw [dir, powerFlowResidual_add_smul_angle_shift]
  exact hasDerivAt_const 0 (powerFlowResidual G B sR sI x)
/-- For every `1 ≤ N` and every `x`, `fderiv ℝ (powerFlowResidual G B sR sI) x` is not injective. -/
theorem not_injective_fderiv_powerFlowResidual (hN : 1 ≤ N) (G B : Matrix (Fin N) (Fin N) ℝ)
    (sR sI : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    ¬ Function.Injective (fderiv ℝ (powerFlowResidual G B sR sI) x) := by
  intro hinj
  have hzero : fderiv ℝ (powerFlowResidual G B sR sI) x (packPowerFlowState 0 (fun _ ↦ 1)) =
      fderiv ℝ (powerFlowResidual G B sR sI) x 0 := by
    rw [map_zero]; exact fderiv_powerFlowResidual_angle_shift_eq_zero G B sR sI x
  have hcoord := congr_fun (congr_arg angleCoord (hinj hzero)) ⟨0, by omega⟩; simp at hcoord
end AngleShiftNullspace

section TwoBusWitnesses
/-- Concrete non-degenerate $2$-bus AC network (`G 0 1 ≠ 0`, `B 0 1 ≠ 0`), planted feasible
operating point `xStar ∈ powerFlowBox 2 (9 / 10) (11 / 10)`, and feasible singular-Jacobian state.
-/
theorem exists_two_bus_singular_jacobian_in_box :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (xStar xSing : EuclideanSpace ℝ (Fin (2 * 2))),
      G 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧
      xStar ∈ powerFlowBox 2 (9 / 10) (11 / 10) ∧ xSing ∈ powerFlowBox 2 (9 / 10) (11 / 10) ∧
      powerFlowResidual G B (activePower G B (voltageCoord xStar) (angleCoord xStar))
        (reactivePower G B (voltageCoord xStar) (angleCoord xStar)) xStar = 0 ∧
      ¬ Function.Injective (fderiv ℝ (powerFlowResidual G B
          (activePower G B (voltageCoord xStar) (angleCoord xStar))
          (reactivePower G B (voltageCoord xStar) (angleCoord xStar))) xSing) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then 1 else -1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then -5 else 5
  let xStar : EuclideanSpace ℝ (Fin (2 * 2)) := packPowerFlowState (fun _ ↦ 1) (fun _ ↦ 0)
  have hxStar : xStar ∈ powerFlowBox 2 (9 / 10) (11 / 10) :=
    packPowerFlowState_mem_powerFlowBox_iff.mpr
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  exact ⟨G, B, xStar, xStar, by norm_num [G], by norm_num [B], hxStar, hxStar,
    PiLp.ext fun _ ↦ by simp [powerFlowResidual_def, packPowerFlowState_apply],
    not_injective_fderiv_powerFlowResidual (by decide) G B _ _ xStar⟩

private def twoBusLineG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then 1 else -1
private def twoBusLineB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then -2 else 2
private noncomputable def twoBusSampleU : Fin 2 → ℝ := fun k ↦ if k = 0 then 6 / 5 else 1
private def twoBusZeroTheta : Fin 2 → ℝ := fun _ ↦ 0
private lemma twoBusSampleU_mem_box {θ : Fin 2 → ℝ}
    (hθ : ∀ k : Fin 2, -Real.pi ≤ θ k ∧ θ k ≤ Real.pi) :
    packPowerFlowState twoBusSampleU θ ∈ powerFlowBox 2 (1 / 2) (3 / 2) :=
  packPowerFlowState_mem_powerFlowBox_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> simp [twoBusSampleU] <;> norm_num, hθ⟩
private lemma twoBusSampleZero_mem :
    packPowerFlowState twoBusSampleU twoBusZeroTheta ∈ powerFlowBox 2 (1 / 2) (3 / 2) :=
  twoBusSampleU_mem_box fun _ ↦ by
    dsimp only [twoBusZeroTheta]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

/-- Concrete $2$-bus feasible witness showing `-∑ k, u i * u k * (B i k * cos(...) + G i k *
sin(...))` differs from `(complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) i).im`. -/
theorem erratum_reactivePower_sign_counterexample :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (u θ : Fin 2 → ℝ) (i : Fin 2),
      packPowerFlowState u θ ∈ powerFlowBox 2 (1 / 2) (3 / 2) ∧
      -∑ k : Fin 2, u i * u k * (B i k * Real.cos (θ i - θ k) + G i k * Real.sin (θ i - θ k)) ≠
        (complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) i).im := by
  let θ : Fin 2 → ℝ := fun k ↦ if k = 0 then Real.pi / 2 else 0
  refine ⟨twoBusLineG, twoBusLineB, twoBusSampleU, θ, 0, twoBusSampleU_mem_box fun _ ↦ ?_, ?_⟩
  · dsimp only [θ]; split_ifs <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [complexPowerInjection_polar_im, reactivePower_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [twoBusSampleU, θ, twoBusLineG, twoBusLineB, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, sub_self, sub_zero, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
/-- Concrete $2$-bus feasible witness (`u i = 6 / 5`) showing omitting `* u i` on `2 * G i i` in
$\partial p_i / \partial u_i$ differs from the true scalar partial derivative. -/
theorem erratum_dp_du_diag_counterexample :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (u θ : Fin 2 → ℝ) (i : Fin 2),
      packPowerFlowState u θ ∈ powerFlowBox 2 (1 / 2) (3 / 2) ∧
      2 * G i i + (∑ k ∈ Finset.univ.erase i,
          u k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k))) ≠
        deriv (fun t ↦ activePower G B (Function.update u i t) θ i) (u i) := by
  refine ⟨twoBusLineG, twoBusLineB, twoBusSampleU, twoBusZeroTheta, 0, twoBusSampleZero_mem, ?_⟩
  rw [(hasDerivAt_activePower_voltage twoBusLineG twoBusLineB twoBusSampleU
    twoBusZeroTheta 0 0).deriv]; simp only [↓reduceIte, dpDuDiag_def]; intro h
  have hlin : 2 * twoBusLineG 0 0 = 2 * twoBusLineG 0 0 * twoBusSampleU 0 := by linarith
  simp only [twoBusLineG, Matrix.of_apply, ↓reduceIte, twoBusSampleU] at hlin; norm_num at hlin
/-- Concrete $2$-bus feasible witness (`k ≠ i`) showing `-u i * u k * (-B i k * cos(...) -
G i k * sin(...))` differs from the true partial derivative $\partial p_i / \partial \theta_k$. -/
theorem erratum_dp_dtheta_offdiag_counterexample :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (u θ : Fin 2 → ℝ) (i k : Fin 2),
      k ≠ i ∧ packPowerFlowState u θ ∈ powerFlowBox 2 (1 / 2) (3 / 2) ∧
      -u i * u k * (-B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k)) ≠
        deriv (fun t ↦ activePower G B u (Function.update θ k t) i) (θ k) := by
  refine ⟨twoBusLineG, twoBusLineB, twoBusSampleU, twoBusZeroTheta, 0, 1, by decide,
    twoBusSampleZero_mem, ?_⟩
  rw [(hasDerivAt_activePower_angle twoBusLineG twoBusLineB twoBusSampleU
    twoBusZeroTheta 0 1).deriv]
  simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, dpDthetaOffDiag_def, twoBusSampleU,
    twoBusZeroTheta, twoBusLineG, twoBusLineB, Matrix.of_apply, sub_self, Real.cos_zero,
    Real.sin_zero]; norm_num
/-- Concrete $2$-bus feasible witness (`u i = 6 / 5`) showing omitting `* u i` on `-2 * B i i` in
$\partial q_i / \partial u_i$ differs from the true scalar partial derivative. -/
theorem erratum_dq_du_diag_counterexample :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (u θ : Fin 2 → ℝ) (i : Fin 2),
      packPowerFlowState u θ ∈ powerFlowBox 2 (1 / 2) (3 / 2) ∧
      -2 * B i i - (∑ k ∈ Finset.univ.erase i,
          u k * (B i k * Real.cos (θ i - θ k) - G i k * Real.sin (θ i - θ k))) ≠
        deriv (fun t ↦ reactivePower G B (Function.update u i t) θ i) (u i) := by
  refine ⟨twoBusLineG, twoBusLineB, twoBusSampleU, twoBusZeroTheta, 0, twoBusSampleZero_mem, ?_⟩
  rw [(hasDerivAt_reactivePower_voltage twoBusLineG twoBusLineB twoBusSampleU
    twoBusZeroTheta 0 0).deriv]; simp only [↓reduceIte, dqDuDiag_def]; intro h
  have hlin : -2 * twoBusLineB 0 0 = -2 * twoBusLineB 0 0 * twoBusSampleU 0 := by linarith
  simp only [twoBusLineB, Matrix.of_apply, ↓reduceIte, twoBusSampleU] at hlin; norm_num at hlin
/-- Concrete $2$-bus feasible witness (`x ∈ powerFlowBox 2 (1 / 2) (3 / 2)`) with
`‖powerFlowResidual G B sR sI x‖ ∉ {0, 1}` and `powerFlowHalfSqSumGrad G B sR sI x ≠ 0`, showing
`gradient (fun z ↦ ‖powerFlowResidual G B sR sI z‖) x ≠ powerFlowHalfSqSumGrad G B sR sI x`. -/
theorem erratum_powerFlow_grad_norm_counterexample :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (sR sI : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin (2 * 2))),
      x ∈ powerFlowBox 2 (1 / 2) (3 / 2) ∧
      ‖powerFlowResidual G B sR sI x‖ ≠ 0 ∧ ‖powerFlowResidual G B sR sI x‖ ≠ 1 ∧
      powerFlowHalfSqSumGrad G B sR sI x ≠ 0 ∧
      gradient (fun z ↦ ‖powerFlowResidual G B sR sI z‖) x ≠
        powerFlowHalfSqSumGrad G B sR sI x := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then 2 else -1
  let sR : Fin 2 → ℝ := fun _ ↦ 9 / 4
  let sI : Fin 2 → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin (2 * 2)) := packPowerFlowState (fun _ ↦ 1) (fun _ ↦ 0)
  have hx : x ∈ powerFlowBox 2 (1 / 2) (3 / 2) := packPowerFlowState_mem_powerFlowBox_iff.mpr
    ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hp_val (i : Fin 2) : activePower G twoBusLineB (voltageCoord x) (angleCoord x) i = 1 := by
    rw [activePower_def, Fin.sum_univ_two]
    fin_cases i <;> simp [x, G, twoBusLineB, sub_self, Real.cos_zero, Real.sin_zero] <;> norm_num
  have hq_val (i : Fin 2) : reactivePower G twoBusLineB (voltageCoord x) (angleCoord x) i = 0 := by
    rw [reactivePower_def, Fin.sum_univ_two]
    fin_cases i <;> simp [x, G, twoBusLineB, sub_self, Real.cos_zero, Real.sin_zero]
  have hnorm_sq : ‖powerFlowResidual G twoBusLineB sR sI x‖ ^ 2 = 25 / 8 := by
    rw [powerFlowResidual_def, norm_packPowerFlowState_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      hp_val 0, hp_val 1, hq_val 0, hq_val 1]; simp only [sR, sI]; norm_num
  have hres_ne : powerFlowResidual G twoBusLineB sR sI x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm_sq; norm_num at hnorm_sq
  have hnorm_ne_one : ‖powerFlowResidual G twoBusLineB sR sI x‖ ≠ 1 := fun h1 ↦ by
    rw [h1] at hnorm_sq; norm_num at hnorm_sq
  have hgrad_coord : voltageCoord (powerFlowHalfSqSumGrad G twoBusLineB sR sI x) 0 = -5 / 2 := by
    rw [powerFlowHalfSqSumGrad_def, Fin.sum_univ_two]
    simp only [voltageCoord_add, voltageCoord_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hp_val 0, hp_val 1, hq_val 0, hq_val 1, sR, sI, sub_zero, zero_mul, add_zero,
      voltageCoord_activePowerGrad, Fin.isValue, ↓reduceIte, zero_ne_one]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [dpDuDiag_def, herase, Finset.sum_singleton, dpDuOffDiag_def]
    simp [x, G, twoBusLineB, sub_self, Real.cos_zero, Real.sin_zero]; norm_num
  have hgrad_ne : powerFlowHalfSqSumGrad G twoBusLineB sR sI x ≠ 0 := fun hg0 ↦ by
    rw [hg0, voltageCoord_zero, Pi.zero_apply] at hgrad_coord; norm_num at hgrad_coord
  refine ⟨G, twoBusLineB, sR, sI, x, hx, norm_ne_zero_iff.mpr hres_ne, hnorm_ne_one, hgrad_ne, ?_⟩
  rw [gradient_norm_powerFlowResidual G twoBusLineB sR sI hres_ne]; intro heq
  have hcoord_eq := congr_fun (congr_arg voltageCoord heq) 0
  simp only [voltageCoord_smul, Pi.smul_apply, smul_eq_mul, hgrad_coord] at hcoord_eq
  exact hnorm_ne_one (inv_eq_one.mp (by linarith))
end TwoBusWitnesses
end Papers.arxiv_2504_00783
end
