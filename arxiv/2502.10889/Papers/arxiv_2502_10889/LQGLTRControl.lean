module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferFunction
public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferRecovery
public import Papers.arxiv_2502_10889.LQGLTRFilterAsymptotics
public import Papers.arxiv_2502_10889.SMIBLinearization

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# LQG/LTR Control, Loop Shaping, and Benchmark Analysis of the SMIB CDM

Formalization of the LQG/LTR controller design, LQR CARE, closed-loop separation, frequency-domain
loop shaping and asymptotic recovery, and Section VI benchmark setup for the fifth-order SMIB
control-design model in Lean with standard Lean axioms. The Kalman filter CARE uniqueness, dual
variational derivation of $q^{-2} \Psi(q) \to 0$, high-gain covariance limit, and ideal filter
gain live in `Papers.arxiv_2502_10889.LQGLTRFilterAsymptotics`, while exact benchmark Hurwitz
Lyapunov certificates and closed-loop LQG/LTR instantiations live in
`Papers.arxiv_2502_10889.LQGLTRBenchmark`.

## Main declarations

- **LQR CARE & LQG separation**: `smib_existsUnique_lqrCARE`, `smib_existsUnique_lqrCARE_of_posDef`,
  `smib_lqr_integral_stageCost_eq`, `smibLQGClosedLoopMatrix`, `smibLQGClosedLoopMatrix_charpoly`,
  `isHurwitzStable_smibLQGClosedLoopMatrix_iff`, `exists_exp_decay_smibLQGClosedLoop`,
  `tendsto_zero_smibLQGClosedLoop`.
- **Loop shaping & LTR**: `smibPlantTF`, `smibCompensatorTF`, `smibLoopTF`, entrywise `H_ij`,
  `smib_observerCompensatorTF_eq_doyleStein`, `smib_doyleSteinFilterGain_ne_mul_plantTF_inv`,
  `smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv`, `smib_tendsto_loopTF_atTop`,
  OP I/II bounds.
- **Section VI benchmark**: `benchmarkLQG_{V10,V,V2_cdm,V2_hf,K}`, OP I/II CARE checks,
  `smib_benchmark_closedLoop_trace`, actuator bounds, and `case3MechanicalPower`.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`: Section V, Steps 2–4
  (`\eqref{LTR1}`–`\eqref{LTR7}`, Table 1) and Section VI (`\eqref{Pm_var}`, Table 2, Cases 1–5).

## Formalization Notes

- Section V, Step 2 claims exact loop transfer equality if a finite filter gain satisfies
  $H(q)(I + C(sI - A)^{-1} H(q))^{-1} = B(C(sI - A)^{-1} B)^{-1}$ for all $s$. By
  `smib_doyleSteinFilterGain_ne_mul_plantTF_inv` (and the concrete Operating Point I witness
  `smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv`), no finite matrix $H$ satisfies this
  identity where the plant transfer matrix is invertible ($X(I + X)^{-1} = I$ forces $0 = I$).
  Recovery holds instead in the high-gain limit $q \to \infty$ (`smib_tendsto_loopTF_atTop`).

## Frequency-domain vs. coupled MIMO stability note

- At Operating Point I with $q = 100$, Section V, Step 4 (`fig4`) infers closed-loop instability
  from the single-input single-output (SISO) Nyquist encirclements of the diagonal loop-transfer
  entries $H_{11}(s)$ and $H_{22}(s)$. For the coupled $2 \times 2$ MIMO LQG/LTR closed-loop CDM
  `\eqref{LTR7}`, separation (`isHurwitzStable_smibLQGClosedLoopMatrix_iff`),
  `smib_opPoint1_benchmark_filterCARE`, and `LQGLTRBenchmark` together show that both $A - B K$ and
  $A - H(100) C$—hence the full $10 \times 10$ coupled closed-loop matrix—remain Hurwitz stable
  because diagonal SISO Nyquist criteria ignore the off-diagonal cross-coupling terms $H_{12}(s)$
  and $H_{21}(s)$.
-/

public section

namespace Papers.arxiv_2502_10889

open Filter Matrix Topology

/-! ### 1. LQR CARE, Integral Optimality, and LQG Closed-Loop Separation -/

private lemma isObservable_transpose_sqrt_of_posSemidef_isObservable
    {A Q : Matrix (Fin 5) (Fin 5) ℝ} (hQ : Q.PosSemidef) (hobs : Matrix.IsObservable A Q) :
    ∃ CQ : Matrix (Fin 5) (Fin 5) ℝ, CQᵀ * CQ = Q ∧ Matrix.IsObservable A CQ := by
  open scoped MatrixOrder in
  let S : Matrix (Fin 5) (Fin 5) ℝ := CFC.sqrt Q
  have hSS : S * Sᵀ = Q := hQ.sqrt_mul_transpose_sqrt
  refine ⟨Sᵀ, by simpa only [Matrix.transpose_transpose] using hSS, ?_⟩
  rw [Matrix.isObservable_iff_forall_eq_zero]
  refine fun v hv ↦ (Matrix.isObservable_iff_forall_eq_zero.mp hobs) v fun k ↦ ?_
  calc (Q * A ^ k) *ᵥ v = ((S * Sᵀ) * A ^ k) *ᵥ v := by rw [hSS]
    _ = S *ᵥ ((Sᵀ * A ^ k) *ᵥ v) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hv k, Matrix.mulVec_zero]

/-- Existence, uniqueness, strict positive definiteness, and closed-loop Hurwitz stabilization
for the SMIB LQR CARE with `Q.PosSemidef`, `IsObservable (smibLinearA c x0) Q`, and `R.PosDef`. -/
theorem smib_existsUnique_lqrCARE (c : CDMParams) (x0 : Fin 5 → ℝ)
    {Q : Matrix (Fin 5) (Fin 5) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hQ : Q.PosSemidef) (hobsQ : Matrix.IsObservable (smibLinearA c x0) Q) (hR : R.PosDef) :
    (∃! P : Matrix (Fin 5) (Fin 5) ℝ, P.PosSemidef ∧
      Matrix.IsContinuousARE (smibLinearA c x0) (smibLinearB c) R Q P) ∧
    ∀ P : Matrix (Fin 5) (Fin 5) ℝ, P.PosSemidef →
      Matrix.IsContinuousARE (smibLinearA c x0) (smibLinearB c) R Q P →
      P.PosDef ∧ Matrix.IsStabilizingCARE (smibLinearA c x0) (smibLinearB c) R Q P := by
  obtain ⟨CQ, hCQ_mul, hCQ_obs⟩ := isObservable_transpose_sqrt_of_posSemidef_isObservable hQ hobsQ
  have hstab := (smibLinear_isControllable c x0 hg11 hg55 hf42 hf28).isContinuousStabilizable
  obtain ⟨⟨Pstar, ⟨hPstar_pos, hPstar_care⟩, huniq⟩, hall_stab⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hCQ_obs
  rw [hCQ_mul] at hPstar_care
  have hall : ∀ P : Matrix (Fin 5) (Fin 5) ℝ, P.PosSemidef →
      Matrix.IsContinuousARE (smibLinearA c x0) (smibLinearB c) R Q P →
      P.PosDef ∧ Matrix.IsStabilizingCARE (smibLinearA c x0) (smibLinearB c) R Q P := by
    intro P hP_psd hP_care
    have hP_res : (-(Matrix.careResidual (smibLinearA c x0) (smibLinearB c) R⁻¹
        (CQᵀ * CQ) P)).PosSemidef := by
      rw [hCQ_mul, hP_care.2, neg_zero]; exact Matrix.PosSemidef.zero
    have hP_cl := Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos
      hR hP_psd hP_res hCQ_obs.isContinuousDetectable
    have hP_stab : Matrix.IsStabilizingCARE (smibLinearA c x0) (smibLinearB c) R Q P :=
      ⟨hP_care, hP_cl⟩
    have hPstar_stab : Matrix.IsStabilizingCARE (smibLinearA c x0) (smibLinearB c) R Q Pstar := by
      simpa only [hCQ_mul] using hall_stab Pstar hPstar_pos (by rwa [hCQ_mul])
    exact ⟨(Matrix.eq_of_isStabilizingCARE hR.isHermitian.isSymm hP_stab hPstar_stab) ▸ hPstar_pos,
      hP_stab⟩
  exact ⟨⟨Pstar, ⟨hPstar_pos.posSemidef, hPstar_care⟩, fun P ⟨h1, h2⟩ ↦
    huniq P ⟨(hall P h1 h2).1, by rwa [hCQ_mul]⟩⟩, hall⟩

/-- Specialization of `smib_existsUnique_lqrCARE` for strictly positive definite `Q.PosDef`. -/
theorem smib_existsUnique_lqrCARE_of_posDef (c : CDMParams) (x0 : Fin 5 → ℝ)
    {Q : Matrix (Fin 5) (Fin 5) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! P : Matrix (Fin 5) (Fin 5) ℝ, P.PosSemidef ∧
      Matrix.IsContinuousARE (smibLinearA c x0) (smibLinearB c) R Q P) ∧
    ∀ P : Matrix (Fin 5) (Fin 5) ℝ, P.PosSemidef →
      Matrix.IsContinuousARE (smibLinearA c x0) (smibLinearB c) R Q P →
      P.PosDef ∧ Matrix.IsStabilizingCARE (smibLinearA c x0) (smibLinearB c) R Q P := by
  have hobsQ : Matrix.IsObservable (smibLinearA c x0) Q := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    exact fun v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
      ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit).ne_zero (by simpa using hv 0)
  exact smib_existsUnique_lqrCARE c x0 hg11 hg55 hf42 hf28 hQ.posSemidef hobsQ hR

/-- Finite-horizon `[0, T]` integral completion-of-squares identity along SMIB trajectories. -/
theorem smib_lqr_integral_stageCost_eq (c : CDMParams) (x0 : Fin 5 → ℝ)
    {R : Matrix (Fin 2) (Fin 2) ℝ} {Q P : Matrix (Fin 5) (Fin 5) ℝ}
    (hcare : Matrix.IsContinuousARE (smibLinearA c x0) (smibLinearB c) R Q P) (hR : R.PosDef)
    {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt x (smibLinearA c x0 *ᵥ x t + smibLinearB c *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) MeasureTheory.volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + Matrix.careGain (smibLinearB c) R P *ᵥ x t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain (smibLinearB c) R P *ᵥ x t))) MeasureTheory.volume 0 T) :
    (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) +
        ∫ t in (0 : ℝ)..T, (u t + Matrix.careGain (smibLinearB c) R P *ᵥ x t) ⬝ᵥ
          (R *ᵥ (u t + Matrix.careGain (smibLinearB c) R P *ᵥ x t)) :=
  Matrix.integral_stageCost_eq_of_isContinuousARE hcare hR hx hint_stage hint_res

/-- Coupled `10 × 10` closed-loop LQG state-and-observer matrix in `(x, x̂)` coordinates. -/
noncomputable def smibLQGClosedLoopMatrix (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) :
    Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.lqgClosedLoopMatrix (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) K_fb H

/-- Definitional equation for `smibLQGClosedLoopMatrix`. -/
theorem smibLQGClosedLoopMatrix_def (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) :
    smibLQGClosedLoopMatrix c x0 K_fb H = Matrix.lqgClosedLoopMatrix
      (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) K_fb H := by rfl

@[simp, grind =]
theorem smibLQGClosedLoopMatrix_apply (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (i j : Fin 5 ⊕ Fin 5) :
    smibLQGClosedLoopMatrix c x0 K_fb H i j = Matrix.lqgClosedLoopMatrix
      (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) K_fb H i j := by rfl

/-- Separation of the characteristic polynomial of `smibLQGClosedLoopMatrix`. -/
theorem smibLQGClosedLoopMatrix_charpoly (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) :
    (smibLQGClosedLoopMatrix c x0 K_fb H).charpoly =
      (smibLinearA c x0 - smibLinearB c * K_fb).charpoly *
        (smibLinearA c x0 - H * smibLinearC c x0).charpoly :=
  Matrix.charpoly_lqgClosedLoopMatrix (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) K_fb H

/-- Separation principle for Hurwitz stability of `smibLQGClosedLoopMatrix`. -/
theorem isHurwitzStable_smibLQGClosedLoopMatrix_iff (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) :
    (smibLQGClosedLoopMatrix c x0 K_fb H).IsHurwitzStable ↔
      (smibLinearA c x0 - smibLinearB c * K_fb).IsHurwitzStable ∧
        (smibLinearA c x0 - H * smibLinearC c x0).IsHurwitzStable :=
  Matrix.isHurwitzStable_lqgClosedLoopMatrix_iff
    (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) K_fb H

/-- Uniform exponential decay for coupled LQG state-and-observer trajectories. -/
theorem exists_exp_decay_smibLQGClosedLoop (c : CDMParams) (x0 : Fin 5 → ℝ)
    {K_fb : Matrix (Fin 2) (Fin 5) ℝ} {H : Matrix (Fin 5) (Fin 2) ℝ}
    (hK : (smibLinearA c x0 - smibLinearB c * K_fb).IsHurwitzStable)
    (hH : (smibLinearA c x0 - H * smibLinearC c x0).IsHurwitzStable) :
    ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ (x xHat : ℝ → Fin 5 → ℝ),
      (∀ s, HasDerivAt x (smibLinearA c x0 *ᵥ x s - (smibLinearB c * K_fb) *ᵥ xHat s) s) →
      (∀ s, HasDerivAt xHat ((smibLinearA c x0 - smibLinearB c * K_fb) *ᵥ xHat s +
        (H * smibLinearC c x0) *ᵥ (x s - xHat s)) s) →
      ‖Sum.elim (x t) (xHat t)‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖ :=
  Matrix.exists_exp_decay_lqgClosedLoop hK hH

/-- Asymptotic convergence to equilibrium for coupled LQG state-and-observer trajectories. -/
theorem tendsto_zero_smibLQGClosedLoop (c : CDMParams) (x0 : Fin 5 → ℝ)
    {K_fb : Matrix (Fin 2) (Fin 5) ℝ} {H : Matrix (Fin 5) (Fin 2) ℝ}
    (hK : (smibLinearA c x0 - smibLinearB c * K_fb).IsHurwitzStable)
    (hH : (smibLinearA c x0 - H * smibLinearC c x0).IsHurwitzStable)
    {x xHat : ℝ → Fin 5 → ℝ}
    (hx : ∀ s, HasDerivAt x (smibLinearA c x0 *ᵥ x s - (smibLinearB c * K_fb) *ᵥ xHat s) s)
    (hxHat : ∀ s, HasDerivAt xHat ((smibLinearA c x0 - smibLinearB c * K_fb) *ᵥ xHat s +
      (H * smibLinearC c x0) *ᵥ (x s - xHat s)) s) :
    Tendsto (fun t ↦ Sum.elim (x t) (xHat t)) atTop (𝓝 0) := by
  obtain ⟨M, α, _, hα, hdecay⟩ := exists_exp_decay_smibLQGClosedLoop c x0 hK hH
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdecay t ht x xHat hx hxHat) ?_
  have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
  simpa [mul_zero, zero_mul] using
    ((Real.tendsto_exp_atBot.comp harg).const_mul M).mul_const ‖Sum.elim (x 0) (xHat 0)‖

/-! ### 3. Frequency-Domain Loop Shaping, Doyle–Stein Factorization, and Asymptotic Recovery -/

/-- Complex `2 × 2` MIMO plant transfer function $N_R(s) = C (sI - A)^{-1} B$. -/
noncomputable def smibPlantTF (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.mimoTransferFun ((smibLinearA c x0).map (algebraMap ℝ ℂ))
    ((smibLinearB c).map (algebraMap ℝ ℂ)) ((smibLinearC c x0).map (algebraMap ℝ ℂ)) s

/-- Definitional equation for `smibPlantTF`. -/
theorem smibPlantTF_def (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ) :
    smibPlantTF c x0 s = Matrix.mimoTransferFun ((smibLinearA c x0).map (algebraMap ℝ ℂ))
      ((smibLinearB c).map (algebraMap ℝ ℂ)) ((smibLinearC c x0).map (algebraMap ℝ ℂ)) s := by rfl

@[simp, grind =]
theorem smibPlantTF_apply (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ) (i j : Fin 2) :
    smibPlantTF c x0 s i j = Matrix.mimoTransferFun ((smibLinearA c x0).map (algebraMap ℝ ℂ))
      ((smibLinearB c).map (algebraMap ℝ ℂ))
      ((smibLinearC c x0).map (algebraMap ℝ ℂ)) s i j := by rfl

/-- Complex `2 × 2` dynamic observer compensator transfer function $K_C(s)$. -/
noncomputable def smibCompensatorTF (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.observerCompensatorTF ((smibLinearA c x0).map (algebraMap ℝ ℂ))
    ((smibLinearB c).map (algebraMap ℝ ℂ)) ((smibLinearC c x0).map (algebraMap ℝ ℂ))
    (K_fb.map (algebraMap ℝ ℂ)) (H.map (algebraMap ℝ ℂ)) s

/-- Definitional equation for `smibCompensatorTF`. -/
theorem smibCompensatorTF_def (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    smibCompensatorTF c x0 K_fb H s = Matrix.observerCompensatorTF
      ((smibLinearA c x0).map (algebraMap ℝ ℂ)) ((smibLinearB c).map (algebraMap ℝ ℂ))
      ((smibLinearC c x0).map (algebraMap ℝ ℂ)) (K_fb.map (algebraMap ℝ ℂ))
      (H.map (algebraMap ℝ ℂ)) s := by rfl

@[simp, grind =]
theorem smibCompensatorTF_apply (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) (i j : Fin 2) :
    smibCompensatorTF c x0 K_fb H s i j = Matrix.observerCompensatorTF
      ((smibLinearA c x0).map (algebraMap ℝ ℂ)) ((smibLinearB c).map (algebraMap ℝ ℂ))
      ((smibLinearC c x0).map (algebraMap ℝ ℂ)) (K_fb.map (algebraMap ℝ ℂ))
      (H.map (algebraMap ℝ ℂ)) s i j := by rfl

/-- Complex `2 × 2` MIMO loop transfer matrix $H_{\mathrm{LTF}}(s) = K_C(s) N_R(s)$. -/
noncomputable def smibLoopTF (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  smibCompensatorTF c x0 K_fb H s * smibPlantTF c x0 s

/-- Definitional equation for `smibLoopTF`. -/
theorem smibLoopTF_def (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    smibLoopTF c x0 K_fb H s = smibCompensatorTF c x0 K_fb H s * smibPlantTF c x0 s := by rfl

@[simp, grind =]
theorem smibLoopTF_apply (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) (i j : Fin 2) :
    smibLoopTF c x0 K_fb H s i j =
      (smibCompensatorTF c x0 K_fb H s * smibPlantTF c x0 s) i j := by rfl

/-- Entrywise expansion $H_{11}(s) = K_{11}(s) N_{11}(s) + K_{12}(s) N_{21}(s)$. -/
theorem smibLoopTF_apply_zero_zero (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    smibLoopTF c x0 K_fb H s 0 0 = smibCompensatorTF c x0 K_fb H s 0 0 * smibPlantTF c x0 s 0 0 +
      smibCompensatorTF c x0 K_fb H s 0 1 * smibPlantTF c x0 s 1 0 := by
  rw [smibLoopTF_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise expansion $H_{12}(s) = K_{11}(s) N_{12}(s) + K_{12}(s) N_{22}(s)$. -/
theorem smibLoopTF_apply_zero_one (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    smibLoopTF c x0 K_fb H s 0 1 = smibCompensatorTF c x0 K_fb H s 0 0 * smibPlantTF c x0 s 0 1 +
      smibCompensatorTF c x0 K_fb H s 0 1 * smibPlantTF c x0 s 1 1 := by
  rw [smibLoopTF_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise expansion $H_{21}(s) = K_{21}(s) N_{11}(s) + K_{22}(s) N_{21}(s)$. -/
theorem smibLoopTF_apply_one_zero (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    smibLoopTF c x0 K_fb H s 1 0 = smibCompensatorTF c x0 K_fb H s 1 0 * smibPlantTF c x0 s 0 0 +
      smibCompensatorTF c x0 K_fb H s 1 1 * smibPlantTF c x0 s 1 0 := by
  rw [smibLoopTF_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise expansion $H_{22}(s) = K_{21}(s) N_{12}(s) + K_{22}(s) N_{22}(s)$. -/
theorem smibLoopTF_apply_one_one (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ) :
    smibLoopTF c x0 K_fb H s 1 1 = smibCompensatorTF c x0 K_fb H s 1 0 * smibPlantTF c x0 s 0 1 +
      smibCompensatorTF c x0 K_fb H s 1 1 * smibPlantTF c x0 s 1 1 := by
  rw [smibLoopTF_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact Doyle–Stein factorization of `smibCompensatorTF`. -/
theorem smib_observerCompensatorTF_eq_doyleStein (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : Matrix (Fin 5) (Fin 2) ℝ) (s : ℂ)
    (hA : IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA c x0).map (algebraMap ℝ ℂ)).det)
    (hH : IsUnit (1 + (smibLinearC c x0).map (algebraMap ℝ ℂ) *
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ))⁻¹ *
        H.map (algebraMap ℝ ℂ)).det)
    (hΔ : IsUnit (1 + K_fb.map (algebraMap ℝ ℂ) *
        (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ))⁻¹ *
        (smibLinearB c).map (algebraMap ℝ ℂ) - K_fb.map (algebraMap ℝ ℂ) *
        (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ))⁻¹ *
        Matrix.doyleSteinFilterGain ((smibLinearA c x0).map (algebraMap ℝ ℂ))
          ((smibLinearC c x0).map (algebraMap ℝ ℂ)) (H.map (algebraMap ℝ ℂ)) s *
        (smibLinearC c x0).map (algebraMap ℝ ℂ) *
        (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ))⁻¹ *
        (smibLinearB c).map (algebraMap ℝ ℂ)).det) :
    let Aℂ := (smibLinearA c x0).map (algebraMap ℝ ℂ)
    let Bℂ := (smibLinearB c).map (algebraMap ℝ ℂ)
    let Cℂ := (smibLinearC c x0).map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    let Hℂ := H.map (algebraMap ℝ ℂ)
    let Φ := (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ)⁻¹
    let MH := Matrix.doyleSteinFilterGain Aℂ Cℂ Hℂ s
    let Δ := 1 + Kℂ * Φ * Bℂ - Kℂ * Φ * MH * Cℂ * Φ * Bℂ
    IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ + Bℂ * Kℂ + Hℂ * Cℂ).det ∧
      smibCompensatorTF c x0 K_fb H s = Δ⁻¹ * Kℂ * Φ * MH :=
  Matrix.observerCompensatorTF_eq_doyleStein ((smibLinearA c x0).map (algebraMap ℝ ℂ))
    ((smibLinearB c).map (algebraMap ℝ ℂ)) ((smibLinearC c x0).map (algebraMap ℝ ℂ))
    (K_fb.map (algebraMap ℝ ℂ)) (H.map (algebraMap ℝ ℂ)) s hA hH hΔ


/-- Impossibility of exact finite-gain Doyle–Stein matching where the plant transfer matrix is
invertible: no finite `H` satisfies `doyleSteinFilterGain Aℂ Cℂ H s = Bℂ * (smibPlantTF c x0 s)⁻¹`.
-/
theorem smib_doyleSteinFilterGain_ne_mul_plantTF_inv (c : CDMParams) (x0 : Fin 5 → ℝ)
    (H : Matrix (Fin 5) (Fin 2) ℂ) {s : ℂ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hT1 : smibLinearT1 c x0 ≠ 0) (hs : s ≠ 0)
    (hA : (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA c x0).map (algebraMap ℝ ℂ)).det ≠ 0) :
    Matrix.doyleSteinFilterGain ((smibLinearA c x0).map (algebraMap ℝ ℂ))
        ((smibLinearC c x0).map (algebraMap ℝ ℂ)) H s ≠
      (smibLinearB c).map (algebraMap ℝ ℂ) * (smibPlantTF c x0 s)⁻¹ := by
  simpa only [smibPlantTF_def] using
    Matrix.doyleSteinFilterGain_ne_mul_mimoTransferFun_inv
      ((smibLinearA c x0).map (algebraMap ℝ ℂ)) ((smibLinearB c).map (algebraMap ℝ ℂ))
      ((smibLinearC c x0).map (algebraMap ℝ ℂ)) H s
      (smibLinear_mimoTransferFun_isUnit_det c x0 hg11 hg55 hf42 hf28 hT1 hs hA)

/-- Asymptotic MIMO loop transfer recovery when $q^{-1} H(q) \to B N$ with $N$ invertible. -/
theorem smib_tendsto_loopTF_atTop (c : CDMParams) (x0 : Fin 5 → ℝ)
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : ℝ → Matrix (Fin 5) (Fin 2) ℝ)
    {N : Matrix (Fin 2) (Fin 2) ℝ} {s : ℂ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hT1 : smibLinearT1 c x0 ≠ 0) (hN : IsUnit N.det)
    (hH : Tendsto (fun q : ℝ ↦ q⁻¹ • H q) atTop (𝓝 (smibLinearB c * N))) (hs : s ≠ 0)
    (hsA : IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA c x0).map (algebraMap ℝ ℂ)).det) :
    let Aℂ := (smibLinearA c x0).map (algebraMap ℝ ℂ)
    let Bℂ := (smibLinearB c).map (algebraMap ℝ ℂ)
    let Cℂ := (smibLinearC c x0).map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    Tendsto (fun q : ℝ ↦ Matrix.doyleSteinFilterGain Aℂ Cℂ ((H q).map (algebraMap ℝ ℂ)) s)
        atTop (𝓝 (Bℂ * (smibPlantTF c x0 s)⁻¹)) ∧
      (∀ᶠ q in atTop, IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ + Bℂ * Kℂ +
        ((H q).map (algebraMap ℝ ℂ)) * Cℂ).det) ∧
      Tendsto (fun q : ℝ ↦ smibLoopTF c x0 K_fb (H q) s)
        atTop (𝓝 (Kℂ * (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ)⁻¹ * Bℂ)) := by
  have hsG := smibLinear_mimoTransferFun_isUnit_det c x0 hg11 hg55 hf42 hf28 hT1 hs hsA.ne_zero
  simpa only [smibPlantTF_def, smibLoopTF_def, smibCompensatorTF_def] using
    Matrix.tendsto_observerCompensatorTF_mul_mimoTransferFun_atTop
      (smibLinearA c x0) (smibLinearB c) (smibLinearC c x0) K_fb H hN hH hsA hsG

/-- Asymptotic loop transfer recovery specialized to benchmark Operating Point I. -/
theorem smib_opPoint1_tendsto_loopTF_atTop
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : ℝ → Matrix (Fin 5) (Fin 2) ℝ)
    {N : Matrix (Fin 2) (Fin 2) ℝ} {s : ℂ} (hN : IsUnit N.det)
    (hH : Tendsto (fun q : ℝ ↦ q⁻¹ • H q) atTop (𝓝 (smibLinearB benchmarkCDMParams * N)))
    (hs : s ≠ 0) (hsA : IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)).det) :
    let Aℂ := (smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)
    let Bℂ := (smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    Tendsto (fun q : ℝ ↦ smibLoopTF benchmarkCDMParams opPoint1State K_fb (H q) s)
      atTop (𝓝 (Kℂ * (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ)⁻¹ * Bℂ)) :=
  (smib_tendsto_loopTF_atTop benchmarkCDMParams opPoint1State K_fb H
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    smibLinearT1_opPoint1_ne_zero hN hH hs hsA).2.2

/-- Asymptotic loop transfer recovery specialized to benchmark Operating Point II. -/
theorem smib_opPoint2_tendsto_loopTF_atTop
    (K_fb : Matrix (Fin 2) (Fin 5) ℝ) (H : ℝ → Matrix (Fin 5) (Fin 2) ℝ)
    {N : Matrix (Fin 2) (Fin 2) ℝ} {s : ℂ} (hN : IsUnit N.det)
    (hH : Tendsto (fun q : ℝ ↦ q⁻¹ • H q) atTop (𝓝 (smibLinearB benchmarkCDMParams * N)))
    (hs : s ≠ 0) (hsA : IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ)).det) :
    let Aℂ := (smibLinearA benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ)
    let Bℂ := (smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    Tendsto (fun q : ℝ ↦ smibLoopTF benchmarkCDMParams opPoint2State K_fb (H q) s)
      atTop (𝓝 (Kℂ * (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ)⁻¹ * Bℂ)) :=
  (smib_tendsto_loopTF_atTop benchmarkCDMParams opPoint2State K_fb H
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    smibLinearT1_opPoint2_ne_zero hN hH hs hsA).2.2

private lemma smibLinearA_benchmark_row_bound {x0 : Fin 5 → ℝ} (hx0 : |x0 0| ≤ 2) (i : Fin 5) :
    smibLinearA benchmarkCDMParams x0 i i +
      (smibLinearA benchmarkCDMParams x0).offDiagRowSum i ≤ 10 := by
  have hx : -2 ≤ x0 0 ∧ x0 0 ≤ 2 := abs_le.mp hx0
  set θ := x0 2 - 3.5598 * Real.pi / 180
  have hcs : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsn : -1 ≤ Real.sin θ ∧ Real.sin θ ≤ 1 := ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  fin_cases i
  · have h1 : |-0.3822 * Real.sin θ + 0.0037 * Real.cos θ| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hrow0 : (-0.5517 : ℝ) + |-0.3822 * Real.sin θ + 0.0037 * Real.cos θ| ≤ 10 := by linarith
    simpa [Matrix.offDiagRowSum_def, Fin.sum_univ_five, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      smibLinearA_apply, benchmarkCDMParams_def] using hrow0
  · have h0 : |2 * (-0.0101 : ℝ) * x0 0 + 0.0171 * Real.cos θ + (-0.3269) * Real.sin θ| ≤ 0.5 := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : |-0.0171 * x0 0 * Real.sin θ + (-0.3269) * x0 0 * Real.cos θ +
        0.2235 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
        2 * (0.0022 - -0.0069) * Real.sin θ * Real.cos θ| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    have h3 : |(0.2110 : ℝ)| = 0.2110 := by norm_num
    have hrow1 : |2 * (-0.0101 : ℝ) * x0 0 + 0.0171 * Real.cos θ + (-0.3269) * Real.sin θ| +
        |-0.0171 * x0 0 * Real.sin θ + (-0.3269) * x0 0 * Real.cos θ +
          0.2235 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
          2 * (0.0022 - -0.0069) * Real.sin θ * Real.cos θ| + |(0.2110 : ℝ)| ≤ 10 := by linarith
    simpa [Matrix.offDiagRowSum_def, Fin.sum_univ_five, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      smibLinearA_apply, benchmarkCDMParams_def] using hrow1
  · simp [Matrix.offDiagRowSum_def, Fin.sum_univ_five, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      smibLinearA_apply, benchmarkCDMParams_def]
  · simp [Matrix.offDiagRowSum_def, Fin.sum_univ_five, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      smibLinearA_apply, benchmarkCDMParams_def]
  · simpa [Matrix.offDiagRowSum_def, Fin.sum_univ_five, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      smibLinearA_apply, benchmarkCDMParams_def] using (by norm_num : (-5 : ℝ) + |-0.2500| ≤ 10)

private lemma smibLinearA_benchmark_det_ne_zero_of_re_gt_ten {x0 : Fin 5 → ℝ} (hx0 : |x0 0| ≤ 2)
    {s : ℂ} (hs : 10 < s.re) :
    IsUnit (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA benchmarkCDMParams x0).map (algebraMap ℝ ℂ)).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : (smibLinearA benchmarkCDMParams x0).map (algebraMap ℝ ℂ) *ᵥ v = s • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmv
    exact hmv.symm
  have hre := Matrix.re_le_of_mulVec_eq_smul_of_add_offDiagRowSum_le hv hAv
    (smibLinearA_benchmark_row_bound hx0)
  linarith

/-- Non-pole frequency witness at Operating Point I: $s = 100$ lies off the spectrum of $A$. -/
theorem smibLinear_opPoint1_nonpole_hundred :
    IsUnit ((100 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)).det :=
  smibLinearA_benchmark_det_ne_zero_of_re_gt_ten
    (by rw [opPoint1State_apply]; norm_num) (by norm_num)

/-- Non-pole frequency witness at Operating Point II: $s = 100$ lies off the spectrum of $A$. -/
theorem smibLinear_opPoint2_nonpole_hundred :
    IsUnit ((100 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      (smibLinearA benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ)).det :=
  smibLinearA_benchmark_det_ne_zero_of_re_gt_ten
    (by rw [opPoint2State_apply]; norm_num) (by norm_num)

/-- Concrete non-vacuity specialization of `smib_doyleSteinFilterGain_ne_mul_plantTF_inv` at
Operating Point I (`s = 100`): no finite gain `H` achieves exact Doyle–Stein equality. -/
theorem smib_opPoint1_doyleSteinFilterGain_ne_mul_plantTF_inv (H : Matrix (Fin 5) (Fin 2) ℂ) :
    Matrix.doyleSteinFilterGain
        ((smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ))
        ((smibLinearC benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)) H (100 : ℂ) ≠
      (smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ) *
        (smibPlantTF benchmarkCDMParams opPoint1State (100 : ℂ))⁻¹ :=
  smib_doyleSteinFilterGain_ne_mul_plantTF_inv benchmarkCDMParams opPoint1State H
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    smibLinearT1_opPoint1_ne_zero (by norm_num) smibLinear_opPoint1_nonpole_hundred.ne_zero

/-- Concrete non-vacuity witness for asymptotic LTR convergence at OP I ($s = 100, H = q B$). -/
theorem smib_opPoint1_loopTF_hundred_witness (K_fb : Matrix (Fin 2) (Fin 5) ℝ) :
    let Aℂ := (smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)
    let Bℂ := (smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    Tendsto (fun q : ℝ ↦ smibLoopTF benchmarkCDMParams opPoint1State K_fb
        (smibIdealFilterGain (smibLinearB benchmarkCDMParams) 1 1 q) (100 : ℂ))
      atTop (𝓝 (Kℂ * ((100 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ)⁻¹ * Bℂ)) :=
  smib_opPoint1_tendsto_loopTF_atTop K_fb (smibIdealFilterGain (smibLinearB benchmarkCDMParams) 1 1)
    (by simp) (tendsto_smibIdealFilterGain_div_atTop (smibLinearB benchmarkCDMParams) 1 1)
    (by norm_num) smibLinear_opPoint1_nonpole_hundred

/-- Concrete non-vacuity witness for asymptotic LTR convergence at OP II ($s = 100, H = q B$). -/
theorem smib_opPoint2_loopTF_hundred_witness (K_fb : Matrix (Fin 2) (Fin 5) ℝ) :
    let Aℂ := (smibLinearA benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ)
    let Bℂ := (smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    Tendsto (fun q : ℝ ↦ smibLoopTF benchmarkCDMParams opPoint2State K_fb
        (smibIdealFilterGain (smibLinearB benchmarkCDMParams) 1 1 q) (100 : ℂ))
      atTop (𝓝 (Kℂ * ((100 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ)⁻¹ * Bℂ)) :=
  smib_opPoint2_tendsto_loopTF_atTop K_fb (smibIdealFilterGain (smibLinearB benchmarkCDMParams) 1 1)
    (by simp) (tendsto_smibIdealFilterGain_div_atTop (smibLinearB benchmarkCDMParams) 1 1)
    (by norm_num) smibLinear_opPoint2_nonpole_hundred

/-! ### 4. Section VI Benchmark Constants, Actuator Bounds, and Case 3 Profile -/

/-- Nominal benchmark process noise covariance $V_{10} = I_5$. -/
def benchmarkLQG_V10 : Matrix (Fin 5) (Fin 5) ℝ := 1

/-- Definitional equation for `benchmarkLQG_V10`. -/
theorem benchmarkLQG_V10_def : benchmarkLQG_V10 = 1 := by rfl

@[simp, grind =]
theorem benchmarkLQG_V10_apply (i j : Fin 5) :
    benchmarkLQG_V10 i j = (1 : Matrix (Fin 5) (Fin 5) ℝ) i j := by rfl

/-- Benchmark LTR input-channel process noise covariance $V = I_2$. -/
def benchmarkLQG_V : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional equation for `benchmarkLQG_V`. -/
theorem benchmarkLQG_V_def : benchmarkLQG_V = 1 := by rfl

@[simp, grind =]
theorem benchmarkLQG_V_apply (i j : Fin 2) :
    benchmarkLQG_V i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Benchmark measurement noise covariance $V_2 = I_2$ for the reduced-order CDM analysis. -/
def benchmarkLQG_V2_cdm : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional equation for `benchmarkLQG_V2_cdm`. -/
theorem benchmarkLQG_V2_cdm_def : benchmarkLQG_V2_cdm = 1 := by rfl

@[simp, grind =]
theorem benchmarkLQG_V2_cdm_apply (i j : Fin 2) :
    benchmarkLQG_V2_cdm i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Benchmark measurement noise covariance $V_2 = 0.65 I_2$ for high-fidelity validation. -/
def benchmarkLQG_V2_hf : Matrix (Fin 2) (Fin 2) ℝ := (0.65 : ℝ) • 1

/-- Definitional equation for `benchmarkLQG_V2_hf`. -/
theorem benchmarkLQG_V2_hf_def : benchmarkLQG_V2_hf = (0.65 : ℝ) • 1 := by rfl

@[simp, grind =]
theorem benchmarkLQG_V2_hf_apply (i j : Fin 2) :
    benchmarkLQG_V2_hf i j = ((0.65 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by rfl

/-- Benchmark `2 × 5` LQR state-feedback gain matrix $K$ from Section VI. -/
def benchmarkLQG_K : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of ![![87.3944, -216.7677, -60.7947, -13.4353, -0.0618],
    ![-1.8244, 98.0650, 17.7303, 42.1399, 85.8027]]

/-- Definitional equation for `benchmarkLQG_K`. -/
theorem benchmarkLQG_K_def : benchmarkLQG_K = Matrix.of
    ![![87.3944, -216.7677, -60.7947, -13.4353, -0.0618],
      ![-1.8244, 98.0650, 17.7303, 42.1399, 85.8027]] := by rfl

@[simp, grind =]
theorem benchmarkLQG_K_apply (i : Fin 2) (j : Fin 5) : benchmarkLQG_K i j =
    ![![87.3944, -216.7677, -60.7947, -13.4353, -0.0618],
      ![-1.8244, 98.0650, 17.7303, 42.1399, 85.8027]] i j := by rfl

/-- Positive definiteness of `benchmarkLQG_V10`. -/
theorem benchmarkLQG_V10_posDef : benchmarkLQG_V10.PosDef := by
  rw [benchmarkLQG_V10_def]; exact Matrix.PosDef.one

/-- Positive definiteness of `benchmarkLQG_V`. -/
theorem benchmarkLQG_V_posDef : benchmarkLQG_V.PosDef := by
  rw [benchmarkLQG_V_def]; exact Matrix.PosDef.one

/-- Positive definiteness of `benchmarkLQG_V2_cdm`. -/
theorem benchmarkLQG_V2_cdm_posDef : benchmarkLQG_V2_cdm.PosDef := by
  rw [benchmarkLQG_V2_cdm_def]; exact Matrix.PosDef.one

/-- Positive definiteness of `benchmarkLQG_V2_hf`. -/
theorem benchmarkLQG_V2_hf_posDef : benchmarkLQG_V2_hf.PosDef := by
  rw [benchmarkLQG_V2_hf_def]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Unique filter CARE solvability and observer Hurwitz stability at Operating Point I. -/
theorem smib_opPoint1_filterCARE_of_posDef {V2 : Matrix (Fin 2) (Fin 2) ℝ} (hV2 : V2.PosDef)
    (q : ℝ) :
    let A := smibLinearA benchmarkCDMParams opPoint1State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint1State
    (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
    ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
      (A - smibFilterGain C V2 Ψ * C).IsHurwitzStable := by
  simpa only [smibFilterProcessCov_def, smibFilterGain_def] using
    Matrix.existsUnique_posDef_ltrFilterCARE (smibLinearB benchmarkCDMParams)
      benchmarkLQG_V10_posDef benchmarkLQG_V_posDef.posSemidef hV2
      smibLinear_opPoint1_isObservable.isContinuousDetectable q

/-- Unique filter CARE solvability and observer Hurwitz stability at Operating Point II. -/
theorem smib_opPoint2_filterCARE_of_posDef {V2 : Matrix (Fin 2) (Fin 2) ℝ} (hV2 : V2.PosDef)
    (q : ℝ) :
    let A := smibLinearA benchmarkCDMParams opPoint2State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint2State
    (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
    ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → A * Ψ + Ψ * Aᵀ +
      smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
      (A - smibFilterGain C V2 Ψ * C).IsHurwitzStable := by
  simpa only [smibFilterProcessCov_def, smibFilterGain_def] using
    Matrix.existsUnique_posDef_ltrFilterCARE (smibLinearB benchmarkCDMParams)
      benchmarkLQG_V10_posDef benchmarkLQG_V_posDef.posSemidef hV2
      smibLinear_opPoint2_isObservable.isContinuousDetectable q

/-- Filter CARE solvability and observer stability at OP I for `q = 0, 9.0005, 100, 5.25`. -/
theorem smib_opPoint1_benchmark_filterCARE :
    let A := smibLinearA benchmarkCDMParams opPoint1State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint1State
    let ok (V2 : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : Prop :=
      (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ A * Ψ + Ψ * Aᵀ +
        smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
      ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → A * Ψ + Ψ * Aᵀ +
        smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
        (A - smibFilterGain C V2 Ψ * C).IsHurwitzStable
    ok benchmarkLQG_V2_cdm 0 ∧ ok benchmarkLQG_V2_cdm 9.0005 ∧
      ok benchmarkLQG_V2_cdm 100 ∧ ok benchmarkLQG_V2_hf 5.25 :=
  ⟨smib_opPoint1_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 0,
   smib_opPoint1_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 9.0005,
   smib_opPoint1_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 100,
   smib_opPoint1_filterCARE_of_posDef benchmarkLQG_V2_hf_posDef 5.25⟩

/-- Filter CARE solvability and observer stability at OP II for `q = 0, 9.0005, 100, 5.25`. -/
theorem smib_opPoint2_benchmark_filterCARE :
    let A := smibLinearA benchmarkCDMParams opPoint2State
    let B := smibLinearB benchmarkCDMParams
    let C := smibLinearC benchmarkCDMParams opPoint2State
    let ok (V2 : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : Prop :=
      (∃! Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef ∧ A * Ψ + Ψ * Aᵀ +
        smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
      ∀ Ψ : Matrix (Fin 5) (Fin 5) ℝ, Ψ.PosDef → A * Ψ + Ψ * Aᵀ +
        smibFilterProcessCov B benchmarkLQG_V10 benchmarkLQG_V q - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
        (A - smibFilterGain C V2 Ψ * C).IsHurwitzStable
    ok benchmarkLQG_V2_cdm 0 ∧ ok benchmarkLQG_V2_cdm 9.0005 ∧
      ok benchmarkLQG_V2_cdm 100 ∧ ok benchmarkLQG_V2_hf 5.25 :=
  ⟨smib_opPoint2_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 0,
   smib_opPoint2_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 9.0005,
   smib_opPoint2_filterCARE_of_posDef benchmarkLQG_V2_cdm_posDef 100,
   smib_opPoint2_filterCARE_of_posDef benchmarkLQG_V2_hf_posDef 5.25⟩

/-- Exact trace of the benchmark closed-loop state-feedback matrix $A - B K$ at OP I. -/
theorem smib_benchmark_closedLoop_trace :
    (smibLinearA benchmarkCDMParams opPoint1State -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K).trace = -451.3785508 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Fin.sum_univ_five, Matrix.sub_apply, smibLinearA_apply,
    Matrix.mul_apply, Fin.sum_univ_two, smibLinearB_apply, cdmInput_def, benchmarkLQG_K_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, benchmarkCDMParams_def]
  norm_num

/-- Strict negativity of the trace of $A - B K$ at Operating Point I. -/
theorem smib_benchmark_closedLoop_trace_neg :
    (smibLinearA benchmarkCDMParams opPoint1State -
      smibLinearB benchmarkCDMParams * benchmarkLQG_K).trace < 0 := by
  rw [smib_benchmark_closedLoop_trace]; norm_num

/-- Physical lower limit $E_{FD,\min} = -5$ p.u. of the excitation field EMF. -/
def smibFieldEmfMin : ℝ := -5

/-- Definitional equation for `smibFieldEmfMin`. -/
theorem smibFieldEmfMin_def : smibFieldEmfMin = -5 := by rfl

/-- Physical upper limit $E_{FD,\max} = 5$ p.u. of the excitation field EMF. -/
def smibFieldEmfMax : ℝ := 5

/-- Definitional equation for `smibFieldEmfMax`. -/
theorem smibFieldEmfMax_def : smibFieldEmfMax = 5 := by rfl

/-- Physical lower limit $G_{V,\min} = 0$ p.u. of the turbine valve gate opening. -/
def smibGateOpeningMin : ℝ := 0

/-- Definitional equation for `smibGateOpeningMin`. -/
theorem smibGateOpeningMin_def : smibGateOpeningMin = 0 := by rfl

/-- Physical upper limit $G_{V,\max} = 1.2$ p.u. of the turbine valve gate opening. -/
def smibGateOpeningMax : ℝ := 1.2

/-- Definitional equation for `smibGateOpeningMax`. -/
theorem smibGateOpeningMax_def : smibGateOpeningMax = 1.2 := by rfl

/-- Operating Point I excitation field EMF $E_{FD0} = 2.529$ p.u. lies in $[-5, 5]$. -/
theorem opPoint1Input_mem_fieldEmfBounds :
    opPoint1Input 0 ∈ Set.Icc smibFieldEmfMin smibFieldEmfMax := by
  rw [opPoint1Input_apply, smibFieldEmfMin_def, smibFieldEmfMax_def, Set.mem_Icc]; norm_num

/-- Operating Point I turbine gate opening $G_{V0} = 1.0012$ p.u. lies in $[0, 1.2]$. -/
theorem opPoint1State_mem_gateOpeningBounds :
    opPoint1State 4 ∈ Set.Icc smibGateOpeningMin smibGateOpeningMax := by
  rw [opPoint1State_apply, smibGateOpeningMin_def, smibGateOpeningMax_def, Set.mem_Icc]; norm_num

/-- Operating Point II turbine gate opening $G_{V0} = 1.34899$ p.u. exceeds $1.2$ p.u. -/
theorem opPoint2State_not_mem_gateOpeningBounds :
    opPoint2State 4 ∉ Set.Icc smibGateOpeningMin smibGateOpeningMax := by
  rw [opPoint2State_apply, smibGateOpeningMin_def, smibGateOpeningMax_def, Set.mem_Icc]; norm_num

/-- Case 3 piecewise-constant mechanical power profile $P_m(t) = T_m(t)$ on $[0, 100]$ s. -/
noncomputable def case3MechanicalPower (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < 25 then 1
  else if 25 ≤ t ∧ t < 50 then 1.1
  else if 50 ≤ t ∧ t < 75 then 1
  else if 75 ≤ t ∧ t ≤ 100 then 0.9
  else 1

/-- Definitional equation for `case3MechanicalPower`. -/
theorem case3MechanicalPower_def (t : ℝ) :
    case3MechanicalPower t = if 0 ≤ t ∧ t < 25 then 1 else if 25 ≤ t ∧ t < 50 then 1.1
      else if 50 ≤ t ∧ t < 75 then 1 else if 75 ≤ t ∧ t ≤ 100 then 0.9 else 1 := by rfl

@[simp, grind =]
theorem case3MechanicalPower_apply (t : ℝ) :
    case3MechanicalPower t = if 0 ≤ t ∧ t < 25 then 1 else if 25 ≤ t ∧ t < 50 then 1.1
      else if 50 ≤ t ∧ t < 75 then 1 else if 75 ≤ t ∧ t ≤ 100 then 0.9 else 1 := by rfl

/-- On $[0, 25)$, `case3MechanicalPower t = 1`. -/
theorem case3MechanicalPower_eq_one_of_mem_Ico_zero_25 {t : ℝ} (ht : t ∈ Set.Ico 0 25) :
    case3MechanicalPower t = 1 := by
  rw [Set.mem_Ico] at ht; simp only [case3MechanicalPower_def, ht, and_self, ↓reduceIte]

/-- On $[25, 50)$, `case3MechanicalPower t = 1.1`. -/
theorem case3MechanicalPower_eq_one_point_one_of_mem_Ico_25_50 {t : ℝ} (ht : t ∈ Set.Ico 25 50) :
    case3MechanicalPower t = 1.1 := by
  rw [Set.mem_Ico] at ht; rw [case3MechanicalPower_def]; split_ifs <;> first | rfl | linarith

/-- On $[50, 75)$, `case3MechanicalPower t = 1`. -/
theorem case3MechanicalPower_eq_one_of_mem_Ico_50_75 {t : ℝ} (ht : t ∈ Set.Ico 50 75) :
    case3MechanicalPower t = 1 := by
  rw [Set.mem_Ico] at ht; rw [case3MechanicalPower_def]; split_ifs <;> first | rfl | linarith

/-- On $[75, 100]$, `case3MechanicalPower t = 0.9`. -/
theorem case3MechanicalPower_eq_zero_point_nine_of_mem_Icc_75_100 {t : ℝ}
    (ht : t ∈ Set.Icc 75 100) : case3MechanicalPower t = 0.9 := by
  rw [Set.mem_Icc] at ht; rw [case3MechanicalPower_def]; split_ifs <;> first | rfl | linarith

/-- Uniform $\pm 10\%$ range bound `case3MechanicalPower t ∈ [0.9, 1.1]`. -/
theorem case3MechanicalPower_mem_Icc (t : ℝ) :
    case3MechanicalPower t ∈ Set.Icc (0.9 : ℝ) 1.1 := by
  rw [case3MechanicalPower_def, Set.mem_Icc]; split_ifs <;> norm_num

end Papers.arxiv_2502_10889

end
