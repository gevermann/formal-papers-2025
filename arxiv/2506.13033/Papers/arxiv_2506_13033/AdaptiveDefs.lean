module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Adaptive Backtracking NAG-Free, Local Hessian Hölder Smoothness, NAG, and TM-Free

Extension of `Papers.arxiv_2506_13033.Defs` for `arXiv:2506.13033v3` definitions:

- `HasLocallyHolderHessianAt`: locally Hölder-smooth Hessian
  (`\label{def:locally-holder-hessian}` and `\label{ass:locally-smooth-hessian}`).
- `backtrackCountWith`, `backtrackLipWith`, `nagFreeAdaptiveState`, `nagFreeAdaptiveX`,
  `nagFreeAdaptiveY`, `nagFreeAdaptiveL`, `nagFreeAdaptiveLCur`, `nagFreeAdaptiveM`: full
  adaptive NAG-free with arbitrary backtracking factor `\gamma_L > 1`,
  geometric decay factor `\gamma > 1`, and initialization `m_0 = L_0`, together with
  `IsNagFreeAdaptiveTrajectory`.
- `nagState`, `nagX`, `nagY`: standard Nesterov accelerated gradient parameterized by
  `m' \in [m, L]` for the fixed-step NAG corollary.
- `tmFreeState`, `tmFreeX`, `tmFreeY`, `tmFreeM`: Triple Momentum extension TM-free.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Locally Hölder-Smooth Hessian -/

/-- Locally Hölder-smooth Hessian: the Hessian `\nabla^2 f` is locally Hölder-smooth at
`xStar` if there exist `L_H > 0`, `\delta_H > 0`, and `\alpha_H > 0` such that on
`\Vert x - xStar \Vert \le \delta_H`, `\nabla f` is differentiable and
`\Vert \nabla^2 f(x) - \nabla^2 f(xStar) \Vert \le L_H \Vert x - xStar \Vert^{\alpha_H}`. -/
def HasLocallyHolderHessianAt (f : E → ℝ) (xStar : E) : Prop :=
  ∃ L_H > 0, ∃ δ_H > 0, ∃ α_H > (0 : ℝ), ∀ x : E, ‖x - xStar‖ ≤ δ_H →
    DifferentiableAt ℝ (∇ f) x ∧ ‖hessianOp f x - hessianOp f xStar‖ ≤ L_H * ‖x - xStar‖ ^ α_H

theorem hasLocallyHolderHessianAt_def (f : E → ℝ) (xStar : E) :
    HasLocallyHolderHessianAt f xStar =
      (∃ L_H > 0, ∃ δ_H > 0, ∃ α_H > (0 : ℝ), ∀ x : E, ‖x - xStar‖ ≤ δ_H →
        DifferentiableAt ℝ (∇ f) x ∧
          ‖hessianOp f x - hessianOp f xStar‖ ≤ L_H * ‖x - xStar‖ ^ α_H) := by
  rfl

@[simp, grind =]
theorem hasLocallyHolderHessianAt_iff {f : E → ℝ} {xStar : E} :
    HasLocallyHolderHessianAt f xStar ↔
      ∃ L_H > 0, ∃ δ_H > 0, ∃ α_H > (0 : ℝ), ∀ x : E, ‖x - xStar‖ ≤ δ_H →
        DifferentiableAt ℝ (∇ f) x ∧
          ‖hessianOp f x - hessianOp f xStar‖ ≤ L_H * ‖x - xStar‖ ^ α_H := by
  rfl

theorem HasLocallyHolderHessianAt.differentiableAt_grad {f : E → ℝ} {xStar : E}
    (h : HasLocallyHolderHessianAt f xStar) : DifferentiableAt ℝ (∇ f) xStar := by
  rw [hasLocallyHolderHessianAt_iff] at h
  obtain ⟨_, _, δ_H, hδ, _, _, hlip⟩ := h
  exact (hlip xStar (by simp [hδ.le])).1

theorem HasLocallyLipschitzHessianAt.to_hasLocallyHolderHessianAt {f : E → ℝ} {xStar : E}
    (h : HasLocallyLipschitzHessianAt f xStar) : HasLocallyHolderHessianAt f xStar := by
  rw [hasLocallyLipschitzHessianAt_iff] at h
  rw [hasLocallyHolderHessianAt_iff]
  obtain ⟨L_H, hLH, δ_H, hδ, hlip⟩ := h
  refine ⟨L_H, hLH, δ_H, hδ, 1, zero_lt_one, fun x hx ↦ ?_⟩
  simpa [Real.rpow_one] using hlip x hx

/-! ### Adaptive Backtracking NAG-Free (`\label{alg:nag-free}`, `arXiv:2506.13033v3`) -/

/-- Number of `\gamma_L`-backtracking multiplications required from `Lt` at `x` to satisfy the
Armijo/descent test `\eqref{ineq:sm-gc-NEST-dl}`. -/
def backtrackCountWith (f : E → ℝ) (γL : ℝ) (x : E) (Lt : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ k : ℕ, satisfiesBacktrackDecrease f x (γL ^ k * Lt) then Nat.find h else 0

theorem backtrackCountWith_def (f : E → ℝ) (γL : ℝ) (x : E) (Lt : ℝ) :
    backtrackCountWith f γL x Lt =
      by
        classical
        exact if h : ∃ k : ℕ,
          satisfiesBacktrackDecrease f x (γL ^ k * Lt) then Nat.find h else 0 := by
  rfl

/-- Post-backtracking smoothness estimate `L_t^{\mathrm{cur}} = \gamma_L^k L_t` at iterate `x`. -/
def backtrackLipWith (f : E → ℝ) (γL : ℝ) (x : E) (Lt : ℝ) : ℝ :=
  γL ^ backtrackCountWith f γL x Lt * Lt

theorem backtrackLipWith_def (f : E → ℝ) (γL : ℝ) (x : E) (Lt : ℝ) :
    backtrackLipWith f γL x Lt = γL ^ backtrackCountWith f γL x Lt * Lt := by
  rfl

theorem IsSmoothStronglyConvex.backtrackLipWith_properties {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {γL Lt : ℝ} (hγL : 1 < γL) (hLt : 0 < Lt) (x : E) :
    satisfiesBacktrackDecrease f x (backtrackLipWith f γL x Lt) ∧
      Lt ≤ backtrackLipWith f γL x Lt ∧
      backtrackLipWith f γL x Lt ≤ max Lt (γL * L) := by
  classical
  have hγL0 : 0 < γL := zero_lt_one.trans hγL
  have hex : ∃ k : ℕ, satisfiesBacktrackDecrease f x (γL ^ k * Lt) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (L / Lt) hγL
    refine ⟨k, ?_⟩
    have hge : L ≤ γL ^ k * Lt := ((div_lt_iff₀ hLt).mp hk).le
    rw [satisfiesBacktrackDecrease_def, nagFreeDescentStep_apply]
    exact hf.descent_step_sub_le hge x
  have hspec := Nat.find_spec hex
  have hcnt : backtrackCountWith f γL x Lt = Nat.find hex := by
    rw [backtrackCountWith_def]
    simp [hex]
  have hdec : satisfiesBacktrackDecrease f x (backtrackLipWith f γL x Lt) := by
    simpa [backtrackLipWith, hcnt] using hspec
  have hpow : (1 : ℝ) ≤ γL ^ backtrackCountWith f γL x Lt := one_le_pow₀ hγL.le
  have hge_Lt : Lt ≤ backtrackLipWith f γL x Lt := by
    rw [backtrackLipWith_def]
    nlinarith
  have hle_max : backtrackLipWith f γL x Lt ≤ max Lt (γL * L) := by
    rcases Nat.eq_zero_or_pos (backtrackCountWith f γL x Lt) with hk0 | hkpos
    · rw [backtrackLipWith_def, hk0, pow_zero, one_mul]
      exact le_max_left _ _
    · have hprev_lt : backtrackCountWith f γL x Lt - 1 < Nat.find hex := by omega
      have hfail : ¬ satisfiesBacktrackDecrease f x
          (γL ^ (backtrackCountWith f γL x Lt - 1) * Lt) :=
        Nat.find_min hex hprev_lt
      have hlt_L : γL ^ (backtrackCountWith f γL x Lt - 1) * Lt < L := by
        by_contra hge
        push Not at hge
        apply hfail
        rw [satisfiesBacktrackDecrease_def, nagFreeDescentStep_apply]
        exact hf.descent_step_sub_le hge x
      have hpow_eq : backtrackLipWith f γL x Lt =
          γL * (γL ^ (backtrackCountWith f γL x Lt - 1) * Lt) := by
        rw [backtrackLipWith_def, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hkpos]
      rw [hpow_eq]
      exact (mul_lt_mul_of_pos_left hlt_L hγL0).le.trans (le_max_right _ _)
  exact ⟨hdec, hge_Lt, hle_max⟩

theorem IsSmoothStronglyConvex.backtrackLipWith_eq_self {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (γL : ℝ) (x : E) {Lt : ℝ} (hLt : L ≤ Lt) :
    backtrackLipWith f γL x Lt = Lt := by
  classical
  have hdec0 : satisfiesBacktrackDecrease f x (γL ^ 0 * Lt) := by
    rw [satisfiesBacktrackDecrease_def, nagFreeDescentStep_apply]
    simpa using hf.descent_step_sub_le hLt x
  have hex : ∃ k : ℕ, satisfiesBacktrackDecrease f x (γL ^ k * Lt) := ⟨0, hdec0⟩
  have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hdec0)
  have hcnt : backtrackCountWith f γL x Lt = 0 := by
    rw [backtrackCountWith_def]
    simp [hex, h0]
  rw [backtrackLipWith_def, hcnt, pow_zero, one_mul]

/-- Combined state `((x_t, y_t), (L_t^{\mathrm{in}}, m_t))` of NAG-free (`\label{alg:nag-free}`
in `arXiv:2506.13033v3`) initialized at `x_0 = y_0 = x₀` and `m_0 = L_0^{\mathrm{in}} = L₀`. -/
def nagFreeAdaptiveState (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) : ℕ → (E × E) × (ℝ × ℝ)
  | 0 => ((x₀, x₀), (L₀, L₀))
  | t + 1 =>
    let st := nagFreeAdaptiveState f γ γL x₀ L₀ t
    let x := st.1.1
    let y := st.1.2
    let Lt := backtrackLipWith f γL x st.2.1
    let mt := st.2.2
    let yNext := nagFreeDescentStep f Lt x
    let xNext := nagFreeExtrapStep Lt mt yNext y
    let mNext := by
      classical
      exact if xNext = x then mt
        else
          let c := effectiveCurvature f xNext x
          if c < mt then min (mt / γ) c else mt
    ((xNext, yNext), (Lt, mNext))

/-- Iterate `x_t` of NAG-free (`\label{alg:nag-free}` in `arXiv:2506.13033v3`). -/
def nagFreeAdaptiveX (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) : E :=
  (nagFreeAdaptiveState f γ γL x₀ L₀ t).1.1

/-- Descent iterate `y_t` of NAG-free (`\label{alg:nag-free}` in `arXiv:2506.13033v3`). -/
def nagFreeAdaptiveY (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) : E :=
  (nagFreeAdaptiveState f γ γL x₀ L₀ t).1.2

/-- Pre-backtracking smoothness estimate entering iteration `t` of NAG-free (`\label{alg:nag-free}`,
`L_0^{\mathrm{in}} = L₀`). -/
def nagFreeAdaptiveL (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) : ℝ :=
  (nagFreeAdaptiveState f γ γL x₀ L₀ t).2.1

/-- Post-backtracking smoothness parameter `L_t` used during step `t` of NAG-free. -/
def nagFreeAdaptiveLCur (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) : ℝ :=
  backtrackLipWith f γL (nagFreeAdaptiveX f γ γL x₀ L₀ t) (nagFreeAdaptiveL f γ γL x₀ L₀ t)

/-- Online strong-convexity estimate `m_t` of NAG-free (`\label{alg:nag-free}` in
`arXiv:2506.13033v3`). -/
def nagFreeAdaptiveM (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) : ℝ :=
  (nagFreeAdaptiveState f γ γL x₀ L₀ t).2.2

@[simp]
theorem nagFreeAdaptiveX_zero (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) :
    nagFreeAdaptiveX f γ γL x₀ L₀ 0 = x₀ := by rfl

@[simp]
theorem nagFreeAdaptiveY_zero (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) :
    nagFreeAdaptiveY f γ γL x₀ L₀ 0 = x₀ := by rfl

@[simp]
theorem nagFreeAdaptiveL_zero (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) :
    nagFreeAdaptiveL f γ γL x₀ L₀ 0 = L₀ := by rfl

@[simp]
theorem nagFreeAdaptiveM_zero (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) :
    nagFreeAdaptiveM f γ γL x₀ L₀ 0 = L₀ := by rfl

theorem nagFreeAdaptiveLCur_def (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    nagFreeAdaptiveLCur f γ γL x₀ L₀ t =
      backtrackLipWith f γL (nagFreeAdaptiveX f γ γL x₀ L₀ t)
        (nagFreeAdaptiveL f γ γL x₀ L₀ t) := by
  rfl

@[simp]
theorem nagFreeAdaptiveL_succ (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    nagFreeAdaptiveL f γ γL x₀ L₀ (t + 1) = nagFreeAdaptiveLCur f γ γL x₀ L₀ t := by
  rfl

@[simp]
theorem nagFreeAdaptiveY_succ (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) =
      nagFreeDescentStep f (nagFreeAdaptiveLCur f γ γL x₀ L₀ t)
        (nagFreeAdaptiveX f γ γL x₀ L₀ t) := by
  rfl

@[simp]
theorem nagFreeAdaptiveX_succ (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) =
      nagFreeExtrapStep (nagFreeAdaptiveLCur f γ γL x₀ L₀ t)
        (nagFreeAdaptiveM f γ γL x₀ L₀ t)
        (nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1))
        (nagFreeAdaptiveY f γ γL x₀ L₀ t) := by
  rfl

theorem nagFreeAdaptiveM_succ (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    nagFreeAdaptiveM f γ γL x₀ L₀ (t + 1) =
      by
        classical
        exact if nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) = nagFreeAdaptiveX f γ γL x₀ L₀ t then
          nagFreeAdaptiveM f γ γL x₀ L₀ t
        else if effectiveCurvature f (nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1))
            (nagFreeAdaptiveX f γ γL x₀ L₀ t) < nagFreeAdaptiveM f γ γL x₀ L₀ t then
          min (nagFreeAdaptiveM f γ γL x₀ L₀ t / γ)
            (effectiveCurvature f (nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1))
              (nagFreeAdaptiveX f γ γL x₀ L₀ t))
        else
          nagFreeAdaptiveM f γ γL x₀ L₀ t := by
  rfl

theorem nagFreeAdaptiveM_succ_of_ne (f : E → ℝ) (γ γL : ℝ) (x₀ : E) (L₀ : ℝ) {t : ℕ}
    (hne : nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) ≠ nagFreeAdaptiveX f γ γL x₀ L₀ t) :
    nagFreeAdaptiveM f γ γL x₀ L₀ (t + 1) =
      by
        classical
        exact if effectiveCurvature f (nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1))
            (nagFreeAdaptiveX f γ γL x₀ L₀ t) < nagFreeAdaptiveM f γ γL x₀ L₀ t then
          min (nagFreeAdaptiveM f γ γL x₀ L₀ t / γ)
            (effectiveCurvature f (nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1))
              (nagFreeAdaptiveX f γ γL x₀ L₀ t))
        else
          nagFreeAdaptiveM f γ γL x₀ L₀ t := by
  classical
  rw [nagFreeAdaptiveM_succ]
  simp only [hne, ↓reduceIte]

/-- The online curvature estimates `m_t` of NAG-free are nonincreasing
whenever `\gamma \ge 1` and `0 \le m_t` (in particular for `f \in \mathcal{S}(L, m)`, `L_0 > 0`,
and `\gamma > 1`). -/
theorem antitone_nagFreeAdaptiveM_of_pos (f : E → ℝ) {γ γL : ℝ} (hγ : 1 ≤ γ) (x₀ : E) (L₀ : ℝ)
    (hm_nn : ∀ t : ℕ, 0 ≤ nagFreeAdaptiveM f γ γL x₀ L₀ t) :
    Antitone (nagFreeAdaptiveM f γ γL x₀ L₀) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  classical
  rw [nagFreeAdaptiveM_succ]
  split_ifs with hEq hlt
  · exact le_rfl
  · exact (min_le_left _ _).trans (div_le_self (hm_nn t) hγ)
  · exact le_rfl

/-- Time-varying trajectory predicate matching `\label{app:global_convergence}`
(`app_global_convergence.tex:45-67`) for arbitrary nondecreasing smoothness sequences `LSeq` and
nonincreasing `mEst`. -/
def IsNagFreeAdaptiveTrajectory (f : E → ℝ) (x y : ℕ → E) (LSeq mEst : ℕ → ℝ) : Prop :=
  y 0 = x 0 ∧
    Monotone LSeq ∧
    (∀ t : ℕ, 0 < LSeq t) ∧
    (∀ t : ℕ, satisfiesBacktrackDecrease f (x t) (LSeq t)) ∧
    (∀ t : ℕ, y (t + 1) = nagFreeDescentStep f (LSeq t) (x t)) ∧
    (∀ t : ℕ, x (t + 1) = nagFreeExtrapStep (LSeq t) (mEst t) (y (t + 1)) (y t)) ∧
    Antitone mEst ∧
    (∀ t : ℕ, 0 < mEst t) ∧
    (∀ t : ℕ, mEst t ≤ LSeq t)

theorem isNagFreeAdaptiveTrajectory_def (f : E → ℝ) (x y : ℕ → E) (LSeq mEst : ℕ → ℝ) :
    IsNagFreeAdaptiveTrajectory f x y LSeq mEst =
      (y 0 = x 0 ∧
        Monotone LSeq ∧
        (∀ t : ℕ, 0 < LSeq t) ∧
        (∀ t : ℕ, satisfiesBacktrackDecrease f (x t) (LSeq t)) ∧
        (∀ t : ℕ, y (t + 1) = nagFreeDescentStep f (LSeq t) (x t)) ∧
        (∀ t : ℕ, x (t + 1) = nagFreeExtrapStep (LSeq t) (mEst t) (y (t + 1)) (y t)) ∧
        Antitone mEst ∧
        (∀ t : ℕ, 0 < mEst t) ∧
        (∀ t : ℕ, mEst t ≤ LSeq t)) := by
  rfl

theorem IsSmoothStronglyConvex.toAdaptiveTrajectory {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {x y : ℕ → E}
    {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) :
    IsNagFreeAdaptiveTrajectory f x y (fun _ ↦ LBar) mEst := by
  obtain ⟨hy0, hy_step, hx_step, hant, hm0, hm_pos, _, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  refine ⟨hy0, monotone_const, fun _ ↦ hf.smooth_pos.trans_le hL,
    fun t ↦ by
      rw [satisfiesBacktrackDecrease_def, nagFreeDescentStep_apply]
      exact hf.descent_step_sub_le hL (x t),
    hy_step, hx_step, hant, hm_pos, fun t ↦ (hant (Nat.zero_le t)).trans (hm0.trans hL)⟩

/-- Core structural invariants of NAG-free (`\label{alg:nag-free}` in `arXiv:2506.13033v3`):
`L_t^{\mathrm{cur}}` is monotone in `[L_0, \max(L_0, \gamma_L L)]`, satisfies sufficient decrease,
`m_t` is antitone in `(0, L_0]` with `m_t \le L_t^{\mathrm{cur}}`, and when `m \le L_0` it satisfies
`SatisfiesGeometricUpdateWeak m \gamma`. -/
theorem IsSmoothStronglyConvex.nagFreeAdaptive_properties {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {γ γL : ℝ} (hγ : 1 < γ) (hγL : 1 < γL)
    (x₀ : E) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    let x := nagFreeAdaptiveX f γ γL x₀ L₀
    let y := nagFreeAdaptiveY f γ γL x₀ L₀
    let LCur := nagFreeAdaptiveLCur f γ γL x₀ L₀
    let mEst := nagFreeAdaptiveM f γ γL x₀ L₀
    IsNagFreeAdaptiveTrajectory f x y LCur mEst ∧
      (∀ t : ℕ, L₀ ≤ LCur t ∧ LCur t ≤ max L₀ (γL * L)) ∧
      (∀ t : ℕ, mEst t ≤ L₀) ∧
      (m ≤ L₀ → SatisfiesGeometricUpdateWeak m γ mEst) := by
  intro x y LCur mEst
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hL_bounds : ∀ t : ℕ, L₀ ≤ nagFreeAdaptiveL f γ γL x₀ L₀ t ∧
      nagFreeAdaptiveL f γ γL x₀ L₀ t ≤ max L₀ (γL * L) ∧
      L₀ ≤ LCur t ∧ LCur t ≤ max L₀ (γL * L) ∧
      satisfiesBacktrackDecrease f (x t) (LCur t) ∧
      nagFreeAdaptiveL f γ γL x₀ L₀ t ≤ LCur t := by
    intro t
    induction t with
    | zero =>
      have hp := hf.backtrackLipWith_properties hγL hL₀ (x 0)
      have hLCur_eq : LCur 0 = backtrackLipWith f γL (x 0) L₀ := rfl
      rw [nagFreeAdaptiveL_zero]
      exact ⟨le_rfl, le_max_left _ _, hLCur_eq ▸ hp.2.1, hLCur_eq ▸ hp.2.2,
        hLCur_eq ▸ hp.1, hLCur_eq ▸ hp.2.1⟩
    | succ t ih =>
      have hLt1_pos : 0 < nagFreeAdaptiveL f γ γL x₀ L₀ (t + 1) := by
        rw [nagFreeAdaptiveL_succ]; exact hL₀.trans_le ih.2.2.1
      have hp := hf.backtrackLipWith_properties hγL hLt1_pos (x (t + 1))
      rw [nagFreeAdaptiveL_succ] at hp ⊢
      have hLCur_eq : LCur (t + 1) = backtrackLipWith f γL (x (t + 1)) (LCur t) := rfl
      refine ⟨ih.2.2.1, ih.2.2.2.1, ih.2.2.1.trans (hLCur_eq ▸ hp.2.1), ?_, hLCur_eq ▸ hp.1,
        hLCur_eq ▸ hp.2.1⟩
      exact (hLCur_eq ▸ hp.2.2).trans (max_le ih.2.2.2.1 (le_max_right _ _))
  have hLCur_mono : Monotone LCur := monotone_nat_of_le_succ fun t ↦ by
    have h := (hL_bounds (t + 1)).2.2.2.2.2
    rwa [nagFreeAdaptiveL_succ] at h
  have hm_bounds : ∀ t : ℕ, 0 < mEst t ∧ mEst t ≤ L₀ ∧ mEst t ≤ LCur t ∧
      (m ≤ L₀ → m / γ ≤ mEst t) ∧
      (t ≠ 0 → mEst t ≤ mEst (t - 1)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, fun hmL₀ ↦ ?_, fun h ↦ (h rfl).elim⟩
      · simpa [mEst] using hL₀
      · simp [mEst]
      · simpa [mEst] using (hL_bounds 0).2.2.1
      · simpa [mEst] using (div_le_self hf.strong_pos.le hγ.le).trans hmL₀
    | succ t ih =>
      classical
      have hcur_mono : LCur t ≤ LCur (t + 1) := hLCur_mono (Nat.le_succ t)
      dsimp only [mEst]
      simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, Nat.add_sub_cancel, forall_true_left]
      rw [nagFreeAdaptiveM_succ]
      split_ifs with hEq hlt
      · exact ⟨ih.1, ih.2.1, ih.2.2.1.trans hcur_mono, ih.2.2.2.1, le_rfl⟩
      · have hc := hf.effectiveCurvature_mem_Icc hEq
        have hdiv_pos : 0 < mEst t / γ := div_pos ih.1 hγ0
        have hmin_pos : 0 < min (mEst t / γ) (effectiveCurvature f (x (t + 1)) (x t)) :=
          lt_min hdiv_pos (hf.strong_pos.trans_le hc.1)
        have hle_mt : min (mEst t / γ) (effectiveCurvature f (x (t + 1)) (x t)) ≤ mEst t :=
          (min_le_left _ _).trans (div_le_self ih.1.le hγ.le)
        have hmt_gt_m : m < mEst t := hc.1.trans_lt hlt
        refine ⟨hmin_pos, hle_mt.trans ih.2.1, hle_mt.trans (ih.2.2.1.trans hcur_mono),
          fun _ ↦ ?_, hle_mt⟩
        exact le_min (div_le_div_of_nonneg_right hmt_gt_m.le hγ0.le)
          ((div_le_self hf.strong_pos.le hγ.le).trans hc.1)
      · exact ⟨ih.1, ih.2.1, ih.2.2.1.trans hcur_mono, ih.2.2.2.1, le_rfl⟩
  have hm_anti : Antitone mEst := antitone_nat_of_succ_le fun t ↦ (hm_bounds (t + 1)).2.2.2.2
    (Nat.succ_ne_zero t)
  refine ⟨⟨nagFreeAdaptiveY_zero f γ γL x₀ L₀, hLCur_mono, fun t ↦ hL₀.trans_le (hL_bounds t).2.2.1,
      fun t ↦ (hL_bounds t).2.2.2.2.1, nagFreeAdaptiveY_succ f γ γL x₀ L₀,
      nagFreeAdaptiveX_succ f γ γL x₀ L₀, hm_anti, fun t ↦ (hm_bounds t).1,
      fun t ↦ (hm_bounds t).2.2.1⟩,
    fun t ↦ ⟨(hL_bounds t).2.2.1, (hL_bounds t).2.2.2.1⟩,
    fun t ↦ (hm_bounds t).2.1,
    fun hmL₀ ↦ ?_⟩
  rw [satisfiesGeometricUpdateWeak_iff]
  refine ⟨hγ, fun t ↦ (hm_bounds t).2.2.2.1 hmL₀, fun t hlt ↦ ?_⟩
  refine ⟨(hm_bounds (t + 1)).2.2.2.1 hmL₀, ?_⟩
  classical
  have hlt' := hlt
  dsimp only [mEst] at hlt' ⊢
  rw [nagFreeAdaptiveM_succ] at hlt' ⊢
  split_ifs at hlt' ⊢ with hEq hclt
  · exact (lt_irrefl _ hlt').elim
  · exact min_le_left _ _
  · exact (lt_irrefl _ hlt').elim

/-- Whenever `L \le L_0`, backtracking never triggers (`L_t^{\mathrm{cur}} = L_0`), and NAG-free
with `m_0 = L_0` coincides identically with `nagFreeGeom` at
`(LBar = L_0, m_0 = L_0)`. -/
theorem IsSmoothStronglyConvex.nagFreeAdaptive_eq_nagFreeGeom_of_le {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (γ γL : ℝ) (x₀ : E) {L₀ : ℝ} (hL₀ : L ≤ L₀) (t : ℕ) :
    nagFreeAdaptiveX f γ γL x₀ L₀ t = nagFreeGeomX f L₀ γ x₀ L₀ t ∧
      nagFreeAdaptiveY f γ γL x₀ L₀ t = nagFreeGeomY f L₀ γ x₀ L₀ t ∧
      nagFreeAdaptiveM f γ γL x₀ L₀ t = nagFreeGeomM f L₀ γ x₀ L₀ t ∧
      nagFreeAdaptiveL f γ γL x₀ L₀ t = L₀ ∧
      nagFreeAdaptiveLCur f γ γL x₀ L₀ t = L₀ := by
  have hcur_eq : ∀ s : ℕ, nagFreeAdaptiveL f γ γL x₀ L₀ s = L₀ →
      nagFreeAdaptiveLCur f γ γL x₀ L₀ s = L₀ := fun s hLs ↦ by
    rw [nagFreeAdaptiveLCur_def, hLs]
    exact hf.backtrackLipWith_eq_self γL _ hL₀
  have hind : ∀ s : ℕ, nagFreeAdaptiveState f γ γL x₀ L₀ s =
      ((nagFreeGeomX f L₀ γ x₀ L₀ s, nagFreeGeomY f L₀ γ x₀ L₀ s),
        (L₀, nagFreeGeomM f L₀ γ x₀ L₀ s)) := by
    intro s
    induction s with
    | zero =>
      simp [nagFreeAdaptiveState, nagFreeGeomX_zero, nagFreeGeomY_zero, nagFreeGeomM_zero]
    | succ s ih =>
      have hx : nagFreeAdaptiveX f γ γL x₀ L₀ s = nagFreeGeomX f L₀ γ x₀ L₀ s := by
        simpa [nagFreeAdaptiveX] using congr_arg (fun p ↦ p.1.1) ih
      have hy : nagFreeAdaptiveY f γ γL x₀ L₀ s = nagFreeGeomY f L₀ γ x₀ L₀ s := by
        simpa [nagFreeAdaptiveY] using congr_arg (fun p ↦ p.1.2) ih
      have hLs : nagFreeAdaptiveL f γ γL x₀ L₀ s = L₀ := by
        simpa [nagFreeAdaptiveL] using congr_arg (fun p ↦ p.2.1) ih
      have hm : nagFreeAdaptiveM f γ γL x₀ L₀ s = nagFreeGeomM f L₀ γ x₀ L₀ s := by
        simpa [nagFreeAdaptiveM] using congr_arg (fun p ↦ p.2.2) ih
      have hLC : nagFreeAdaptiveLCur f γ γL x₀ L₀ s = L₀ := hcur_eq s hLs
      have hy1 : nagFreeAdaptiveY f γ γL x₀ L₀ (s + 1) = nagFreeGeomY f L₀ γ x₀ L₀ (s + 1) := by
        rw [nagFreeAdaptiveY_succ, hLC, hx, nagFreeGeomY_succ]
      have hx1 : nagFreeAdaptiveX f γ γL x₀ L₀ (s + 1) = nagFreeGeomX f L₀ γ x₀ L₀ (s + 1) := by
        rw [nagFreeAdaptiveX_succ, hLC, hm, hy1, hy, nagFreeGeomX_succ]
      have hm1 : nagFreeAdaptiveM f γ γL x₀ L₀ (s + 1) = nagFreeGeomM f L₀ γ x₀ L₀ (s + 1) := by
        classical
        rw [nagFreeAdaptiveM_succ, nagFreeGeomM_succ, hx1, hx, hm]
        split_ifs with hEq hlt
        · rfl
        · rw [min_comm]
        · rfl
      have hLs1 : nagFreeAdaptiveL f γ γL x₀ L₀ (s + 1) = L₀ := by
        rw [nagFreeAdaptiveL_succ, hLC]
      change ((nagFreeAdaptiveX f γ γL x₀ L₀ (s + 1), nagFreeAdaptiveY f γ γL x₀ L₀ (s + 1)),
        (nagFreeAdaptiveL f γ γL x₀ L₀ (s + 1), nagFreeAdaptiveM f γ γL x₀ L₀ (s + 1))) = _
      rw [hx1, hy1, hLs1, hm1]
  have hst := hind t
  have hx : nagFreeAdaptiveX f γ γL x₀ L₀ t = nagFreeGeomX f L₀ γ x₀ L₀ t := by
    simpa [nagFreeAdaptiveX] using congr_arg (fun p ↦ p.1.1) hst
  have hy : nagFreeAdaptiveY f γ γL x₀ L₀ t = nagFreeGeomY f L₀ γ x₀ L₀ t := by
    simpa [nagFreeAdaptiveY] using congr_arg (fun p ↦ p.1.2) hst
  have hL_eq : nagFreeAdaptiveL f γ γL x₀ L₀ t = L₀ := by
    simpa [nagFreeAdaptiveL] using congr_arg (fun p ↦ p.2.1) hst
  have hm : nagFreeAdaptiveM f γ γL x₀ L₀ t = nagFreeGeomM f L₀ γ x₀ L₀ t := by
    simpa [nagFreeAdaptiveM] using congr_arg (fun p ↦ p.2.2) hst
  exact ⟨hx, hy, hm, hL_eq, hcur_eq t hL_eq⟩

theorem IsSmoothStronglyConvex.nagFreeAdaptiveM_succ_le_of_lt {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {γ γL : ℝ} (x₀ : E) {L₀ : ℝ} (hL₀ : L < L₀)
    (hx₀ : x₀ ≠ minimizer f) :
    nagFreeAdaptiveM f γ γL x₀ L₀ 1 ≤ L := by
  have h0 := hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ hL₀.le 0
  have h1 := hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ hL₀.le 1
  have hL_pos : 0 < L₀ := hf.smooth_pos.trans hL₀
  have hy1 : nagFreeAdaptiveY f γ γL x₀ L₀ 1 = x₀ - L₀⁻¹ • ∇ f x₀ := by
    rw [nagFreeAdaptiveY_succ, h0.2.2.2.2, nagFreeAdaptiveX_zero, nagFreeDescentStep_apply]
  have hx1 : nagFreeAdaptiveX f γ γL x₀ L₀ 1 = nagFreeAdaptiveY f γ γL x₀ L₀ 1 := by
    rw [nagFreeAdaptiveX_succ, h0.2.2.2.2, nagFreeAdaptiveM_zero, nagFreeAdaptiveY_zero,
      nagFreeExtrapStep_apply, nagFreeMomentum_self, zero_smul, add_zero]
  have hgrad_ne : ∇ f x₀ ≠ 0 := fun hg ↦
    hx₀ ((hf.eq_minimizer_iff_gradient_eq_zero).mpr hg)
  have hx_ne : nagFreeAdaptiveX f γ γL x₀ L₀ 1 ≠ nagFreeAdaptiveX f γ γL x₀ L₀ 0 := by
    rw [hx1, hy1, nagFreeAdaptiveX_zero]
    intro hEq
    have hsm : L₀⁻¹ • ∇ f x₀ = 0 := sub_eq_self.mp hEq
    exact hgrad_ne ((smul_eq_zero.mp hsm).resolve_left (inv_ne_zero hL_pos.ne'))
  have hc_mem := hf.effectiveCurvature_mem_Icc hx_ne
  classical
  rw [nagFreeAdaptiveM_succ_of_ne f γ γL x₀ L₀ hx_ne, nagFreeAdaptiveM_zero,
    nagFreeAdaptiveX_zero]
  have hlt : effectiveCurvature f (nagFreeAdaptiveX f γ γL x₀ L₀ 1) x₀ < L₀ :=
    hc_mem.2.trans_lt hL₀
  simp only [hlt, ↓reduceIte]
  exact (min_le_right _ _).trans hc_mem.2

/-! ### Standard NAG -/

/-- State `(x_t, y_t)` of constant-parameter NAG parameterized by `m' \in [m, L]` with step size
`1 / L` and initial state `x_0 = y_0 = x₀`. -/
def nagState (f : E → ℝ) (L m' : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 =>
    let st := nagState f L m' x₀ t
    let yNext := nagFreeDescentStep f L st.1
    let xNext := nagFreeExtrapStep L m' yNext st.2
    (xNext, yNext)

/-- Momentum iterate `x_t^{\mathrm{NAG}}` of constant-parameter NAG. -/
def nagX (f : E → ℝ) (L m' : ℝ) (x₀ : E) (t : ℕ) : E :=
  (nagState f L m' x₀ t).1

/-- Descent iterate `y_t^{\mathrm{NAG}}` of constant-parameter NAG. -/
def nagY (f : E → ℝ) (L m' : ℝ) (x₀ : E) (t : ℕ) : E :=
  (nagState f L m' x₀ t).2

@[simp]
theorem nagX_zero (f : E → ℝ) (L m' : ℝ) (x₀ : E) : nagX f L m' x₀ 0 = x₀ := by rfl

@[simp]
theorem nagY_zero (f : E → ℝ) (L m' : ℝ) (x₀ : E) : nagY f L m' x₀ 0 = x₀ := by rfl

@[simp]
theorem nagY_succ (f : E → ℝ) (L m' : ℝ) (x₀ : E) (t : ℕ) :
    nagY f L m' x₀ (t + 1) = nagFreeDescentStep f L (nagX f L m' x₀ t) := by rfl

@[simp]
theorem nagX_succ (f : E → ℝ) (L m' : ℝ) (x₀ : E) (t : ℕ) :
    nagX f L m' x₀ (t + 1) =
      nagFreeExtrapStep L m' (nagY f L m' x₀ (t + 1)) (nagY f L m' x₀ t) := by rfl

theorem IsSmoothStronglyConvex.isNagFreeAdaptiveTrajectory_nag {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {m' : ℝ} (hm' : m' ∈ Icc m L) (x₀ : E) :
    IsNagFreeAdaptiveTrajectory f (nagX f L m' x₀) (nagY f L m' x₀) (fun _ ↦ L)
      (fun _ ↦ m') := by
  rw [isNagFreeAdaptiveTrajectory_def]
  refine ⟨nagY_zero f L m' x₀, monotone_const, fun _ ↦ hf.smooth_pos,
    fun t ↦ by
      rw [satisfiesBacktrackDecrease_def, nagFreeDescentStep_apply]
      exact hf.descent_step_sub_le le_rfl _,
    nagY_succ f L m' x₀, nagX_succ f L m' x₀, antitone_const,
    fun _ ↦ hf.strong_pos.trans_le hm'.1, fun _ ↦ hm'.2⟩

/-! ### Triple Momentum Extension TM-Free -/

/-- Contraction rate hyperparameter `\rho_t = 1 - \sqrt{m_t / L}` in the TM-free algorithm. -/
def tmFreeRho (L mt : ℝ) : ℝ :=
  1 - Real.sqrt (mt / L)

theorem tmFreeRho_def (L mt : ℝ) : tmFreeRho L mt = 1 - Real.sqrt (mt / L) := by rfl

/-- State `((x_t, y_t), (\xi_t, \xi_{t-1}), m_t)` of TM-free,
parameterized by the output extrapolation map `\delta_t = \delta_{\mathrm{fn}}(\rho_t)` (e.g.,
`\delta_{\mathrm{fn}}(\rho) = \rho^2 / (1 - \rho^2)` in Triple Momentum), initialized with
`\xi_{-1} = y_0 = x_0 = \xi_0` and `m_0 = L`. -/
def tmFreeState (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) :
    ℕ → (E × E) × (E × E) × ℝ
  | 0 => ((ξ₀, ξ₀), (ξ₀, ξ₀), L)
  | t + 1 =>
    let st := tmFreeState f L γ δFn ξ₀ t
    let y := st.1.2
    let xi := st.2.1.1
    let xiPrev := st.2.1.2
    let mt := st.2.2
    let rho := tmFreeRho L mt
    let alpha := (1 + rho) / L
    let beta := rho ^ 2 / (2 - rho)
    let gammaCoeff := rho ^ 2 / ((1 + rho) * (2 - rho))
    let deltaCoeff := δFn rho
    let xiNext := (1 + beta) • xi - beta • xiPrev - alpha • ∇ f y
    let yNext := (1 + gammaCoeff) • xiNext - gammaCoeff • xi
    let xNext := (1 + deltaCoeff) • xiNext - deltaCoeff • xi
    let mNext := by
      classical
      exact if yNext = y then mt
        else
          let c := effectiveCurvature f yNext y
          if c < mt then min (mt / γ) c else mt
    ((xNext, yNext), (xiNext, xi), mNext)

/-- Output iterate `x_t` of TM-free. -/
def tmFreeX (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) (t : ℕ) : E :=
  (tmFreeState f L γ δFn ξ₀ t).1.1

/-- Gradient-evaluation iterate `y_t` of TM-free. -/
def tmFreeY (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) (t : ℕ) : E :=
  (tmFreeState f L γ δFn ξ₀ t).1.2

/-- Online strong-convexity estimate `m_t` of TM-free. -/
def tmFreeM (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) (t : ℕ) : ℝ :=
  (tmFreeState f L γ δFn ξ₀ t).2.2

@[simp]
theorem tmFreeX_zero (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) :
    tmFreeX f L γ δFn ξ₀ 0 = ξ₀ := by rfl

@[simp]
theorem tmFreeY_zero (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) :
    tmFreeY f L γ δFn ξ₀ 0 = ξ₀ := by rfl

@[simp]
theorem tmFreeM_zero (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) :
    tmFreeM f L γ δFn ξ₀ 0 = L := by rfl

theorem tmFreeM_succ (f : E → ℝ) (L γ : ℝ) (δFn : ℝ → ℝ) (ξ₀ : E) (t : ℕ) :
    tmFreeM f L γ δFn ξ₀ (t + 1) =
      by
        classical
        exact if tmFreeY f L γ δFn ξ₀ (t + 1) = tmFreeY f L γ δFn ξ₀ t then
          tmFreeM f L γ δFn ξ₀ t
        else if effectiveCurvature f (tmFreeY f L γ δFn ξ₀ (t + 1))
            (tmFreeY f L γ δFn ξ₀ t) < tmFreeM f L γ δFn ξ₀ t then
          min (tmFreeM f L γ δFn ξ₀ t / γ)
            (effectiveCurvature f (tmFreeY f L γ δFn ξ₀ (t + 1))
              (tmFreeY f L γ δFn ξ₀ t))
        else
          tmFreeM f L γ δFn ξ₀ t := by
  rfl

/-- For `f \in \mathcal{S}(L, m)` and `\gamma > 1`, the curvature estimates `m_t` of TM-free
are nonincreasing and remain in `[m / \gamma, L]`. -/
theorem IsSmoothStronglyConvex.tmFreeM_mem_Icc_and_antitone [Nontrivial E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {γ : ℝ} (hγ : 1 < γ) (δFn : ℝ → ℝ) (ξ₀ : E) :
    Antitone (tmFreeM f L γ δFn ξ₀) ∧
      ∀ t : ℕ, tmFreeM f L γ δFn ξ₀ t ∈ Icc (m / γ) L := by
  have hmL : m ≤ L := hf.le_smooth
  have hmγ_pos : 0 < m / γ := div_pos hf.strong_pos (zero_lt_one.trans hγ)
  have hmγ_le_m : m / γ ≤ m := div_le_self hf.strong_pos.le hγ.le
  have hmem : ∀ t : ℕ, tmFreeM f L γ δFn ξ₀ t ∈ Icc (m / γ) L := by
    intro t
    induction t with
    | zero =>
      rw [tmFreeM_zero]
      exact ⟨hmγ_le_m.trans hmL, le_rfl⟩
    | succ t ih =>
      classical
      rw [tmFreeM_succ]
      split_ifs with hEq hlt
      · exact ih
      · have hc := hf.effectiveCurvature_mem_Icc hEq
        have hmt_gt_m : m < tmFreeM f L γ δFn ξ₀ t := hc.1.trans_lt hlt
        have hmt_nn : 0 ≤ tmFreeM f L γ δFn ξ₀ t := hmγ_pos.le.trans ih.1
        refine ⟨le_min (div_le_div_of_nonneg_right hmt_gt_m.le (zero_lt_one.trans hγ).le)
            (hmγ_le_m.trans hc.1), ?_⟩
        exact (min_le_left _ _).trans ((div_le_self hmt_nn hγ.le).trans ih.2)
      · exact ih
  refine ⟨antitone_nat_of_succ_le fun t ↦ ?_, hmem⟩
  classical
  rw [tmFreeM_succ]
  split_ifs with hEq hlt
  · exact le_rfl
  · exact (min_le_left _ _).trans
      (div_le_self (hmγ_pos.le.trans (hmem t).1) hγ.le)
  · exact le_rfl

end

end

end Papers.arxiv_2506_13033
