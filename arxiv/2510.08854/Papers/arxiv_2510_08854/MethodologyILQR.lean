module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import PaperLib.Optimization.Control.AffineLQR.Riccati
public import PaperLib.Optimization.Control.InfiniteHorizonBellman
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Finite-Horizon Regularized OCP and Iterative Linear Quadratic Regulator (iLQR)

Formalization of Section 3 (`\label{sec:methodology}`, Methodology) of
Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman Sharma, and Suman Chakravorty,
*Optimal Control with Lyapunov Stability Guarantees for Space Applications* (`arXiv:2510.08854`),
verified under standard Lean axioms:

1. **Finite-Horizon Regularized Optimal Control Problem**:
   `fhocpRegularizedCost` and `fhocpRegularizedValue` for fixed transfer horizon `T` with
   terminal quadratic LQR value regularization `W`, together with bridge identities and upper bounds
   relating `fhocpRegularizedCost` to the free-final-time first-hitting objective
   `Dynamics.hittingCost` and `Dynamics.hittingLevelValue` on sublevel sets
   `Dynamics.hittingLevelSet W M`.
2. **iLQR Forward Pass**: `ilqrForwardControlStep`, `ilqrForwardRollout`, and
   `ilqrForwardControlSeq` implementing line-search-damped feedforward/feedback trajectory rollouts,
   with zero-step nominal-trajectory invariance `ilqrForwardRollout_zero_step`.
3. **iLQR Backward Pass**: exact state-control value partials (`ilqrQx`, `ilqrQu`, `ilqrQxx`,
   `ilqrQux`, `ilqrQuu`), feedforward and feedback gains (`ilqrFeedforwardGain`,
   `ilqrFeedbackGain`), backward cost-to-go gradient and Hessian updates (`ilqrVx`, `ilqrVxx`,
   `ilqrLinearQuadraticBackwardHessian`), Schur-complement simplifications (`ilqrVx_eq_schur`,
   `ilqrVxx_eq_schur`), global completion-of-squares minimization of the neighboring quadratic
   $Q$-model (`ilqr_quadratic_model_minimizer`), and exact reduction to the discrete-time Riccati
   recursion and Kalman-LQR feedback gain on linear-quadratic problems
   (`ilqr_linear_quadratic_matches_riccati`).
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2510_08854

/-! ### 1. Finite-Horizon Regularized Optimal Control Problem -/

section FiniteHorizonOCP
variable {n m : Type*}

/-- Finite-horizon regularized objective $J_T(\mathbf{x}, \{\mathbf{u}_t\}) =
\sum_{t=0}^{T-1} c(\mathbf{x}_t, \mathbf{u}_t) + W(\mathbf{x}_T)$ along the nonlinear rollout
$\mathbf{x}_{t+1} = f(\mathbf{x}_t, \mathbf{u}_t)$. -/
def fhocpRegularizedCost (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (T : ℕ)
    (x : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, c (Dynamics.autonomousRollout f x u t) (u t)) +
    W (Dynamics.autonomousRollout f x u T)

/-- Definitional characterization of `fhocpRegularizedCost`. -/
theorem fhocpRegularizedCost_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (T : ℕ)
    (x : n → ℝ) (u : ℕ → m → ℝ) :
    fhocpRegularizedCost f c W T x u =
      (∑ t ∈ Finset.range T, c (Dynamics.autonomousRollout f x u t) (u t)) +
        W (Dynamics.autonomousRollout f x u T) := rfl

/-- Pointwise evaluation of `fhocpRegularizedCost`. -/
@[simp, grind =]
lemma fhocpRegularizedCost_apply (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (T : ℕ)
    (x : n → ℝ) (u : ℕ → m → ℝ) :
    fhocpRegularizedCost f c W T x u =
      (∑ t ∈ Finset.range T, c (Dynamics.autonomousRollout f x u t) (u t)) +
        W (Dynamics.autonomousRollout f x u T) := rfl

/-- At horizon `T = 0`, `fhocpRegularizedCost` equals the terminal cost `W x`. -/
theorem fhocpRegularizedCost_zero (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (x : n → ℝ) (u : ℕ → m → ℝ) :
    fhocpRegularizedCost f c W 0 x u = W x := by
  simp

/-- Optimal fixed-horizon regularized value $J^T_\infty(\mathbf{x}) =
\inf_{\{\mathbf{u}_t\}} J_T(\mathbf{x}, \{\mathbf{u}_t\})$. -/
noncomputable def fhocpRegularizedValue (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (T : ℕ) (x : n → ℝ) : ℝ :=
  ⨅ u : ℕ → m → ℝ, fhocpRegularizedCost f c W T x u

/-- Definitional characterization of `fhocpRegularizedValue`. -/
theorem fhocpRegularizedValue_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (T : ℕ) (x : n → ℝ) :
    fhocpRegularizedValue f c W T x =
      ⨅ u : ℕ → m → ℝ, fhocpRegularizedCost f c W T x u := rfl

/-- When stage cost `c` and terminal cost `W` are nonnegative, `fhocpRegularizedCost` is bounded
below by `0` and `fhocpRegularizedValue` is at most the regularized cost of any control sequence. -/
theorem fhocpRegularizedValue_le_cost {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} {W : (n → ℝ) → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) (hW : ∀ z, 0 ≤ W z) (T : ℕ) (x : n → ℝ) (u : ℕ → m → ℝ) :
    fhocpRegularizedValue f c W T x ≤ fhocpRegularizedCost f c W T x u := by
  rw [fhocpRegularizedValue_def]
  refine ciInf_le ⟨0, ?_⟩ u
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [fhocpRegularizedCost_def]
  exact add_nonneg (Finset.sum_nonneg fun t _ ↦ hc _ _) (hW _)

/-- Whenever the terminal state at horizon `T` lies in the sublevel set
`Dynamics.hittingLevelSet W M`, the regularized hitting cost `Dynamics.hittingCost` equals
`fhocpRegularizedCost` plus the terminal sublevel gap `M - W (x_T)`. -/
theorem hittingCost_eq_fhocpRegularizedCost_add_sub_of_mem
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {T : ℕ} {u : ℕ → m → ℝ}
    (hxT : Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M) :
    Dynamics.hittingCost f c W M x T u =
      fhocpRegularizedCost f c W T x u +
        (M - W (Dynamics.autonomousRollout f x u T)) := by
  rw [Dynamics.hittingCost_def, fhocpRegularizedCost_def,
    max_eq_right (Dynamics.mem_hittingLevelSet_iff.mp hxT)]
  ring

/-- When the terminal state at horizon `T` hits the sublevel boundary `W (x_T) = M` exactly,
`Dynamics.hittingCost` coincides identically with `fhocpRegularizedCost`. -/
theorem hittingCost_eq_fhocpRegularizedCost_of_eq
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {T : ℕ} {u : ℕ → m → ℝ}
    (hW : W (Dynamics.autonomousRollout f x u T) = M) :
    Dynamics.hittingCost f c W M x T u = fhocpRegularizedCost f c W T x u := by
  have hxT : Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M :=
    Dynamics.mem_hittingLevelSet_iff.mpr hW.le
  rw [hittingCost_eq_fhocpRegularizedCost_add_sub_of_mem hxT, hW, sub_self, add_zero]

/-- For any control sequence `u` reaching `Dynamics.hittingLevelSet W M` at step `T` with
nonnegative stage cost `c`, the free-final-time optimal hitting value
`Dynamics.hittingLevelValue` is bounded above by `fhocpRegularizedCost + (M - W (x_T))`. -/
theorem hittingLevelValue_le_fhocpRegularizedCost_add_sub_of_mem
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {T : ℕ} {u : ℕ → m → ℝ}
    (hxT : Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M) :
    Dynamics.hittingLevelValue f c W M x ≤
      fhocpRegularizedCost f c W T x u +
        (M - W (Dynamics.autonomousRollout f x u T)) := by
  rw [← hittingCost_eq_fhocpRegularizedCost_add_sub_of_mem hxT, Dynamics.hittingLevelValue_def]
  exact csInf_le (Dynamics.bddBelow_image_hittingCost hc W M x) ⟨(T, u), hxT, rfl⟩

/-- When `c` is nonnegative and `W (x_T) ≥ 0` on a feasible terminal state
`x_T ∈ Dynamics.hittingLevelSet W M`, `Dynamics.hittingLevelValue` is bounded above by
`fhocpRegularizedCost f c W T x u + M`. -/
theorem hittingLevelValue_le_fhocpRegularizedCost_add_of_mem
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {T : ℕ} {u : ℕ → m → ℝ}
    (hxT : Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    (hWT : 0 ≤ W (Dynamics.autonomousRollout f x u T)) :
    Dynamics.hittingLevelValue f c W M x ≤ fhocpRegularizedCost f c W T x u + M := by
  linarith [hittingLevelValue_le_fhocpRegularizedCost_add_sub_of_mem hc hxT]

end FiniteHorizonOCP

/-! ### 2. iLQR Forward Pass -/

section ILQRForwardPass
variable {n m : Type*} [Fintype n]

/-- Single-step iLQR forward-pass control update
$\mathbf{u}^{k+1}_t = \mathbf{u}^k_t + \alpha k_t + K_t (\mathbf{x}^{k+1}_t - \mathbf{x}^k_t)$
given nominal trajectory $(\mathbf{x}^k, \mathbf{u}^k)$, feedforward/feedback gains $(k, K)$,
line-search step size $\alpha \in \mathbb{R}$, and current updated state $\mathbf{x}^{k+1}_t$. -/
def ilqrForwardControlStep (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (k_ff : ℕ → m → ℝ) (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ)
    (x_new : n → ℝ) (t : ℕ) : m → ℝ :=
  u_nom t + alpha • k_ff t + K_fb t *ᵥ (x_new - x_nom t)

/-- Definitional characterization of `ilqrForwardControlStep`. -/
theorem ilqrForwardControlStep_def (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (k_ff : ℕ → m → ℝ) (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ)
    (x_new : n → ℝ) (t : ℕ) :
    ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha x_new t =
      u_nom t + alpha • k_ff t + K_fb t *ᵥ (x_new - x_nom t) := rfl

/-- Pointwise evaluation of `ilqrForwardControlStep`. -/
@[simp, grind =]
lemma ilqrForwardControlStep_apply (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (k_ff : ℕ → m → ℝ) (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ)
    (x_new : n → ℝ) (t : ℕ) :
    ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha x_new t =
      u_nom t + alpha • k_ff t + K_fb t *ᵥ (x_new - x_nom t) := rfl

/-- Recursive iLQR forward-pass state trajectory $\mathbf{x}^{k+1}_t$ initialized at
$\mathbf{x}^{k+1}_0 = \mathbf{x}_0$ and propagated under the nonlinear dynamics
$\mathbf{x}^{k+1}_{t+1} = f(\mathbf{x}^{k+1}_t, \mathbf{u}^{k+1}_t)$. -/
def ilqrForwardRollout (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
      let xt := ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t
      f xt (ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha xt t)

/-- Structural recursion characterization of `ilqrForwardRollout`. -/
theorem ilqrForwardRollout_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) :
    ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha =
      Nat.rec x₀ (fun t xt ↦
        f xt (ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha xt t)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change f (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t)
      (ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha
        (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t) t) = _
    rw [ih]

/-- At initial time `t = 0`, `ilqrForwardRollout` equals `x₀`. -/
@[simp, grind =]
lemma ilqrForwardRollout_zero (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) :
    ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha 0 = x₀ := rfl

/-- One-step transition identity for `ilqrForwardRollout` at step `t + 1`. -/
@[simp, grind =]
lemma ilqrForwardRollout_succ (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) (t : ℕ) :
    ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha (t + 1) =
      f (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t)
        (ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha
          (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t) t) := rfl

/-- Open-loop control sequence $\mathbf{u}^{k+1}_t$ produced by the iLQR forward pass. -/
def ilqrForwardControlSeq (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) (t : ℕ) : m → ℝ :=
  ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha
    (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t) t

/-- Definitional characterization of `ilqrForwardControlSeq`. -/
theorem ilqrForwardControlSeq_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) (t : ℕ) :
    ilqrForwardControlSeq f x₀ u_nom x_nom k_ff K_fb alpha t =
      ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha
        (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t) t := rfl

/-- Pointwise evaluation of `ilqrForwardControlSeq`. -/
@[simp, grind =]
lemma ilqrForwardControlSeq_apply (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) (t : ℕ) :
    ilqrForwardControlSeq f x₀ u_nom x_nom k_ff K_fb alpha t =
      ilqrForwardControlStep u_nom x_nom k_ff K_fb alpha
        (ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t) t := rfl

/-- The forward-pass rollout `ilqrForwardRollout` coincides at every step `t` with
`Dynamics.autonomousRollout` under `ilqrForwardControlSeq`. -/
theorem ilqrForwardRollout_eq_autonomousRollout (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (x₀ : n → ℝ) (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ) (k_ff : ℕ → m → ℝ)
    (K_fb : ℕ → Matrix m n ℝ) (alpha : ℝ) (t : ℕ) :
    ilqrForwardRollout f x₀ u_nom x_nom k_ff K_fb alpha t =
      Dynamics.autonomousRollout f x₀
        (ilqrForwardControlSeq f x₀ u_nom x_nom k_ff K_fb alpha) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ilqrForwardRollout_succ, Dynamics.autonomousRollout_succ,
      ilqrForwardControlSeq_apply, ih]

/-- **Zero line-search step invariance**: when $\alpha = 0$ and $\mathbf{x}^k$ is the rollout
of $\mathbf{u}^k$ from $\mathbf{x}_0$, the iLQR forward pass reproduces the nominal state
trajectory $\mathbf{x}^k_t$ and nominal control sequence $\mathbf{u}^k_t$ identically. -/
theorem ilqrForwardRollout_zero_step (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u_nom : ℕ → m → ℝ) (k_ff : ℕ → m → ℝ) (K_fb : ℕ → Matrix m n ℝ) (t : ℕ) :
    ilqrForwardRollout f x₀ u_nom (Dynamics.autonomousRollout f x₀ u_nom) k_ff K_fb 0 t =
        Dynamics.autonomousRollout f x₀ u_nom t ∧
      ilqrForwardControlStep u_nom (Dynamics.autonomousRollout f x₀ u_nom) k_ff K_fb 0
        (ilqrForwardRollout f x₀ u_nom (Dynamics.autonomousRollout f x₀ u_nom) k_ff K_fb 0 t) t =
        u_nom t := by
  have hx : ∀ s : ℕ,
      ilqrForwardRollout f x₀ u_nom (Dynamics.autonomousRollout f x₀ u_nom) k_ff K_fb 0 s =
        Dynamics.autonomousRollout f x₀ u_nom s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [ilqrForwardRollout_succ, ih, ilqrForwardControlStep_apply, zero_smul, add_zero,
        sub_self, mulVec_zero, add_zero, Dynamics.autonomousRollout_succ]
  refine ⟨hx t, ?_⟩
  rw [hx t, ilqrForwardControlStep_apply, zero_smul, add_zero, sub_self, mulVec_zero, add_zero]

end ILQRForwardPass

/-! ### 3. iLQR Backward Pass, Quadratic Model Minimization, and LQR Equivalence -/

section PrivateHelpers
private lemma symm_dotProduct_comm {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hsymm : S.IsSymm) (x y : m → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hsymm.eq, dotProduct_comm]

private lemma symm_quad_add {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hsymm : S.IsSymm) (x y : m → ℝ) :
    (x + y) ⬝ᵥ (S *ᵥ (x + y)) =
      x ⬝ᵥ (S *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ y)) + y ⬝ᵥ (S *ᵥ y) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    symm_dotProduct_comm hsymm y x]
  ring

private lemma mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (K : Matrix m n ℝ) (δx : n → ℝ) (v : m → ℝ) :
    (K *ᵥ δx) ⬝ᵥ v = (Kᵀ *ᵥ v) ⬝ᵥ δx := by
  rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_vecMul_eq {n m : Type*} [Fintype n] [Fintype m]
    (v : m → ℝ) (M : Matrix m n ℝ) (w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma inv_two_smul {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℝ}
    (hdet : IsUnit S.det) : ((2 : ℝ) • S)⁻¹ = (2 : ℝ)⁻¹ • S⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
    Matrix.nonsing_inv_mul S hdet]
end PrivateHelpers

section ILQRBackwardPass
variable {n m : Type*}

/-- State gradient of the neighboring state-control value function
$Q_{\mathbf{x}_t} = l_{\mathbf{x}_t} + f_{\mathbf{x}_t}^\top J_{\mathbf{x}_{t+1}}$. -/
def ilqrQx [Fintype n] (l_x : n → ℝ) (f_x : Matrix n n ℝ) (J_x : n → ℝ) : n → ℝ :=
  l_x + f_xᵀ *ᵥ J_x

/-- Definitional formula for `ilqrQx`. -/
theorem ilqrQx_def [Fintype n] (l_x : n → ℝ) (f_x : Matrix n n ℝ) (J_x : n → ℝ) :
    ilqrQx l_x f_x J_x = l_x + f_xᵀ *ᵥ J_x := rfl

/-- Pointwise evaluation of `ilqrQx`. -/
@[simp, grind =]
lemma ilqrQx_apply [Fintype n] (l_x : n → ℝ) (f_x : Matrix n n ℝ) (J_x : n → ℝ) :
    ilqrQx l_x f_x J_x = l_x + f_xᵀ *ᵥ J_x := rfl

/-- Control gradient of the neighboring state-control value function
$Q_{\mathbf{u}_t} = R \mathbf{u}_t + f_{\mathbf{u}_t}^\top J_{\mathbf{x}_{t+1}}$. -/
def ilqrQu [Fintype n] [Fintype m] (R : Matrix m m ℝ) (u : m → ℝ) (f_u : Matrix n m ℝ)
    (J_x : n → ℝ) : m → ℝ :=
  R *ᵥ u + f_uᵀ *ᵥ J_x

/-- Definitional formula for `ilqrQu`. -/
theorem ilqrQu_def [Fintype n] [Fintype m] (R : Matrix m m ℝ) (u : m → ℝ) (f_u : Matrix n m ℝ)
    (J_x : n → ℝ) :
    ilqrQu R u f_u J_x = R *ᵥ u + f_uᵀ *ᵥ J_x := rfl

/-- Pointwise evaluation of `ilqrQu`. -/
@[simp, grind =]
lemma ilqrQu_apply [Fintype n] [Fintype m] (R : Matrix m m ℝ) (u : m → ℝ) (f_u : Matrix n m ℝ)
    (J_x : n → ℝ) :
    ilqrQu R u f_u J_x = R *ᵥ u + f_uᵀ *ᵥ J_x := rfl

/-- State-state Hessian of the neighboring state-control value function
$Q_{\mathbf{x}_t \mathbf{x}_t} =
l_{\mathbf{x}_t \mathbf{x}_t} + f_{\mathbf{x}_t}^\top J_{\mathbf{x}_{t+1} \mathbf{x}_{t+1}}
f_{\mathbf{x}_t}$. -/
def ilqrQxx [Fintype n] (l_xx : Matrix n n ℝ) (f_x : Matrix n n ℝ) (J_xx : Matrix n n ℝ) :
    Matrix n n ℝ :=
  l_xx + f_xᵀ * J_xx * f_x

/-- Definitional formula for `ilqrQxx`. -/
theorem ilqrQxx_def [Fintype n] (l_xx : Matrix n n ℝ) (f_x : Matrix n n ℝ) (J_xx : Matrix n n ℝ) :
    ilqrQxx l_xx f_x J_xx = l_xx + f_xᵀ * J_xx * f_x := rfl

/-- Entrywise evaluation of `ilqrQxx`. -/
@[simp, grind =]
lemma ilqrQxx_apply [Fintype n] (l_xx : Matrix n n ℝ) (f_x : Matrix n n ℝ) (J_xx : Matrix n n ℝ)
    (i j : n) :
    ilqrQxx l_xx f_x J_xx i j = (l_xx + f_xᵀ * J_xx * f_x) i j := rfl

/-- Control-state cross-Hessian of the neighboring state-control value function
$Q_{\mathbf{u}_t \mathbf{x}_t} =
f_{\mathbf{u}_t}^\top J_{\mathbf{x}_{t+1} \mathbf{x}_{t+1}} f_{\mathbf{x}_t}$. -/
def ilqrQux [Fintype n] (f_u : Matrix n m ℝ) (J_xx : Matrix n n ℝ) (f_x : Matrix n n ℝ) :
    Matrix m n ℝ :=
  f_uᵀ * J_xx * f_x

/-- Definitional formula for `ilqrQux`. -/
theorem ilqrQux_def [Fintype n] (f_u : Matrix n m ℝ) (J_xx : Matrix n n ℝ) (f_x : Matrix n n ℝ) :
    ilqrQux f_u J_xx f_x = f_uᵀ * J_xx * f_x := rfl

/-- Entrywise evaluation of `ilqrQux`. -/
@[simp, grind =]
lemma ilqrQux_apply [Fintype n] (f_u : Matrix n m ℝ) (J_xx : Matrix n n ℝ) (f_x : Matrix n n ℝ)
    (i : m) (j : n) :
    ilqrQux f_u J_xx f_x i j = (f_uᵀ * J_xx * f_x) i j := rfl

/-- Control-control Hessian of the neighboring state-control value function
$Q_{\mathbf{u}_t \mathbf{u}_t} =
R + f_{\mathbf{u}_t}^\top J_{\mathbf{x}_{t+1} \mathbf{x}_{t+1}} f_{\mathbf{u}_t}$. -/
def ilqrQuu [Fintype n] (R : Matrix m m ℝ) (f_u : Matrix n m ℝ) (J_xx : Matrix n n ℝ) :
    Matrix m m ℝ :=
  R + f_uᵀ * J_xx * f_u

/-- Definitional formula for `ilqrQuu`. -/
theorem ilqrQuu_def [Fintype n] (R : Matrix m m ℝ) (f_u : Matrix n m ℝ) (J_xx : Matrix n n ℝ) :
    ilqrQuu R f_u J_xx = R + f_uᵀ * J_xx * f_u := rfl

/-- Entrywise evaluation of `ilqrQuu`. -/
@[simp, grind =]
lemma ilqrQuu_apply [Fintype n] (R : Matrix m m ℝ) (f_u : Matrix n m ℝ) (J_xx : Matrix n n ℝ)
    (i j : m) :
    ilqrQuu R f_u J_xx i j = (R + f_uᵀ * J_xx * f_u) i j := rfl

/-- iLQR feedforward gain vector $k_t = -Q_{\mathbf{u}_t \mathbf{u}_t}^{-1} Q_{\mathbf{u}_t}$. -/
noncomputable def ilqrFeedforwardGain [Fintype m] [DecidableEq m] (Q_uu : Matrix m m ℝ)
    (Q_u : m → ℝ) : m → ℝ :=
  -(Q_uu⁻¹ *ᵥ Q_u)

/-- Definitional formula for `ilqrFeedforwardGain`. -/
theorem ilqrFeedforwardGain_def [Fintype m] [DecidableEq m] (Q_uu : Matrix m m ℝ) (Q_u : m → ℝ) :
    ilqrFeedforwardGain Q_uu Q_u = -(Q_uu⁻¹ *ᵥ Q_u) := rfl

/-- Pointwise evaluation of `ilqrFeedforwardGain`. -/
@[simp, grind =]
lemma ilqrFeedforwardGain_apply [Fintype m] [DecidableEq m] (Q_uu : Matrix m m ℝ) (Q_u : m → ℝ) :
    ilqrFeedforwardGain Q_uu Q_u = -(Q_uu⁻¹ *ᵥ Q_u) := rfl

/-- iLQR feedback gain matrix
$K_t = -Q_{\mathbf{u}_t \mathbf{u}_t}^{-1} Q_{\mathbf{u}_t \mathbf{x}_t}$. -/
noncomputable def ilqrFeedbackGain [Fintype m] [DecidableEq m] (Q_uu : Matrix m m ℝ)
    (Q_ux : Matrix m n ℝ) : Matrix m n ℝ :=
  -(Q_uu⁻¹ * Q_ux)

/-- Definitional formula for `ilqrFeedbackGain`. -/
theorem ilqrFeedbackGain_def [Fintype m] [DecidableEq m] (Q_uu : Matrix m m ℝ)
    (Q_ux : Matrix m n ℝ) :
    ilqrFeedbackGain Q_uu Q_ux = -(Q_uu⁻¹ * Q_ux) := rfl

/-- Entrywise evaluation of `ilqrFeedbackGain`. -/
@[simp, grind =]
lemma ilqrFeedbackGain_apply [Fintype m] [DecidableEq m] (Q_uu : Matrix m m ℝ)
    (Q_ux : Matrix m n ℝ) (i : m) (j : n) :
    ilqrFeedbackGain Q_uu Q_ux i j = (-(Q_uu⁻¹ * Q_ux)) i j := rfl

/-- Backward cost-to-go gradient update
$J_{\mathbf{x}_t} = Q_{\mathbf{x}_t} + K_t^\top Q_{\mathbf{u}_t \mathbf{u}_t} k_t +
K_t^\top Q_{\mathbf{u}_t} + Q_{\mathbf{u}_t \mathbf{x}_t}^\top k_t$. -/
def ilqrVx [Fintype m] (Q_x : n → ℝ) (Q_u : m → ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (k : m → ℝ) (K : Matrix m n ℝ) : n → ℝ :=
  Q_x + Kᵀ *ᵥ (Q_uu *ᵥ k) + Kᵀ *ᵥ Q_u + Q_uxᵀ *ᵥ k

/-- Definitional formula for `ilqrVx`. -/
theorem ilqrVx_def [Fintype m] (Q_x : n → ℝ) (Q_u : m → ℝ) (Q_ux : Matrix m n ℝ)
    (Q_uu : Matrix m m ℝ) (k : m → ℝ) (K : Matrix m n ℝ) :
    ilqrVx Q_x Q_u Q_ux Q_uu k K =
      Q_x + Kᵀ *ᵥ (Q_uu *ᵥ k) + Kᵀ *ᵥ Q_u + Q_uxᵀ *ᵥ k := rfl

/-- Pointwise evaluation of `ilqrVx`. -/
@[simp, grind =]
lemma ilqrVx_apply [Fintype m] (Q_x : n → ℝ) (Q_u : m → ℝ) (Q_ux : Matrix m n ℝ)
    (Q_uu : Matrix m m ℝ) (k : m → ℝ) (K : Matrix m n ℝ) :
    ilqrVx Q_x Q_u Q_ux Q_uu k K =
      Q_x + Kᵀ *ᵥ (Q_uu *ᵥ k) + Kᵀ *ᵥ Q_u + Q_uxᵀ *ᵥ k := rfl

/-- Backward cost-to-go Hessian update
$J_{\mathbf{x}_t \mathbf{x}_t} = Q_{\mathbf{x}_t \mathbf{x}_t} +
K_t^\top Q_{\mathbf{u}_t \mathbf{u}_t} K_t + K_t^\top Q_{\mathbf{u}_t \mathbf{x}_t} +
Q_{\mathbf{u}_t \mathbf{x}_t}^\top K_t$. -/
def ilqrVxx [Fintype m] (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (K : Matrix m n ℝ) : Matrix n n ℝ :=
  Q_xx + Kᵀ * Q_uu * K + Kᵀ * Q_ux + Q_uxᵀ * K

/-- Definitional formula for `ilqrVxx`. -/
theorem ilqrVxx_def [Fintype m] (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (K : Matrix m n ℝ) :
    ilqrVxx Q_xx Q_ux Q_uu K = Q_xx + Kᵀ * Q_uu * K + Kᵀ * Q_ux + Q_uxᵀ * K := rfl

/-- Entrywise evaluation of `ilqrVxx`. -/
@[simp, grind =]
lemma ilqrVxx_apply [Fintype m] (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (K : Matrix m n ℝ) (i j : n) :
    ilqrVxx Q_xx Q_ux Q_uu K i j =
      (Q_xx + Kᵀ * Q_uu * K + Kᵀ * Q_ux + Q_uxᵀ * K) i j := rfl

/-- Local second-order expansion of the neighboring state-control value function
$Q(\delta\mathbf{x}_t, \delta\mathbf{u}_t) =
\frac{1}{2}\delta\mathbf{x}^\top Q_{\mathbf{x}\mathbf{x}} \delta\mathbf{x} +
\delta\mathbf{u}^\top Q_{\mathbf{u}\mathbf{x}} \delta\mathbf{x} +
\frac{1}{2}\delta\mathbf{u}^\top Q_{\mathbf{u}\mathbf{u}} \delta\mathbf{u} +
Q_{\mathbf{x}}^\top \delta\mathbf{x} + Q_{\mathbf{u}}^\top \delta\mathbf{u}$. -/
noncomputable def ilqrQuadraticModel [Fintype n] [Fintype m] (Q_x : n → ℝ) (Q_u : m → ℝ)
    (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (δx : n → ℝ) (δu : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (δx ⬝ᵥ (Q_xx *ᵥ δx)) + δu ⬝ᵥ (Q_ux *ᵥ δx) +
    (1 / 2 : ℝ) * (δu ⬝ᵥ (Q_uu *ᵥ δu)) + Q_x ⬝ᵥ δx + Q_u ⬝ᵥ δu

/-- Definitional formula for `ilqrQuadraticModel`. -/
theorem ilqrQuadraticModel_def [Fintype n] [Fintype m] (Q_x : n → ℝ) (Q_u : m → ℝ)
    (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (δx : n → ℝ) (δu : m → ℝ) :
    ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu =
      (1 / 2 : ℝ) * (δx ⬝ᵥ (Q_xx *ᵥ δx)) + δu ⬝ᵥ (Q_ux *ᵥ δx) +
        (1 / 2 : ℝ) * (δu ⬝ᵥ (Q_uu *ᵥ δu)) + Q_x ⬝ᵥ δx + Q_u ⬝ᵥ δu := rfl

/-- Pointwise evaluation of `ilqrQuadraticModel`. -/
@[simp, grind =]
lemma ilqrQuadraticModel_apply [Fintype n] [Fintype m] (Q_x : n → ℝ) (Q_u : m → ℝ)
    (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ) (Q_uu : Matrix m m ℝ)
    (δx : n → ℝ) (δu : m → ℝ) :
    ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu =
      (1 / 2 : ℝ) * (δx ⬝ᵥ (Q_xx *ᵥ δx)) + δu ⬝ᵥ (Q_ux *ᵥ δx) +
        (1 / 2 : ℝ) * (δu ⬝ᵥ (Q_uu *ᵥ δu)) + Q_x ⬝ᵥ δx + Q_u ⬝ᵥ δu := rfl

/-- **Schur-complement simplification of the backward gradient update**: whenever $Q_{uu}$ is
invertible, `ilqrVx` with $k_t = -Q_{uu}^{-1} Q_u$ simplifies to
$Q_x - Q_{ux}^\top Q_{uu}^{-1} Q_u$. -/
theorem ilqrVx_eq_schur [Fintype m] [DecidableEq m] (Q_x : n → ℝ) (Q_u : m → ℝ)
    (Q_ux : Matrix m n ℝ) {Q_uu : Matrix m m ℝ} (hQuu : IsUnit Q_uu) :
    ilqrVx Q_x Q_u Q_ux Q_uu (ilqrFeedforwardGain Q_uu Q_u)
        (ilqrFeedbackGain Q_uu Q_ux) =
      Q_x - Q_uxᵀ *ᵥ (Q_uu⁻¹ *ᵥ Q_u) := by
  have hdet : IsUnit Q_uu.det := (isUnit_iff_isUnit_det _).mp hQuu
  have hQuu_k : Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u = -Q_u := by
    rw [ilqrFeedforwardGain_def, mulVec_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [ilqrVx_def, hQuu_k, mulVec_neg,
    neg_add_cancel_right Q_x ((ilqrFeedbackGain Q_uu Q_ux)ᵀ *ᵥ Q_u),
    ilqrFeedforwardGain_def, mulVec_neg, ← sub_eq_add_neg]

/-- **Schur-complement simplification of the backward Hessian update**: whenever $Q_{uu}$ is
invertible, `ilqrVxx` with $K_t = -Q_{uu}^{-1} Q_{ux}$ simplifies to
$Q_{xx} - Q_{ux}^\top Q_{uu}^{-1} Q_{ux}$. -/
theorem ilqrVxx_eq_schur [Fintype m] [DecidableEq m] (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ)
    {Q_uu : Matrix m m ℝ} (hQuu : IsUnit Q_uu) :
    ilqrVxx Q_xx Q_ux Q_uu (ilqrFeedbackGain Q_uu Q_ux) =
      Q_xx - Q_uxᵀ * Q_uu⁻¹ * Q_ux := by
  have hdet : IsUnit Q_uu.det := (isUnit_iff_isUnit_det _).mp hQuu
  have hQuu_K : Q_uu * ilqrFeedbackGain Q_uu Q_ux = -Q_ux := by
    rw [ilqrFeedbackGain_def, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [ilqrVxx_def, Matrix.mul_assoc, hQuu_K, Matrix.mul_neg,
    neg_add_cancel_right Q_xx ((ilqrFeedbackGain Q_uu Q_ux)ᵀ * Q_ux),
    ilqrFeedbackGain_def, Matrix.mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg]

/-- **Exact completion of squares for the neighboring quadratic $Q$-model**: when
$Q_{uu} \succ 0$, for every $(\delta\mathbf{x}, \delta\mathbf{u})$,
$Q(\delta\mathbf{x}, \delta\mathbf{u})$ decomposes into the updated value quadratic form
$\frac{1}{2}\delta\mathbf{x}^\top J_{\mathbf{x}\mathbf{x}} \delta\mathbf{x} +
J_{\mathbf{x}}^\top \delta\mathbf{x} - \frac{1}{2} Q_{\mathbf{u}}^\top Q_{\mathbf{u}\mathbf{u}}^{-1}
Q_{\mathbf{u}}$ plus $\frac{1}{2}(\delta\mathbf{u} - \delta\mathbf{u}^\star)^\top
Q_{\mathbf{u}\mathbf{u}} (\delta\mathbf{u} - \delta\mathbf{u}^\star)$, where
$\delta\mathbf{u}^\star = k_t + K_t \delta\mathbf{x}$. -/
theorem ilqrQuadraticModel_eq_completion [Fintype n] [Fintype m] [DecidableEq m]
    (Q_x : n → ℝ) (Q_u : m → ℝ) (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ)
    {Q_uu : Matrix m m ℝ} (hQuu : Q_uu.PosDef) (δx : n → ℝ) (δu : m → ℝ) :
    let k := ilqrFeedforwardGain Q_uu Q_u
    let K := ilqrFeedbackGain Q_uu Q_ux
    let δu_star := k + K *ᵥ δx
    ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu =
      (1 / 2 : ℝ) * (δx ⬝ᵥ (ilqrVxx Q_xx Q_ux Q_uu K *ᵥ δx)) +
        ilqrVx Q_x Q_u Q_ux Q_uu k K ⬝ᵥ δx -
        (1 / 2 : ℝ) * (Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u)) +
        (1 / 2 : ℝ) * ((δu - δu_star) ⬝ᵥ (Q_uu *ᵥ (δu - δu_star))) := by
  intro k K δu_star
  have hsymm : Q_uu.IsSymm := hQuu.isHermitian.isSymm
  have hdet : IsUnit Q_uu.det := (isUnit_iff_isUnit_det _).mp hQuu.isUnit
  have hQuu_k : Q_uu *ᵥ k = -Q_u := by
    dsimp only [k]; rw [ilqrFeedforwardGain_def, mulVec_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hQuu_K : Q_uu * K = -Q_ux := by
    dsimp only [K]; rw [ilqrFeedbackGain_def, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hQuu_star : Q_uu *ᵥ δu_star = -Q_u - Q_ux *ᵥ δx := by
    dsimp only [δu_star]; rw [mulVec_add, hQuu_k, mulVec_mulVec, hQuu_K, neg_mulVec,
      sub_eq_add_neg]
  have hsplit : δu = δu_star + (δu - δu_star) := (add_sub_cancel δu_star δu).symm
  have hquad_u : δu ⬝ᵥ (Q_uu *ᵥ δu) =
      δu_star ⬝ᵥ (Q_uu *ᵥ δu_star) + 2 * (δu_star ⬝ᵥ (Q_uu *ᵥ (δu - δu_star))) +
        (δu - δu_star) ⬝ᵥ (Q_uu *ᵥ (δu - δu_star)) := by
    conv_lhs => rw [hsplit]
    exact symm_quad_add hsymm δu_star (δu - δu_star)
  have hquad_star : δu_star ⬝ᵥ (Q_uu *ᵥ δu_star) =
      k ⬝ᵥ (Q_uu *ᵥ k) + 2 * (k ⬝ᵥ (Q_uu *ᵥ (K *ᵥ δx))) +
        (K *ᵥ δx) ⬝ᵥ (Q_uu *ᵥ (K *ᵥ δx)) :=
    symm_quad_add hsymm k (K *ᵥ δx)
  have hcross_w : δu_star ⬝ᵥ (Q_uu *ᵥ (δu - δu_star)) =
      (δu - δu_star) ⬝ᵥ (-Q_u - Q_ux *ᵥ δx) := by
    rw [symm_dotProduct_comm hsymm, hQuu_star]
  have hcross_kK : k ⬝ᵥ (Q_uu *ᵥ (K *ᵥ δx)) = (Kᵀ *ᵥ (Q_uu *ᵥ k)) ⬝ᵥ δx := by
    rw [symm_dotProduct_comm hsymm, mulVec_dotProduct]
  have hKK : (K *ᵥ δx) ⬝ᵥ (Q_uu *ᵥ (K *ᵥ δx)) = δx ⬝ᵥ ((Kᵀ * Q_uu * K) *ᵥ δx) :=
    (dotProduct_transpose_mul_mul_mulVec K Q_uu δx).symm
  have hQu_star : Q_u ⬝ᵥ δu_star = -(Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u)) + (Kᵀ *ᵥ Q_u) ⬝ᵥ δx := by
    dsimp only [δu_star, k]
    rw [dotProduct_add, ilqrFeedforwardGain_def, dotProduct_neg,
      dotProduct_vecMul_eq Q_u K δx]
  have hQux_star : δu_star ⬝ᵥ (Q_ux *ᵥ δx) =
      (Q_uxᵀ *ᵥ k) ⬝ᵥ δx + δx ⬝ᵥ ((Kᵀ * Q_ux) *ᵥ δx) := by
    dsimp only [δu_star]
    rw [add_dotProduct, dotProduct_vecMul_eq k Q_ux δx]
    congr 1
    rw [mulVec_dotProduct, mulVec_mulVec, dotProduct_comm]
  have hQux_symm : δx ⬝ᵥ ((Kᵀ * Q_ux) *ᵥ δx) = δx ⬝ᵥ ((Q_uxᵀ * K) *ᵥ δx) := by
    have htr : (Kᵀ * Q_ux)ᵀ = Q_uxᵀ * K := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← htr, dotProduct_vecMul_eq, dotProduct_comm]
  have hlin_u : Q_u ⬝ᵥ δu = Q_u ⬝ᵥ δu_star + (δu - δu_star) ⬝ᵥ Q_u := by
    conv_lhs => rw [hsplit]
    rw [dotProduct_add, dotProduct_comm Q_u (δu - δu_star)]
  have hcross_ux : δu ⬝ᵥ (Q_ux *ᵥ δx) =
      δu_star ⬝ᵥ (Q_ux *ᵥ δx) + (δu - δu_star) ⬝ᵥ (Q_ux *ᵥ δx) := by
    conv_lhs => rw [hsplit]
    rw [add_dotProduct]
  have hkk_val : k ⬝ᵥ (Q_uu *ᵥ k) = Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u) := by
    rw [hQuu_k]; dsimp only [k]
    rw [ilqrFeedforwardGain_def, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
  rw [ilqrQuadraticModel_def, hquad_u, hquad_star, hcross_w, hcross_kK, hKK, hlin_u,
    hQu_star, hcross_ux, hQux_star, hkk_val, ilqrVxx_def, ilqrVx_def,
    add_mulVec, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add,
    add_dotProduct, add_dotProduct, add_dotProduct, ← hQux_symm,
    dotProduct_sub, dotProduct_neg]
  ring

/-- **Global minimization of the neighboring quadratic $Q$-model**: when $Q_{uu} \succ 0$,
$\delta\mathbf{u}^\star = k_t + K_t \delta\mathbf{x}$ globally minimizes
`ilqrQuadraticModel` over all $\delta\mathbf{u} \in \mathbb{R}^m$, achieving the quadratic
backward value function
$\frac{1}{2}\delta\mathbf{x}^\top J_{\mathbf{x}\mathbf{x}} \delta\mathbf{x} +
J_{\mathbf{x}}^\top \delta\mathbf{x} - \frac{1}{2} Q_{\mathbf{u}}^\top Q_{\mathbf{u}\mathbf{u}}^{-1}
Q_{\mathbf{u}}$. -/
theorem ilqr_quadratic_model_minimizer [Fintype n] [Fintype m] [DecidableEq m]
    (Q_x : n → ℝ) (Q_u : m → ℝ) (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ)
    {Q_uu : Matrix m m ℝ} (hQuu : Q_uu.PosDef) (δx : n → ℝ) :
    let k := ilqrFeedforwardGain Q_uu Q_u
    let K := ilqrFeedbackGain Q_uu Q_ux
    let δu_star := k + K *ᵥ δx
    ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu_star =
        (1 / 2 : ℝ) * (δx ⬝ᵥ (ilqrVxx Q_xx Q_ux Q_uu K *ᵥ δx)) +
          ilqrVx Q_x Q_u Q_ux Q_uu k K ⬝ᵥ δx -
          (1 / 2 : ℝ) * (Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u)) ∧
      ∀ δu : m → ℝ,
        ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu_star ≤
          ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu := by
  intro k K δu_star
  have hmin : ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu δx δu_star =
      (1 / 2 : ℝ) * (δx ⬝ᵥ (ilqrVxx Q_xx Q_ux Q_uu K *ᵥ δx)) +
        ilqrVx Q_x Q_u Q_ux Q_uu k K ⬝ᵥ δx -
        (1 / 2 : ℝ) * (Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u)) := by
    rw [ilqrQuadraticModel_eq_completion Q_x Q_u Q_xx Q_ux hQuu δx δu_star,
      sub_self, mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  refine ⟨hmin, fun δu ↦ ?_⟩
  rw [hmin, ilqrQuadraticModel_eq_completion Q_x Q_u Q_xx Q_ux hQuu δx δu]
  have hnn : 0 ≤ (δu - δu_star) ⬝ᵥ (Q_uu *ᵥ (δu - δu_star)) := by
    simpa only [star_trivial] using hQuu.posSemidef.dotProduct_mulVec_nonneg (δu - δu_star)
  linarith

/-- **Single-step iLQR to LQR Riccati equivalence**: on linear dynamics $f(x, u) = A x + B u$
with quadratic stage cost $x^\top Q x + u^\top R u = \frac{1}{2} x^\top (2Q) x +
\frac{1}{2} u^\top (2R) u$ ($R \succ 0$, $P \succeq 0$) and terminal cost Hessian $2 P$, the iLQR
control Hessian equals $2(R + B^\top P B)$, the iLQR feedback gain equals the negative Kalman-LQR
gain $-K^\star(A, B, R, P)$, and the iLQR backward Hessian update equals
$2\,\mathcal{T}_{A, B, Q, R}(P)$. -/
theorem ilqr_linear_quadratic_matches_riccati [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    let Q_xx := ilqrQxx ((2 : ℝ) • Q) A ((2 : ℝ) • P)
    let Q_ux := ilqrQux B ((2 : ℝ) • P) A
    let Q_uu := ilqrQuu ((2 : ℝ) • R) B ((2 : ℝ) • P)
    let K := ilqrFeedbackGain Q_uu Q_ux
    Q_uu = (2 : ℝ) • Matrix.lqrControlHessian B R P ∧
      K = -(Matrix.lqrGain A B R P) ∧
      ilqrVxx Q_xx Q_ux Q_uu K = (2 : ℝ) • Matrix.riccatiStep A B Q R P := by
  intro Q_xx Q_ux Q_uu K
  have hS_pos : (Matrix.lqrControlHessian B R P).PosDef :=
    Matrix.posDef_lqrControlHessian B hR hP
  have hS_det : IsUnit (Matrix.lqrControlHessian B R P).det :=
    (isUnit_iff_isUnit_det _).mp hS_pos.isUnit
  have hQuu_eq : Q_uu = (2 : ℝ) • Matrix.lqrControlHessian B R P := by
    dsimp only [Q_uu]
    rw [ilqrQuu_def, Matrix.lqrControlHessian_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hQuu_unit : IsUnit Q_uu := by
    rw [hQuu_eq, isUnit_iff_isUnit_det, Matrix.det_smul]
    exact IsUnit.mul ((Ne.isUnit (by norm_num : (2 : ℝ) ≠ 0)).pow _) hS_det
  have hQux_eq : Q_ux = (2 : ℝ) • (Bᵀ * P * A) := by
    dsimp only [Q_ux]
    rw [ilqrQux_def, Matrix.mul_smul, Matrix.smul_mul]
  have hQxx_eq : Q_xx = (2 : ℝ) • (Q + Aᵀ * P * A) := by
    dsimp only [Q_xx]
    rw [ilqrQxx_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hK_eq : K = -(Matrix.lqrGain A B R P) := by
    dsimp only [K]
    rw [ilqrFeedbackGain_def, hQuu_eq, inv_two_smul hS_det, hQux_eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, Matrix.lqrGain_def]
  have hVxx_eq : ilqrVxx Q_xx Q_ux Q_uu K = (2 : ℝ) • Matrix.riccatiStep A B Q R P := by
    have htwo : (2 : ℝ) * 2 * (2 : ℝ)⁻¹ = 2 := by norm_num
    dsimp only [K]
    rw [ilqrVxx_eq_schur Q_xx Q_ux hQuu_unit, hQxx_eq, hQux_eq, hQuu_eq, inv_two_smul hS_det,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, htwo, ← smul_sub,
      Matrix.riccatiStep_def, Matrix.mul_assoc]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP.isHermitian.isSymm.eq]
    simp only [Matrix.mul_assoc]
  exact ⟨hQuu_eq, hK_eq, hVxx_eq⟩

/-- **Half-weighted quadratic iLQR to Riccati corollary**: for stage cost
$l(x) = \frac{1}{2} x^\top Q x$ and $\frac{1}{2} u^\top R u$ ($l_{xx} = Q$, $R_{\mathrm{iLQR}} = R$)
and terminal cost $x^\top P x$ ($J_{xx} = 2 P$), the iLQR backward Hessian update equals
$2\,\mathcal{T}_{A, B, \frac{1}{2}Q, \frac{1}{2}R}(P)$ and the feedback gain equals
$-K^\star(A, B, \frac{1}{2}R, P)$. -/
theorem ilqr_half_quadratic_matches_riccati [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    let Q_xx := ilqrQxx Q A ((2 : ℝ) • P)
    let Q_ux := ilqrQux B ((2 : ℝ) • P) A
    let Q_uu := ilqrQuu R B ((2 : ℝ) • P)
    let K := ilqrFeedbackGain Q_uu Q_ux
    K = -(Matrix.lqrGain A B ((1 / 2 : ℝ) • R) P) ∧
      ilqrVxx Q_xx Q_ux Q_uu K =
        (2 : ℝ) • Matrix.riccatiStep A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) P := by
  have hR_half : ((1 / 2 : ℝ) • R).PosDef := hR.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have h2Q : (2 : ℝ) • ((1 / 2 : ℝ) • Q) = Q := by
    rw [smul_smul]; norm_num
  have h2R : (2 : ℝ) • ((1 / 2 : ℝ) • R) = R := by
    rw [smul_smul]; norm_num
  have hmain := ilqr_linear_quadratic_matches_riccati A B ((1 / 2 : ℝ) • Q) hR_half hP
  dsimp only at hmain ⊢
  rw [h2Q, h2R] at hmain
  exact ⟨hmain.2.1, hmain.2.2⟩

/-- Multi-step backward iLQR Hessian iteration on stationary linear-quadratic dynamics
$(A, B, 2Q, 2R)$ initialized at $2 P_f$. -/
noncomputable def ilqrLinearQuadraticBackwardHessian [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => (2 : ℝ) • Pf
  | k + 1 =>
      let Jxx := ilqrLinearQuadraticBackwardHessian A B Q R Pf k
      let Q_xx := ilqrQxx ((2 : ℝ) • Q) A Jxx
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu ((2 : ℝ) • R) B Jxx
      ilqrVxx Q_xx Q_ux Q_uu (ilqrFeedbackGain Q_uu Q_ux)

/-- At backward step `0`, `ilqrLinearQuadraticBackwardHessian` equals `(2 : ℝ) • Pf`. -/
@[simp, grind =]
lemma ilqrLinearQuadraticBackwardHessian_zero [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) :
    ilqrLinearQuadraticBackwardHessian A B Q R Pf 0 = (2 : ℝ) • Pf := rfl

/-- One-step recursion for `ilqrLinearQuadraticBackwardHessian` at step `k + 1`. -/
@[simp, grind =]
lemma ilqrLinearQuadraticBackwardHessian_succ [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) (k : ℕ) :
    ilqrLinearQuadraticBackwardHessian A B Q R Pf (k + 1) =
      let Jxx := ilqrLinearQuadraticBackwardHessian A B Q R Pf k
      let Q_xx := ilqrQxx ((2 : ℝ) • Q) A Jxx
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu ((2 : ℝ) • R) B Jxx
      ilqrVxx Q_xx Q_ux Q_uu (ilqrFeedbackGain Q_uu Q_ux) := rfl

/-- **Multi-step backward pass correspondence**: for every backward step `k : ℕ`, the iLQR
backward Hessian `ilqrLinearQuadraticBackwardHessian A B Q R Pf k` equals
`(2 : ℝ) • Matrix.riccatiIter A B Q R Pf k`. -/
theorem ilqrLinearQuadraticBackwardHessian_eq_riccatiIter [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pf : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (k : ℕ) :
    ilqrLinearQuadraticBackwardHessian A B Q R Pf k =
      (2 : ℝ) • Matrix.riccatiIter A B Q R Pf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ilqrLinearQuadraticBackwardHessian_succ, ih, Matrix.riccatiIter_succ]
    exact (ilqr_linear_quadratic_matches_riccati A B Q hR
      (Matrix.posSemidef_riccatiIter A B hQ hR hPf k)).2.2

end ILQRBackwardPass

/-! ### 4. Separable iLQR Stage Cost (`main.tex:209`) -/

section ILQRStageCost

variable {n m : Type*}

/-- Separable incremental cost $c(\mathbf{x}, \mathbf{u}) = l(\mathbf{x}) +
\frac{1}{2} \mathbf{u}^\top R \mathbf{u}$ (`main.tex:209`). -/
noncomputable def ilqrStageCost [Fintype m] (l : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : ℝ :=
  l x + (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u))

/-- Definitional formula for `ilqrStageCost`. -/
theorem ilqrStageCost_def [Fintype m] (l : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    ilqrStageCost l R x u = l x + (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u)) := rfl

/-- Pointwise evaluation of `ilqrStageCost`. -/
@[simp, grind =]
lemma ilqrStageCost_apply [Fintype m] (l : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    ilqrStageCost l R x u = l x + (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u)) := rfl

private lemma posDef_quad_pos_ilqr {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) {v : k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  exact hS.mulVec_injective (by simpa using hSv)

/-- Positive definiteness of `ilqrStageCost l R` around `(0, 0)` when `l 0 = 0`,
`∀ x ≠ 0, 0 < l x`, and `R.PosDef`. -/
theorem ilqrStageCost_costPositiveDefinite [Fintype m] {l : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    (hl0 : l 0 = 0) (hl_pos : ∀ x : n → ℝ, x ≠ 0 → 0 < l x) (hR : R.PosDef) :
    ilqrStageCost l R 0 0 = 0 ∧ ∀ x u, (x, u) ≠ (0, 0) → 0 < ilqrStageCost l R x u := by
  refine ⟨by simp [hl0], fun x u hne ↦ ?_⟩
  rw [ilqrStageCost_def]
  have hu_nn : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg u
  by_cases hx : x = 0
  · have hu : u ≠ 0 := fun hu ↦ hne (Prod.ext hx hu)
    subst hx
    rw [hl0, zero_add]
    exact mul_pos (by norm_num) (posDef_quad_pos_ilqr hR hu)
  · linarith [hl_pos x hx]

/-- Radial state separation of `ilqrStageCost l R` when `l` is radially separated and `R.PosDef`. -/
theorem ilqrStageCost_costRadiallySeparated [Fintype n] [Fintype m]
    {l : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    (hl_sep : ∀ r > 0, ∃ η > 0, ∀ x : n → ℝ, r ≤ ‖x‖ → η ≤ l x) (hR : R.PosDef) :
    ∀ r > 0, ∃ η > 0, ∀ x : n → ℝ, ∀ u : m → ℝ, r ≤ ‖x‖ → η ≤ ilqrStageCost l R x u := by
  intro r hr
  obtain ⟨η, hη_pos, hη⟩ := hl_sep r hr
  refine ⟨η, hη_pos, fun x u hx ↦ ?_⟩
  rw [ilqrStageCost_def]
  have hu_nn : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg u
  linarith [hη x hx]

end ILQRStageCost

/-! ### 5. Bridge to Time-Varying Affine LQR (`PaperLib.Optimization.AffineLQR.Riccati`) -/

section AffineLQRBridge

open PaperLib

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **iLQR-to-Affine-LQR equivalence**: the time-varying neighboring quadratic expansion along a
nominal trajectory with linearized dynamics $(A_t, B_t)$, stage Hessian/gradient $(l_{xx,t}, R)$,
cross-coupling $M_t = 0$, linear stage terms $(l_{x,t}, R u_{\mathrm{nom},t})$, and terminal
cost $(2 P_f, 2 P_f x_{\mathrm{nom},T})$ matches `Matrix.affineLqrCost`,
`Matrix.affineRiccatiHess`, `Matrix.affineRiccatiGrad`, `Matrix.affineRiccatiFeedforward` (up to
sign convention), and `Matrix.affineRiccatiFeedback` (up to sign convention). -/
theorem ilqr_affine_lqr_connection
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    {R : Matrix m m ℝ} (hR : R.IsSymm) (Pf : Matrix n n ℝ)
    (T : ℕ) (hV : ∀ t ≤ T,
      (Matrix.affineRiccatiHess A B l_xx (fun _ ↦ 0) (fun _ ↦ R) ((2 : ℝ) • Pf) T t).IsSymm)
    (hQuu_unit_all : ∀ t < T, IsUnit (ilqrQuu R (B t)
      (Matrix.affineRiccatiHess A B l_xx (fun _ ↦ 0) (fun _ ↦ R) ((2 : ℝ) • Pf) T (t + 1))))
    (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (δx₀ : n → ℝ) (δu : ℕ → m → ℝ) :
    let q : ℕ → n → ℝ := l_x
    let r : ℕ → m → ℝ := fun t ↦ R *ᵥ u_nom t
    let QT : Matrix n n ℝ := (2 : ℝ) • Pf
    let qT : n → ℝ := (2 : ℝ) • (Pf *ᵥ x_nom T)
    let δx := Matrix.timeVaryingTrajectory A B δx₀ δu
    let V := Matrix.affineRiccatiHess A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T
    let v := Matrix.affineRiccatiGrad A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T
    Matrix.affineLqrCost A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T δx₀ δu =
      (∑ t ∈ Finset.range T,
        ilqrQuadraticModel (l_x t) (R *ᵥ u_nom t) (l_xx t) 0 R (δx t) (δu t)) +
        ((2 : ℝ) • (Pf *ᵥ x_nom T) ⬝ᵥ δx T +
          (1 / 2 : ℝ) * (δx T ⬝ᵥ (((2 : ℝ) • Pf) *ᵥ δx T))) ∧
    (∀ t < T,
      V t = ilqrVxx (ilqrQxx (l_xx t) (A t) (V (t + 1)))
        (ilqrQux (B t) (V (t + 1)) (A t)) (ilqrQuu R (B t) (V (t + 1)))
        (-(Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t))) ∧
    (∀ t < T,
      v t = ilqrVx (ilqrQx (l_x t) (A t) (v (t + 1)))
        (ilqrQu R (u_nom t) (B t) (v (t + 1)))
        (ilqrQux (B t) (V (t + 1)) (A t)) (ilqrQuu R (B t) (V (t + 1)))
        (-(Matrix.affineRiccatiFeedforward A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t))
        (-(Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t))) ∧
    (∀ t < T,
      ilqrFeedforwardGain (ilqrQuu R (B t) (V (t + 1))) (ilqrQu R (u_nom t) (B t) (v (t + 1))) =
        -(Matrix.affineRiccatiFeedforward A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t)) ∧
    (∀ t < T,
      ilqrFeedbackGain (ilqrQuu R (B t) (V (t + 1))) (ilqrQux (B t) (V (t + 1)) (A t)) =
        -(Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t)) := by
  intro q r QT qT δx V v
  have hQxx : ∀ t, Matrix.affineLqrQxx (A t) (l_xx t) (V (t + 1)) =
      ilqrQxx (l_xx t) (A t) (V (t + 1)) := fun t ↦ by
    rw [Matrix.affineLqrQxx_def, ilqrQxx_def]
  have hQux : ∀ t, Matrix.affineLqrQux (A t) (B t) 0 (V (t + 1)) =
      ilqrQux (B t) (V (t + 1)) (A t) := fun t ↦ by
    rw [Matrix.affineLqrQux_def, ilqrQux_def, zero_add]
  have hQuu : ∀ t, Matrix.affineLqrQuu (B t) R (V (t + 1)) =
      ilqrQuu R (B t) (V (t + 1)) := fun t ↦ by
    rw [Matrix.affineLqrQuu_def, ilqrQuu_def]
  have hQx : ∀ t, Matrix.affineLqrQx (A t) (q t) (v (t + 1)) =
      ilqrQx (l_x t) (A t) (v (t + 1)) := fun t ↦ by
    rw [Matrix.affineLqrQx_def, ilqrQx_def]
  have hQu : ∀ t, Matrix.affineLqrQu (B t) (r t) (v (t + 1)) =
      ilqrQu R (u_nom t) (B t) (v (t + 1)) := fun t ↦ by
    rw [Matrix.affineLqrQu_def, ilqrQu_def]
  have hk_eq : ∀ t < T,
      ilqrFeedforwardGain (ilqrQuu R (B t) (V (t + 1))) (ilqrQu R (u_nom t) (B t) (v (t + 1))) =
        -(Matrix.affineRiccatiFeedforward A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t) :=
    fun t _ ↦ by
      rw [Matrix.affineRiccatiFeedforward_def, Matrix.affineLqrFeedforward_def, hQuu t, hQu t,
        ilqrFeedforwardGain_def]
  have hK_eq : ∀ t < T,
      ilqrFeedbackGain (ilqrQuu R (B t) (V (t + 1))) (ilqrQux (B t) (V (t + 1)) (A t)) =
        -(Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t) :=
    fun t _ ↦ by
      rw [Matrix.affineRiccatiFeedback_def, Matrix.affineLqrFeedback_def, hQuu t, hQux t,
        ilqrFeedbackGain_def]
  refine ⟨?_, ?_, ?_, hk_eq, hK_eq⟩
  · rw [Matrix.affineLqrCost_def, Matrix.affineQuadTerminalCost_def]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.affineQuadStageCost_def, ilqrQuadraticModel_def]
    simp only [zero_mulVec, dotProduct_zero, add_zero]
    change q t ⬝ᵥ δx t + r t ⬝ᵥ δu t +
        (1 / 2 : ℝ) * (δx t ⬝ᵥ (l_xx t *ᵥ δx t)) + (1 / 2 : ℝ) * (δu t ⬝ᵥ (R *ᵥ δu t)) =
      (1 / 2 : ℝ) * (δx t ⬝ᵥ (l_xx t *ᵥ δx t)) + (1 / 2 : ℝ) * (δu t ⬝ᵥ (R *ᵥ δu t)) +
        l_x t ⬝ᵥ δx t + (R *ᵥ u_nom t) ⬝ᵥ δu t
    ring
  · intro t ht
    have hQuu_unit : IsUnit (Matrix.affineLqrQuu (B t) R (V (t + 1))) :=
      (hQuu t).symm ▸ hQuu_unit_all t ht
    have hK_mul : Matrix.affineLqrQuu (B t) R (V (t + 1)) *
        Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t =
        ilqrQux (B t) (V (t + 1)) (A t) := by
      rw [Matrix.affineRiccatiFeedback_def,
        Matrix.affineLqrQuu_mul_affineLqrFeedback (A t) (B t) 0 hQuu_unit, hQux t]
    have hKT_mul : (Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t)ᵀ *
        Matrix.affineLqrQuu (B t) R (V (t + 1)) = (ilqrQux (B t) (V (t + 1)) (A t))ᵀ := by
      rw [Matrix.affineRiccatiFeedback_def,
        Matrix.transpose_affineLqrFeedback_mul_affineLqrQuu (A t) (B t) 0 hR (hV (t + 1) ht)
          hQuu_unit, hQux t]
    have hV_step : V t = ilqrQxx (l_xx t) (A t) (V (t + 1)) -
        (ilqrQux (B t) (V (t + 1)) (A t))ᵀ *
          Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t := by
      dsimp only [V]
      rw [Matrix.affineRiccatiHess_step_of_lt A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT ht,
        Matrix.affineRiccatiStepHess_def, hQxx t, hQux t, Matrix.mul_assoc,
        Matrix.affineRiccatiFeedback_def, Matrix.affineLqrFeedback_def, hQux t]
    let K_aff := Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t
    let Q_ux := ilqrQux (B t) (V (t + 1)) (A t)
    let Q_uu := ilqrQuu R (B t) (V (t + 1))
    rw [hV_step, ilqrVxx_def]
    change ilqrQxx (l_xx t) (A t) (V (t + 1)) - Q_uxᵀ * K_aff =
      ilqrQxx (l_xx t) (A t) (V (t + 1)) + (-K_aff)ᵀ * Q_uu * (-K_aff) +
        (-K_aff)ᵀ * Q_ux + Q_uxᵀ * (-K_aff)
    have hK_cancel : (-K_aff)ᵀ * Q_uu * (-K_aff) + (-K_aff)ᵀ * Q_ux = 0 := by
      dsimp only [Q_uu, Q_ux]
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        Matrix.neg_mul, Matrix.mul_assoc, ← hQuu t, hK_mul, add_neg_cancel]
    rw [add_assoc _ _ ((-K_aff)ᵀ * Q_ux), hK_cancel, add_zero, Matrix.mul_neg, sub_eq_add_neg]
  · intro t ht
    have hQuu_unit : IsUnit (Matrix.affineLqrQuu (B t) R (V (t + 1))) :=
      (hQuu t).symm ▸ hQuu_unit_all t ht
    have hk_mul : Matrix.affineLqrQuu (B t) R (V (t + 1)) *ᵥ
        Matrix.affineRiccatiFeedforward A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t =
        ilqrQu R (u_nom t) (B t) (v (t + 1)) := by
      rw [Matrix.affineRiccatiFeedforward_def,
        Matrix.affineLqrQuu_mulVec_affineLqrFeedforward (B t) (r t) (v (t + 1)) hQuu_unit, hQu t]
    have hv_step : v t = ilqrQx (l_x t) (A t) (v (t + 1)) -
        (ilqrQux (B t) (V (t + 1)) (A t))ᵀ *ᵥ
          Matrix.affineRiccatiFeedforward A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t := by
      dsimp only [v, V]
      rw [Matrix.affineRiccatiGrad_step_of_lt A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT ht,
        Matrix.affineRiccatiStepGrad_def, hQx t, hQux t,
        Matrix.affineRiccatiFeedforward_def A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t]
    let k_aff := Matrix.affineRiccatiFeedforward A B l_xx (fun _ ↦ 0) (fun _ ↦ R) q r QT qT T t
    let K_aff := Matrix.affineRiccatiFeedback A B l_xx (fun _ ↦ 0) (fun _ ↦ R) QT T t
    let Q_u := ilqrQu R (u_nom t) (B t) (v (t + 1))
    let Q_ux := ilqrQux (B t) (V (t + 1)) (A t)
    let Q_uu := ilqrQuu R (B t) (V (t + 1))
    rw [hv_step, ilqrVx_def]
    change ilqrQx (l_x t) (A t) (v (t + 1)) - Q_uxᵀ *ᵥ k_aff =
      ilqrQx (l_x t) (A t) (v (t + 1)) + (-K_aff)ᵀ *ᵥ (Q_uu *ᵥ (-k_aff)) +
        (-K_aff)ᵀ *ᵥ Q_u + Q_uxᵀ *ᵥ (-k_aff)
    have hk_cancel : (-K_aff)ᵀ *ᵥ (Q_uu *ᵥ (-k_aff)) + (-K_aff)ᵀ *ᵥ Q_u = 0 := by
      dsimp only [Q_uu, k_aff, Q_u]
      rw [Matrix.transpose_neg, mulVec_neg, neg_mulVec, mulVec_neg, neg_neg, neg_mulVec, ← hQuu t,
        hk_mul, add_neg_cancel]
    rw [add_assoc _ _ ((-K_aff)ᵀ *ᵥ Q_u), hk_cancel, add_zero, mulVec_neg, sub_eq_add_neg]

end AffineLQRBridge

/-! ### 6. Nonlinear Differentiable iLQR Backward Pass & Exact $Q$-Function Fréchet Derivatives -/

section NonlinearILQR

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Full backward nonlinear iLQR pass from horizon `T` evaluated at time `t`, returning `(V_t, v_t)`
initialized at `(V_T, v_T) = (2 P_f, 2 P_f x_T)` (`main.tex:221-240`). -/
noncomputable def ilqrNonlinearBackward
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) :
    Matrix n n ℝ × (n → ℝ) :=
  Nat.rec (motive := fun _ ↦ Matrix n n ℝ × (n → ℝ))
    ((2 : ℝ) • Pf, (2 : ℝ) • (Pf *ᵥ x_nom T))
    (fun d prev ↦
      let s := T - (d + 1)
      let Q_x := ilqrQx (l_x s) (A s) prev.2
      let Q_u := ilqrQu R (u_nom s) (B s) prev.2
      let Q_xx := ilqrQxx (l_xx s) (A s) prev.1
      let Q_ux := ilqrQux (B s) prev.1 (A s)
      let Q_uu := ilqrQuu R (B s) prev.1
      let k := ilqrFeedforwardGain Q_uu Q_u
      let K := ilqrFeedbackGain Q_uu Q_ux
      (ilqrVxx Q_xx Q_ux Q_uu K, ilqrVx Q_x Q_u Q_ux Q_uu k K))
    (T - t)

/-- Definitional `Nat.rec` formula for `ilqrNonlinearBackward`. -/
theorem ilqrNonlinearBackward_def
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) :
    ilqrNonlinearBackward A B l_xx l_x R Pf T x_nom u_nom t =
      Nat.rec (motive := fun _ ↦ Matrix n n ℝ × (n → ℝ))
        ((2 : ℝ) • Pf, (2 : ℝ) • (Pf *ᵥ x_nom T))
        (fun d prev ↦
          let s := T - (d + 1)
          let Q_x := ilqrQx (l_x s) (A s) prev.2
          let Q_u := ilqrQu R (u_nom s) (B s) prev.2
          let Q_xx := ilqrQxx (l_xx s) (A s) prev.1
          let Q_ux := ilqrQux (B s) prev.1 (A s)
          let Q_uu := ilqrQuu R (B s) prev.1
          let k := ilqrFeedforwardGain Q_uu Q_u
          let K := ilqrFeedbackGain Q_uu Q_ux
          (ilqrVxx Q_xx Q_ux Q_uu K, ilqrVx Q_x Q_u Q_ux Q_uu k K))
        (T - t) := rfl

/-- Backward cost-to-go Hessian $J_{\mathbf{x}_t \mathbf{x}_t}$ along a nonlinear trajectory. -/
noncomputable def ilqrNonlinearVxx
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) : Matrix n n ℝ :=
  (ilqrNonlinearBackward A B l_xx l_x R Pf T x_nom u_nom t).1

/-- Backward cost-to-go gradient $J_{\mathbf{x}_t}$ along a nonlinear trajectory. -/
noncomputable def ilqrNonlinearVx
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) : n → ℝ :=
  (ilqrNonlinearBackward A B l_xx l_x R Pf T x_nom u_nom t).2

/-- Nonlinear iLQR feedforward gain $k_t = -Q_{uu,t}^{-1} Q_{u,t}$ (`main.tex:233`). -/
noncomputable def ilqrNonlinearFeedforward
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) : m → ℝ :=
  let V' := ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
  let v' := ilqrNonlinearVx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
  ilqrFeedforwardGain (ilqrQuu R (B t) V') (ilqrQu R (u_nom t) (B t) v')

/-- Nonlinear iLQR feedback gain $K_t = -Q_{uu,t}^{-1} Q_{ux,t}$ (`main.tex:234`). -/
noncomputable def ilqrNonlinearFeedback
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) : Matrix m n ℝ :=
  let V' := ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
  ilqrFeedbackGain (ilqrQuu R (B t) V') (ilqrQux (B t) V' (A t))

/-- Terminal value of `ilqrNonlinearBackward` at `t = T` equals `(2 P_f, 2 P_f x_T)`. -/
@[simp, grind =]
lemma ilqrNonlinearBackward_T
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) :
    ilqrNonlinearBackward A B l_xx l_x R Pf T x_nom u_nom T =
      ((2 : ℝ) • Pf, (2 : ℝ) • (Pf *ᵥ x_nom T)) := by
  rw [ilqrNonlinearBackward_def, Nat.sub_self]; rfl

/-- Terminal value of `ilqrNonlinearVxx` at `t = T` equals `(2 : ℝ) • Pf`. -/
@[simp, grind =]
lemma ilqrNonlinearVxx_T
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) :
    ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom T = (2 : ℝ) • Pf := by
  simp [ilqrNonlinearVxx]

/-- Terminal value of `ilqrNonlinearVx` at `t = T` equals `(2 : ℝ) • (Pf *ᵥ x_nom T)`. -/
@[simp, grind =]
lemma ilqrNonlinearVx_T
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (T : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) :
    ilqrNonlinearVx A B l_xx l_x R Pf T x_nom u_nom T = (2 : ℝ) • (Pf *ᵥ x_nom T) := by
  simp [ilqrNonlinearVx]

/-- One-step backward recurrence for `ilqrNonlinearBackward` at `t < T`. -/
@[simp, grind =]
lemma ilqrNonlinearBackward_step_of_lt
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    {T : ℕ} (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) {t : ℕ} (ht : t < T) :
    ilqrNonlinearBackward A B l_xx l_x R Pf T x_nom u_nom t =
      let V' := ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
      let v' := ilqrNonlinearVx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
      let Q_x := ilqrQx (l_x t) (A t) v'
      let Q_u := ilqrQu R (u_nom t) (B t) v'
      let Q_xx := ilqrQxx (l_xx t) (A t) V'
      let Q_ux := ilqrQux (B t) V' (A t)
      let Q_uu := ilqrQuu R (B t) V'
      let k := ilqrFeedforwardGain Q_uu Q_u
      let K := ilqrFeedbackGain Q_uu Q_ux
      (ilqrVxx Q_xx Q_ux Q_uu K, ilqrVx Q_x Q_u Q_ux Q_uu k K) := by
  rw [ilqrNonlinearBackward_def, show T - t = (T - (t + 1)) + 1 by omega]
  dsimp only
  rw [show T - (T - (t + 1) + 1) = t by omega, ← ilqrNonlinearBackward_def]
  rfl

/-- One-step backward recurrence for `ilqrNonlinearVxx` at `t < T`. -/
theorem ilqrNonlinearVxx_step_of_lt
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    {T : ℕ} (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) {t : ℕ} (ht : t < T) :
    ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom t =
      let V' := ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
      let Q_xx := ilqrQxx (l_xx t) (A t) V'
      let Q_ux := ilqrQux (B t) V' (A t)
      let Q_uu := ilqrQuu R (B t) V'
      ilqrVxx Q_xx Q_ux Q_uu (ilqrFeedbackGain Q_uu Q_ux) := by
  simp [ilqrNonlinearVxx, ht]

/-- One-step backward recurrence for `ilqrNonlinearVx` at `t < T`. -/
theorem ilqrNonlinearVx_step_of_lt
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    {T : ℕ} (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) {t : ℕ} (ht : t < T) :
    ilqrNonlinearVx A B l_xx l_x R Pf T x_nom u_nom t =
      let V' := ilqrNonlinearVxx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
      let v' := ilqrNonlinearVx A B l_xx l_x R Pf T x_nom u_nom (t + 1)
      let Q_x := ilqrQx (l_x t) (A t) v'
      let Q_u := ilqrQu R (u_nom t) (B t) v'
      let Q_ux := ilqrQux (B t) V' (A t)
      let Q_uu := ilqrQuu R (B t) V'
      ilqrVx Q_x Q_u Q_ux Q_uu (ilqrFeedforwardGain Q_uu Q_u) (ilqrFeedbackGain Q_uu Q_ux) := by
  simp [ilqrNonlinearVx, ht]

omit [DecidableEq m] in
private lemma hasFDerivAt_half_quad {R : Matrix m m ℝ}
    (hR : R.IsSymm) (u₀ : m → ℝ) :
    HasFDerivAt (fun u : m → ℝ ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u)))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ (R *ᵥ u₀) ⬝ᵥ v
           map_add' := dotProduct_add (R *ᵥ u₀)
           map_smul' := fun c v ↦ dotProduct_smul c (R *ᵥ u₀) v } :
          (m → ℝ) →ₗ[ℝ] ℝ)) u₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : m → ℝ,
      (1 / 2 : ℝ) * ((u₀ + h) ⬝ᵥ (R *ᵥ (u₀ + h))) -
        (1 / 2 : ℝ) * (u₀ ⬝ᵥ (R *ᵥ u₀)) -
        ((R *ᵥ u₀) ⬝ᵥ h) =
      (1 / 2 : ℝ) * (h ⬝ᵥ (R *ᵥ h)) := fun h ↦ by
    rw [symm_quad_add hR u₀ h, symm_dotProduct_comm hR u₀ h, dotProduct_comm h (R *ᵥ u₀)]
    ring
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let S_abs : ℝ := ∑ i : m, ∑ j : m, |R i j|
  have hS_nn : 0 ≤ S_abs :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := (1 / 2 : ℝ) * S_abs
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num) hS_nn
  have hC1_pos : 0 < C + 1 := by linarith
  have hbound : ∀ h : m → ℝ, ‖(1 / 2 : ℝ) * (h ⬝ᵥ (R *ᵥ h))‖ ≤ C * ‖h‖ ^ 2 := fun h ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), dotProduct]
    have hsum : |∑ i : m, h i * (R *ᵥ h) i| ≤ S_abs * ‖h‖ ^ 2 := by
      calc
        |∑ i : m, h i * (R *ᵥ h) i|
          ≤ ∑ i : m, |h i * (R *ᵥ h) i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : m, |h i| * |∑ j : m, R i j * h j| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, Matrix.mulVec, dotProduct]
        _ ≤ ∑ i : m, ‖h‖ * (∑ j : m, |R i j| * ‖h‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul (norm_le_pi_norm h i) ?_ (abs_nonneg _) (norm_nonneg h)
          calc
            |∑ j : m, R i j * h j| ≤ ∑ j : m, |R i j * h j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : m, |R i j| * ‖h‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (abs_nonneg _)
        _ = S_abs * ‖h‖ ^ 2 := by
          simp only [S_abs, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    calc
      (1 / 2 : ℝ) * |∑ i : m, h i * (R *ᵥ h) i|
        ≤ (1 / 2 : ℝ) * (S_abs * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = C * ‖h‖ ^ 2 := by dsimp [C]; ring
  refine Metric.eventually_nhds_iff.mpr ⟨c / (C + 1), div_pos hc hC1_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h1 : C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
  have h2 : C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh.le hC_nn
  have h3 : C * (c / (C + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ hC1_pos]
    nlinarith
  exact (hbound h).trans <| by
    rw [h1]
    exact mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg h)

/-- **Exact Fréchet derivative of the nonlinear one-step Bellman $Q$-function**
(`main.tex:225-226`): for one-step Bellman value function
$Q_t(x, u) = l_t(x) + \frac{1}{2} u^\top R u + V_{t+1}(f_t(x, u))$
where $l_t$ has gradient $l_{x,t}$ at $x_t$, $R$ is symmetric, $f_t$ has joint Fréchet derivative
$(A_t, B_t)$ at $(x_t, u_t)$, and $V_{t+1}$ has gradient $v_{t+1}$ at $f_t(x_t, u_t)$, the joint
Fréchet derivative of $Q_t$ at $(x_t, u_t)$ is
$(\delta x, \delta u) \mapsto Q_{x,t} \cdot \delta x + Q_{u,t} \cdot \delta u$,
with $Q_{x,t} = \mathrm{ilqrQx}(l_{x,t}, A_t, v_{t+1})$ and
$Q_{u,t} = \mathrm{ilqrQu}(R, u_t, B_t, v_{t+1})$. -/
theorem hasFDerivAt_bellmanQ_nonlinear [DecidableEq n]
    (f_t : (n → ℝ) → (m → ℝ) → (n → ℝ)) (l_t : (n → ℝ) → ℝ)
    {R : Matrix m m ℝ} (hR : R.IsSymm) (V_next : (n → ℝ) → ℝ)
    (x_t : n → ℝ) (u_t : m → ℝ)
    (l_x : n → ℝ) (A_t : Matrix n n ℝ) (B_t : Matrix n m ℝ) (v_next : n → ℝ)
    (hl : HasFDerivAt l_t
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ l_x ⬝ᵥ v
           map_add' := dotProduct_add l_x
           map_smul' := fun c v ↦ dotProduct_smul c l_x v } :
          (n → ℝ) →ₗ[ℝ] ℝ)) x_t)
    (hf : HasFDerivAt (Function.uncurry f_t)
      ((A_t.toLin'.toContinuousLinearMap).coprod (B_t.toLin'.toContinuousLinearMap)) (x_t, u_t))
    (hV : HasFDerivAt V_next
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ v_next ⬝ᵥ v
           map_add' := dotProduct_add v_next
           map_smul' := fun c v ↦ dotProduct_smul c v_next v } :
          (n → ℝ) →ₗ[ℝ] ℝ)) (f_t x_t u_t)) :
    HasFDerivAt
      (fun p : (n → ℝ) × (m → ℝ) ↦ ilqrStageCost l_t R p.1 p.2 + V_next (f_t p.1 p.2))
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ ilqrQx l_x A_t v_next ⬝ᵥ v
           map_add' := dotProduct_add (ilqrQx l_x A_t v_next)
           map_smul' := fun c v ↦ dotProduct_smul c (ilqrQx l_x A_t v_next) v } :
          (n → ℝ) →ₗ[ℝ] ℝ)).coprod
       (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ ilqrQu R u_t B_t v_next ⬝ᵥ v
           map_add' := dotProduct_add (ilqrQu R u_t B_t v_next)
           map_smul' := fun c v ↦ dotProduct_smul c (ilqrQu R u_t B_t v_next) v } :
          (m → ℝ) →ₗ[ℝ] ℝ)))
      (x_t, u_t) := by
  have heq : (fun p : (n → ℝ) × (m → ℝ) ↦ ilqrStageCost l_t R p.1 p.2 + V_next (f_t p.1 p.2)) =
      fun p : (n → ℝ) × (m → ℝ) ↦
        l_t p.1 + (1 / 2 : ℝ) * (p.2 ⬝ᵥ (R *ᵥ p.2)) + V_next (Function.uncurry f_t p) := by
    ext p
    rw [ilqrStageCost_def, Function.uncurry]
  rw [heq]
  have hl1 := hl.comp (x_t, u_t)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := n → ℝ) (F := m → ℝ) (p := (x_t, u_t)))
  have hu2 := (hasFDerivAt_half_quad hR u_t).comp (x_t, u_t)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := n → ℝ) (F := m → ℝ) (p := (x_t, u_t)))
  have hVf := hV.comp (x_t, u_t) hf
  have hsum := (hl1.fun_add hu2).fun_add hVf
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δx, δu⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.toLin'_apply, ilqrQx_def, ilqrQu_def, add_dotProduct, dotProduct_add,
    dotProduct_vecMul_eq v_next A_t δx, dotProduct_vecMul_eq v_next B_t δu]
  ring

end NonlinearILQR

end Papers.arxiv_2510_08854
