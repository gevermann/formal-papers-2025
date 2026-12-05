module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeBoskey, Parham Oveissi, Venkat
   Narayanaswamy, Ankit Goel, "An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation
   Framework Using Neural Networks and Adaptive Control", arXiv:2506.08157,
   https://arxiv.org/abs/2506.08157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.RecursiveLeastSquares
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Retrospective Cost Adaptive PID Controller (`arXiv:2506.08157`)

Formalization of Section 3 of DeBoskey, Oveissi, Narayanaswamy, and Goel,
*An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation Framework Using Neural Networks and
Adaptive Control* (`arXiv:2506.08157`).

## Main declarations

- **Adaptive PID control law and regressor form (Eqs. (11)–(13))**: `trackingError`,
  `integralError`, `integralError_succ`, `derivError`, `pidRegressor`, `pidGains`,
  `pidControl`, `pidControl_eq_regressor` ($u_k = \Phi_k \theta_k$).
- **FIR filter and retrospective performance variable (Eqs. (14)–(15))**: `firFilter`,
  `firFilter_zero`, `firFilter_oneTap`, `firFilter_add`, `firFilter_sub`,
  `firFilter_mulVec_const`, `filteredRegressor`, `filteredRegressor_zero`,
  `filteredRegressor_oneTap`, `filteredControl`, `filteredControl_zero`,
  `filteredControl_oneTap`, `retrospectiveVar`, and `retrospectiveVar_eq_filtered`.
- **Retrospective cost and Proposition 1 (Eqs. (16)–(20))**: `retrospectiveCost`,
  `retrospectiveCost_eq_rlsCost`, `retrospectiveCost_nonneg`, `rcacCov`, `rcacCov_one_oneTap`,
  `rcacTheta`, `rcacTheta_one_oneTap`, `rcacCov_posDef`, `rcacCapacitance_posDef`,
  `retrospectiveCost_completion`, `rcacTheta_succ_isMinOn`, `eq_rcacTheta_succ_of_isMinOn`,
  `rcac_unique_minimizer` (Proposition 1: $\theta_{k+1}$ uniquely minimizes $J_k$ and satisfies
  the recursive RLS covariance and parameter update Eqs. `(18)–(19)` for all $k \ge 0$), and
  `rcacControlUpdate` (Eq. `(20)`).
- **Non-degenerate PID RCAC witness**: `rcac_pid_finThree_witness` (instantiating Proposition 1
  on a 3-dimensional PID controller with $P_0 = 10^{-5} I_3$, $N_1 = [1]$, $R_z = [1]$, nontrivial
  tracking error, SPD preservation at $k = 0, 1$, and strict cost reduction).

## Source correspondence

From `main_2025_01_29.tex` (Section `\label{sec:control}`):

- Equation `\eqref{eq:PI_control}` (Eq. `(11)`): `trackingError`, `pidGains`, `pidControl`,
  `pidControl_eq_regressor`.
- Equation `(12)`: `integralError`, `integralError_zero`, `integralError_succ`.
- Equation `(13)`: `derivError`, `pidRegressor`, `pidGains`, `pidControl_eq_regressor`.
- Equation `\eqref{eq:zhat_def}` & Equation `(15)`: `firFilter`, `firFilter_zero`,
  `firFilter_oneTap`, `firFilter_add`, `firFilter_sub`, `firFilter_mulVec_const`,
  `filteredRegressor`, `filteredControl`, `retrospectiveVar`, `retrospectiveVar_eq_filtered`.
- Equation `\eqref{eq:RetCost_def}` (Eq. `(16)`): `retrospectiveCost`,
  `retrospectiveCost_eq_rlsCost`, `retrospectiveCost_nonneg`.
- **Proposition 1** (`\label{eq:theta_minimizer_def}`, Eqs. `(17)–(19)`): `rcacCov`, `rcacTheta`,
  `rcacCov_one_oneTap`, `rcacTheta_one_oneTap`, `rcacCov_posDef`, `rcacCapacitance_posDef`,
  `retrospectiveCost_completion`, `rcacTheta_succ_isMinOn`, `rcac_unique_minimizer`,
  `eq_rcacTheta_succ_of_isMinOn`, `rcac_pid_finThree_witness`.
- Equation `(20)` ($u_{k+1} = \Phi_{k+1} \theta_{k+1}$): `rcacControlUpdate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_08157

open scoped BigOperators Matrix

/-! ### 1. Adaptive PID Control Law and Regressor Factorization (Eqs. (11)–(13)) -/

section AdaptivePID

/-- Tracking performance variable `z_k = r_k - y_k` (commanded minus measured thrust). -/
def trackingError (cmd meas : ℕ → ℝ) (k : ℕ) : ℝ :=
  cmd k - meas k

lemma trackingError_def (cmd meas : ℕ → ℝ) (k : ℕ) :
    trackingError cmd meas k = cmd k - meas k := rfl

/-- Discrete-time integral performance variable $\gamma_k = \sum_{i=0}^k z_i$ (Eq. `(12)`). -/
def integralError (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), z i

lemma integralError_def (z : ℕ → ℝ) (k : ℕ) :
    integralError z k = ∑ i ∈ Finset.range (k + 1), z i := rfl

@[simp, grind =]
lemma integralError_zero (z : ℕ → ℝ) : integralError z 0 = z 0 := by
  simp [integralError_def]

/-- Recursive update $\gamma_{k+1} = \gamma_k + z_{k+1}$ from Section 3. -/
theorem integralError_succ (z : ℕ → ℝ) (k : ℕ) :
    integralError z (k + 1) = integralError z k + z (k + 1) := by
  rw [integralError_def, integralError_def, Finset.sum_range_succ (n := k + 1)]

/-- Backward-difference derivative increment `z_k - z_{k-1}` with causal pre-horizon convention
`z_{-1} = 0` at `k = 0`. -/
def derivError (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 0
  | k + 1 => z (k + 1) - z k

@[simp, grind =]
lemma derivError_zero (z : ℕ → ℝ) : derivError z 0 = z 0 := rfl

@[simp, grind =]
lemma derivError_succ (z : ℕ → ℝ) (k : ℕ) : derivError z (k + 1) = z (k + 1) - z k := rfl

/-- Scalar PID regressor row vector $\Phi_k = [z_k, \gamma_k, z_k - z_{k-1}] \in \mathbb{R}^{1
\times 3}$ (Eq. `(13)`). -/
def pidRegressor (z : ℕ → ℝ) (k : ℕ) : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ match j with
    | 0 => z k
    | 1 => integralError z k
    | 2 => derivError z k

lemma pidRegressor_apply (z : ℕ → ℝ) (k : ℕ) (i : Fin 1) (j : Fin 3) :
    pidRegressor z k i j = match j with
      | 0 => z k
      | 1 => integralError z k
      | 2 => derivError z k := rfl

/-- PID controller gain vector $\theta = [K_P, K_I, K_D]^\top \in \mathbb{R}^3$ (Eq. `(13)`). -/
def pidGains (kp ki kd : ℝ) : Fin 3 → ℝ :=
  ![kp, ki, kd]

lemma pidGains_apply (kp ki kd : ℝ) (j : Fin 3) :
    pidGains kp ki kd j = (![kp, ki, kd] : Fin 3 → ℝ) j := rfl

/-- Adaptive PID control law `u_k = K_{P,k} z_k + K_{I,k} \gamma_k + K_{D,k} (z_k - z_{k-1})`
(Eq. `(11)`). -/
def pidControl (kp ki kd : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  kp * z k + ki * integralError z k + kd * derivError z k

lemma pidControl_def (kp ki kd : ℝ) (z : ℕ → ℝ) (k : ℕ) :
    pidControl kp ki kd z k = kp * z k + ki * integralError z k + kd * derivError z k := rfl

/-- Exact regressor factorization `(pidRegressor z k *ᵥ pidGains kp ki kd) 0 = pidControl kp ki kd
z k` ($u_k = \Phi_k \theta_k$, Eqs. `(11)` and `(13)`). -/
theorem pidControl_eq_regressor (kp ki kd : ℝ) (z : ℕ → ℝ) (k : ℕ) :
    (pidRegressor z k *ᵥ pidGains kp ki kd) 0 = pidControl kp ki kd z k := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pidRegressor_apply, pidGains_apply,
    pidControl_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end AdaptivePID

/-! ### 2. FIR Filter and Retrospective Performance Variable (Eqs. (14)–(15)) -/

section RetrospectiveFilter

variable {lZ lU lTheta : ℕ}

/-- Causal finite-impulse-response (FIR) filter $G_{\mathrm{f}}(\mathbf{q}) =
\sum_{i=1}^{n_{\mathrm{f}}} N_i \mathbf{q}^{-i}$ acting on a discrete-time vector sequence
`v : ℕ → Fin lU → ℝ` (with causal zero-padding for `k < i`):
`(firFilter N v) k = ∑ i ∈ Finset.Icc 1 nf, N i *ᵥ v (k - i)` (restricting to `i ≤ k` avoids
pre-horizon shifts). We represent the filter taps `i : Fin nf` corresponding to lag `i.1 + 1`. -/
def firFilter {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (v : ℕ → Fin lU → ℝ) (k : ℕ) : Fin lZ → ℝ :=
  ∑ i : Fin nf, if i.1 + 1 ≤ k then N i *ᵥ v (k - (i.1 + 1)) else 0

lemma firFilter_def {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (v : ℕ → Fin lU → ℝ) (k : ℕ) :
    firFilter N v k = ∑ i : Fin nf, if i.1 + 1 ≤ k then N i *ᵥ v (k - (i.1 + 1)) else 0 := rfl

/-- Causal zero initialization `firFilter N v 0 = 0` at `k = 0`. -/
@[simp, grind =]
theorem firFilter_zero {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (v : ℕ → Fin lU → ℝ) : firFilter N v 0 = 0 := by
  rw [firFilter_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · cases h
  · rfl

/-- Single-tap vector FIR evaluation at `k + 1` for $G_{\mathrm{f}}(\mathbf{q}) = N_0 / \mathbf{q}$.
-/
theorem firFilter_oneTap (N₀ : Matrix (Fin lZ) (Fin lU) ℝ)
    (v : ℕ → Fin lU → ℝ) (k : ℕ) :
    firFilter (fun _ : Fin 1 ↦ N₀) v (k + 1) = N₀ *ᵥ v k := by
  simp only [firFilter_def, Fin.sum_univ_one, Fin.val_zero, zero_add,
    Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ↓reduceIte]

/-- Additivity of the causal FIR filter `firFilter`. -/
theorem firFilter_add {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (v₁ v₂ : ℕ → Fin lU → ℝ) (k : ℕ) :
    firFilter N (fun t ↦ v₁ t + v₂ t) k = firFilter N v₁ k + firFilter N v₂ k := by
  simp only [firFilter_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [Matrix.mulVec_add]
  · simp only [add_zero]

/-- Subtraction linearity of the causal FIR filter `firFilter`. -/
theorem firFilter_sub {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (v₁ v₂ : ℕ → Fin lU → ℝ) (k : ℕ) :
    firFilter N (fun t ↦ v₁ t - v₂ t) k = firFilter N v₁ k - firFilter N v₂ k := by
  simp only [firFilter_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [Matrix.mulVec_sub]
  · simp only [sub_zero]

/-- Filtered matrix regressor $\Phi_{\mathrm{f}, k} = G_{\mathrm{f}}(\mathbf{q}) \Phi_k \in
\mathbb{R}^{l_z \times l_\theta}$ from Proposition 1. -/
def filteredRegressor {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) : Matrix (Fin lZ) (Fin lTheta) ℝ :=
  ∑ i : Fin nf, if i.1 + 1 ≤ k then N i * Φ (k - (i.1 + 1)) else 0

lemma filteredRegressor_def {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) :
    filteredRegressor N Φ k =
      ∑ i : Fin nf, if i.1 + 1 ≤ k then N i * Φ (k - (i.1 + 1)) else 0 := rfl

/-- Causal zero initialization `filteredRegressor N Φ 0 = 0` at `k = 0`. -/
@[simp, grind =]
theorem filteredRegressor_zero {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) : filteredRegressor N Φ 0 = 0 := by
  rw [filteredRegressor_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · cases h
  · rfl

/-- Filtered control sequence $u_{\mathrm{f}, k} = G_{\mathrm{f}}(\mathbf{q}) u_k$. -/
def filteredControl {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) : Fin lZ → ℝ :=
  firFilter N u k

lemma filteredControl_def {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) :
    filteredControl N u k = firFilter N u k := rfl

/-- Causal zero initialization `filteredControl N u 0 = 0` at `k = 0`. -/
@[simp, grind =]
theorem filteredControl_zero {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (u : ℕ → Fin lU → ℝ) : filteredControl N u 0 = 0 :=
  firFilter_zero N u

/-- Single-tap filtered control evaluation at `k + 1` for $G_{\mathrm{f}}(\mathbf{q}) =
N_0 / \mathbf{q}$. -/
theorem filteredControl_oneTap (N₀ : Matrix (Fin lZ) (Fin lU) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) :
    filteredControl (fun _ : Fin 1 ↦ N₀) u (k + 1) = N₀ *ᵥ u k :=
  firFilter_oneTap N₀ u k

/-- Crucial FIR linearity bridge: `G_f(q) (Φ_k θ) = Φ_{f,k} θ` for any time-invariant
parameter vector `θ : Fin lTheta → ℝ`. -/
theorem firFilter_mulVec_const {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (θ : Fin lTheta → ℝ) (k : ℕ) :
    firFilter N (fun t ↦ Φ t *ᵥ θ) k = filteredRegressor N Φ k *ᵥ θ := by
  rw [firFilter_def, filteredRegressor_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [Matrix.mulVec_mulVec]
  · simp only [Matrix.zero_mulVec]

/-- Single-tap specialization $n_{\mathrm{f}} = 1$ with coefficient $N_1 = N_0$ (used in
Section 4, where $G_{\mathrm{f}}(\mathbf{q}) = N_1 / \mathbf{q}$). -/
theorem filteredRegressor_oneTap {lZ lU lTheta : ℕ} (N₀ : Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) :
    filteredRegressor (fun _ : Fin 1 ↦ N₀) Φ (k + 1) = N₀ * Φ k := by
  simp only [filteredRegressor_def, Fin.sum_univ_one, Fin.val_zero, zero_add,
    Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ↓reduceIte]

/-- Retrospective performance variable $\hat{z}_k(\theta) = z_k + G_{\mathrm{f}}(\mathbf{q})
(\Phi_k \theta - u_k)$ (Eq. `(14)`). -/
def retrospectiveVar {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) (θ : Fin lTheta → ℝ) : Fin lZ → ℝ :=
  z k + firFilter N (fun t ↦ Φ t *ᵥ θ - u t) k

lemma retrospectiveVar_def {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) (θ : Fin lTheta → ℝ) :
    retrospectiveVar N z Φ u k θ = z k + firFilter N (fun t ↦ Φ t *ᵥ θ - u t) k := rfl

/-- Affine decomposition $\hat{z}_k(\theta) = \Phi_{\mathrm{f}, k} \theta - (u_{\mathrm{f}, k}
- z_k)$, linking Eq. `(14)` to the linear-regression residual in `Matrix.rlsCost`. -/
theorem retrospectiveVar_eq_filtered {nf : ℕ} (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) (θ : Fin lTheta → ℝ) :
    retrospectiveVar N z Φ u k θ =
      filteredRegressor N Φ k *ᵥ θ - (filteredControl N u k - z k) := by
  rw [retrospectiveVar_def, firFilter_sub, firFilter_mulVec_const, ← filteredControl_def]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end RetrospectiveFilter

/-! ### 3. Retrospective Cost Optimization and Proposition 1 (Eqs. (16)–(20)) -/

section Proposition1

variable {lZ lU lTheta nf : ℕ}

/-- Retrospective cost function $J_k(\theta) = \sum_{i=0}^k \hat{z}_i(\theta)^\top R_z
\hat{z}_i(\theta) + (\theta - \theta_0)^\top P_0^{-1} (\theta - \theta_0)$ (Eq. `(16)`). -/
noncomputable def retrospectiveCost (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ)
    (k : ℕ) (θ : Fin lTheta → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1),
      retrospectiveVar N z Φ u i θ ⬝ᵥ (Rz *ᵥ retrospectiveVar N z Φ u i θ)) +
    (θ - θ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (θ - θ₀))

lemma retrospectiveCost_def (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ)
    (k : ℕ) (θ : Fin lTheta → ℝ) :
    retrospectiveCost P₀ Rz θ₀ N z Φ u k θ =
      (∑ i ∈ Finset.range (k + 1),
          retrospectiveVar N z Φ u i θ ⬝ᵥ (Rz *ᵥ retrospectiveVar N z Φ u i θ)) +
        (θ - θ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (θ - θ₀)) := rfl

/-- Exact bridge equating the RCAC retrospective cost `retrospectiveCost` to
`Matrix.rlsCost` with filtered regressor `Φ_{f, i}` and target `u_{f, i} - z_i`. -/
theorem retrospectiveCost_eq_rlsCost (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ)
    (k : ℕ) (θ : Fin lTheta → ℝ) :
    retrospectiveCost P₀ Rz θ₀ N z Φ u k θ =
      Matrix.rlsCost P₀ θ₀ (filteredRegressor N Φ) (fun _ ↦ Rz)
        (fun i ↦ filteredControl N u i - z i) (k + 1) θ := by
  rw [retrospectiveCost_def, Matrix.rlsCost_def, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [retrospectiveVar_eq_filtered]

/-- Nonnegativity of `retrospectiveCost` whenever `P₀.PosDef` and `Rz.PosDef`. -/
theorem retrospectiveCost_nonneg {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (θ₀ : Fin lTheta → ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) (θ : Fin lTheta → ℝ) :
    0 ≤ retrospectiveCost P₀ Rz θ₀ N z Φ u k θ := by
  rw [retrospectiveCost_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) ?_
  · simpa only [star_trivial] using hRz.posSemidef.dotProduct_mulVec_nonneg _
  · simpa only [star_trivial] using hP₀.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- Recursive RCAC covariance matrix $P_k$ updated by Eq. `(19)` (`Matrix.rlsCovSeq` with
$\Phi_{\mathrm{f}, k}$). -/
noncomputable def rcacCov (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) : Matrix (Fin lTheta) (Fin lTheta) ℝ :=
  Matrix.rlsCovSeq P₀ (filteredRegressor N Φ) (fun _ ↦ Rz) k

@[simp, grind =]
lemma rcacCov_zero (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) :
    rcacCov P₀ Rz N Φ 0 = P₀ := rfl

lemma rcacCov_succ (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) :
    rcacCov P₀ Rz N Φ (k + 1) =
      rcacCov P₀ Rz N Φ k -
        rcacCov P₀ Rz N Φ k * (filteredRegressor N Φ k)ᵀ *
          (Rz⁻¹ + filteredRegressor N Φ k * rcacCov P₀ Rz N Φ k * (filteredRegressor N Φ k)ᵀ)⁻¹ *
          filteredRegressor N Φ k * rcacCov P₀ Rz N Φ k := rfl

/-- Causal step-`1` covariance preservation $P_1 = P_0$ under any causal FIR filter (since
$\Phi_{\mathrm{f}, 0} = 0$). -/
@[simp, grind =]
theorem rcacCov_one (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) :
    rcacCov P₀ Rz N Φ 1 = P₀ := by
  rw [rcacCov_succ, rcacCov_zero, filteredRegressor_zero, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero]

/-- Recursive RCAC gain update $\theta_k$ defined by Eq. `(18)` (`Matrix.rlsThetaSeq` with
$\Phi_{\mathrm{f}, k}$ and $u_{\mathrm{f}, k} - z_k$). -/
noncomputable def rcacTheta (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ) (k : ℕ) :
    Fin lTheta → ℝ :=
  Matrix.rlsThetaSeq P₀ θ₀ (filteredRegressor N Φ) (fun _ ↦ Rz)
    (fun i ↦ filteredControl N u i - z i) k

@[simp, grind =]
lemma rcacTheta_zero (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ) :
    rcacTheta P₀ Rz θ₀ N z Φ u 0 = θ₀ := rfl

/-- One-step parameter recursion matching Eq. `(18)` of Proposition 1:
$\theta_{k+1} = \theta_k - P_{k+1} \Phi_{\mathrm{f}, k}^\top R_z (z_k + \Phi_{\mathrm{f}, k}
\theta_k - u_{\mathrm{f}, k})$. -/
theorem rcacTheta_succ (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ) (k : ℕ) :
    rcacTheta P₀ Rz θ₀ N z Φ u (k + 1) =
      rcacTheta P₀ Rz θ₀ N z Φ u k -
        rcacCov P₀ Rz N Φ (k + 1) *ᵥ
          ((filteredRegressor N Φ k)ᵀ *ᵥ
            (Rz *ᵥ (z k + filteredRegressor N Φ k *ᵥ rcacTheta P₀ Rz θ₀ N z Φ u k -
              filteredControl N u k))) := by
  rw [rcacTheta, Matrix.rlsThetaSeq_succ]
  refine congrArg (rcacTheta P₀ Rz θ₀ N z Φ u k - ·)
    (congrArg (rcacCov P₀ Rz N Φ (k + 1) *ᵥ ·)
      (congrArg ((filteredRegressor N Φ k)ᵀ *ᵥ ·)
        (congrArg (Rz *ᵥ ·) ?_)))
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, rcacTheta]
  ring

/-- Causal step-`1` gain preservation $\theta_1 = \theta_0$ under any causal FIR filter (since
$\Phi_{\mathrm{f}, 0} = 0$). -/
@[simp, grind =]
theorem rcacTheta_one (P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ)
    (Rz : Matrix (Fin lZ) (Fin lZ) ℝ) (θ₀ : Fin lTheta → ℝ)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ) (z : ℕ → Fin lZ → ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (u : ℕ → Fin lU → ℝ) :
    rcacTheta P₀ Rz θ₀ N z Φ u 1 = θ₀ := by
  rw [rcacTheta_succ, rcacTheta_zero, filteredRegressor_zero, Matrix.transpose_zero]
  simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, sub_zero]

/-- Positive definiteness of every RCAC covariance matrix $P_k$ (`k ≥ 0`) when $P_0 \succ 0$ and
$R_z \succ 0$. -/
theorem rcacCov_posDef {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) :
    (rcacCov P₀ Rz N Φ k).PosDef :=
  Matrix.rlsCovSeq_posDef hP₀ (fun _ ↦ hRz) k

/-- Positive definiteness of the innovation capacitance matrix
$R_z^{-1} + \Phi_{\mathrm{f}, k} P_k \Phi_{\mathrm{f}, k}^\top$ in Eq. `(19)` for all $k \ge
0$. -/
theorem rcacCapacitance_posDef {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ) (k : ℕ) :
    (Rz⁻¹ + filteredRegressor N Φ k * rcacCov P₀ Rz N Φ k * (filteredRegressor N Φ k)ᵀ).PosDef :=
  Matrix.rlsCovSeq_capacitance_posDef hP₀ (fun _ ↦ hRz) k

/-- Global completion-of-squares identity for the retrospective cost $J_k(\theta)$ around
`rcacTheta ... (k + 1)`. -/
theorem retrospectiveCost_completion {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (θ₀ : Fin lTheta → ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) (θ : Fin lTheta → ℝ) :
    retrospectiveCost P₀ Rz θ₀ N z Φ u k θ =
      retrospectiveCost P₀ Rz θ₀ N z Φ u k (rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) +
        (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) ⬝ᵥ
          ((rcacCov P₀ Rz N Φ (k + 1))⁻¹ *ᵥ
            (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1))) := by
  rw [retrospectiveCost_eq_rlsCost, retrospectiveCost_eq_rlsCost]
  exact Matrix.rlsCost_eq_quad_add_min θ₀ _ hP₀ (fun _ ↦ hRz) (k + 1) θ

/-- Global minimality of `rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)` for the retrospective cost `J_k`. -/
theorem rcacTheta_succ_isMinOn {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (θ₀ : Fin lTheta → ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) :
    IsMinOn (retrospectiveCost P₀ Rz θ₀ N z Φ u k) Set.univ
      (rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) := by
  intro θ _
  change retrospectiveCost P₀ Rz θ₀ N z Φ u k (rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) ≤
    retrospectiveCost P₀ Rz θ₀ N z Φ u k θ
  rw [retrospectiveCost_completion hP₀ hRz θ₀ N z Φ u k θ]
  have hquad : 0 ≤ (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) ⬝ᵥ
      ((rcacCov P₀ Rz N Φ (k + 1))⁻¹ *ᵥ
        (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1))) := by
    simpa only [star_trivial] using
      (rcacCov_posDef hP₀ hRz N Φ (k + 1)).inv.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Any global minimizer of `retrospectiveCost` at horizon `k` equals `rcacTheta ... (k + 1)`.
-/
theorem eq_rcacTheta_succ_of_isMinOn {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (θ₀ : Fin lTheta → ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) {θ : Fin lTheta → ℝ}
    (hθ : IsMinOn (retrospectiveCost P₀ Rz θ₀ N z Φ u k) Set.univ θ) :
    θ = rcacTheta P₀ Rz θ₀ N z Φ u (k + 1) := by
  have hle : retrospectiveCost P₀ Rz θ₀ N z Φ u k θ ≤
      retrospectiveCost P₀ Rz θ₀ N z Φ u k (rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) :=
    hθ (Set.mem_univ _)
  rw [retrospectiveCost_completion hP₀ hRz θ₀ N z Φ u k θ] at hle
  have hnonpos : (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) ⬝ᵥ
      ((rcacCov P₀ Rz N Φ (k + 1))⁻¹ *ᵥ
        (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1))) ≤ 0 := by linarith
  by_contra hne
  have hd : θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1) ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) ⬝ᵥ
      ((rcacCov P₀ Rz N Φ (k + 1))⁻¹ *ᵥ
        (θ - rcacTheta P₀ Rz θ₀ N z Φ u (k + 1))) := by
    simpa only [star_trivial] using
      (rcacCov_posDef hP₀ hRz N Φ (k + 1)).inv.dotProduct_mulVec_pos hd
  linarith

/-- **Proposition 1 (Section 3, `\label{eq:theta_minimizer_def}`–`\label{eq:P_update_noInverse}`)**:
Under $P_0 \succ 0$ and $R_z \succ 0$, for every $k \ge 0$, the retrospective cost $J_k$ admits a
unique global minimizer $\theta_{k+1} = \mathrm{argmin}_{\theta \in \mathbb{R}^{l_\theta}}
J_k(\theta)$, given recursively by `rcacTheta` and `rcacCov` (Eqs. `(18)–(19)`), with
strictly positive-definite covariance matrices $P_k, P_{k+1} \succ 0$ and capacitance
$R_z^{-1} + \Phi_{\mathrm{f}, k} P_k \Phi_{\mathrm{f}, k}^\top \succ 0$. -/
theorem rcac_unique_minimizer {P₀ : Matrix (Fin lTheta) (Fin lTheta) ℝ}
    {Rz : Matrix (Fin lZ) (Fin lZ) ℝ} (hP₀ : P₀.PosDef) (hRz : Rz.PosDef)
    (θ₀ : Fin lTheta → ℝ) (N : Fin nf → Matrix (Fin lZ) (Fin lU) ℝ)
    (z : ℕ → Fin lZ → ℝ) (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (u : ℕ → Fin lU → ℝ) (k : ℕ) :
    (∃! θStar : Fin lTheta → ℝ,
      IsMinOn (retrospectiveCost P₀ Rz θ₀ N z Φ u k) Set.univ θStar) ∧
      IsMinOn (retrospectiveCost P₀ Rz θ₀ N z Φ u k) Set.univ
        (rcacTheta P₀ Rz θ₀ N z Φ u (k + 1)) ∧
      (rcacCov P₀ Rz N Φ (k + 1)).PosDef ∧
      rcacTheta P₀ Rz θ₀ N z Φ u (k + 1) =
        rcacTheta P₀ Rz θ₀ N z Φ u k -
          rcacCov P₀ Rz N Φ (k + 1) *ᵥ
            ((filteredRegressor N Φ k)ᵀ *ᵥ
              (Rz *ᵥ (z k + filteredRegressor N Φ k *ᵥ rcacTheta P₀ Rz θ₀ N z Φ u k -
                filteredControl N u k))) := by
  refine ⟨⟨rcacTheta P₀ Rz θ₀ N z Φ u (k + 1),
      rcacTheta_succ_isMinOn hP₀ hRz θ₀ N z Φ u k,
      fun θ hθ ↦ eq_rcacTheta_succ_of_isMinOn hP₀ hRz θ₀ N z Φ u k hθ⟩,
    rcacTheta_succ_isMinOn hP₀ hRz θ₀ N z Φ u k,
    rcacCov_posDef hP₀ hRz N Φ (k + 1),
    rcacTheta_succ P₀ Rz θ₀ N z Φ u k⟩

/-- Adaptive control law update $u_{k+1} = \Phi_{k+1} \theta_{k+1}$ (Eq. `(20)`). -/
def rcacControlUpdate (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (θ : ℕ → Fin lTheta → ℝ) (k : ℕ) : Fin lU → ℝ :=
  Φ (k + 1) *ᵥ θ (k + 1)

lemma rcacControlUpdate_def (Φ : ℕ → Matrix (Fin lU) (Fin lTheta) ℝ)
    (θ : ℕ → Fin lTheta → ℝ) (k : ℕ) :
    rcacControlUpdate Φ θ k = Φ (k + 1) *ᵥ θ (k + 1) := rfl

end Proposition1

/-! ### 4. Intended-Domain 3-Parameter PID RCAC Witness -/

section Witness

/-- Concrete non-degenerate 3-parameter PID RCAC witness matching Section 4's nominal tuning
($P_0 = 10^{-5} I_3$, $R_z = [1]$, $N_1 = [1]$, $\theta_0 = 0$) with a nonzero tracking error
`z 0 = 100`, `z 1 = 100`: at step `k = 1` (the first active single-tap FIR step), `rcacCov` and
`rcacTheta` strictly reduce the retrospective cost `J_1` relative to `θ_0 = 0`, preserve SPD, and
yield a nontrivial minimizer `θ₂ ≠ θ₀`. -/
theorem rcac_pid_finThree_witness :
    let P₀ : Matrix (Fin 3) (Fin 3) ℝ := ((1e-5 : ℝ)) • 1
    let Rz : Matrix (Fin 1) (Fin 1) ℝ := 1
    let θ₀ : Fin 3 → ℝ := 0
    let N : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let zScalar : ℕ → ℝ := fun _ ↦ 100
    let z : ℕ → Fin 1 → ℝ := fun k _ ↦ zScalar k
    let Φ : ℕ → Matrix (Fin 1) (Fin 3) ℝ := fun k ↦ pidRegressor zScalar k
    let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    P₀.PosDef ∧ Rz.PosDef ∧
      (rcacCov P₀ Rz N Φ 1).PosDef ∧
      (rcacCov P₀ Rz N Φ 2).PosDef ∧
      IsMinOn (retrospectiveCost P₀ Rz θ₀ N z Φ u 1) Set.univ (rcacTheta P₀ Rz θ₀ N z Φ u 2) ∧
      retrospectiveCost P₀ Rz θ₀ N z Φ u 1 (rcacTheta P₀ Rz θ₀ N z Φ u 2) <
        retrospectiveCost P₀ Rz θ₀ N z Φ u 1 θ₀ := by
  intro P₀ Rz θ₀ N zScalar z Φ u
  have hP₀ : P₀.PosDef := (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul (by norm_num)
  have hRz : Rz.PosDef := Matrix.PosDef.one
  have hP1 : (rcacCov P₀ Rz N Φ 1).PosDef := rcacCov_posDef hP₀ hRz N Φ 1
  have hP2 : (rcacCov P₀ Rz N Φ 2).PosDef := rcacCov_posDef hP₀ hRz N Φ 2
  have hmin : IsMinOn (retrospectiveCost P₀ Rz θ₀ N z Φ u 1) Set.univ
      (rcacTheta P₀ Rz θ₀ N z Φ u 2) := rcacTheta_succ_isMinOn hP₀ hRz θ₀ N z Φ u 1
  have hstrict : retrospectiveCost P₀ Rz θ₀ N z Φ u 1 (rcacTheta P₀ Rz θ₀ N z Φ u 2) <
      retrospectiveCost P₀ Rz θ₀ N z Φ u 1 θ₀ := by
    let θTest : Fin 3 → ℝ := ![(-1e-3 : ℝ), 0, 0]
    have hle : retrospectiveCost P₀ Rz θ₀ N z Φ u 1 (rcacTheta P₀ Rz θ₀ N z Φ u 2) ≤
        retrospectiveCost P₀ Rz θ₀ N z Φ u 1 θTest := hmin (Set.mem_univ θTest)
    have hfilt0 : ∀ v : ℕ → Fin 1 → ℝ, firFilter N v 0 = 0 := fun v ↦ firFilter_zero N v
    have hu0 : filteredControl N u 1 = 0 := by
      rw [filteredControl_oneTap]
      exact Matrix.mulVec_zero _
    have hz0 : retrospectiveVar N z Φ u 0 θ₀ = fun _ ↦ (100 : ℝ) := by
      rw [retrospectiveVar_def, hfilt0, add_zero]
    have hz0T : retrospectiveVar N z Φ u 0 θTest = fun _ ↦ (100 : ℝ) := by
      rw [retrospectiveVar_def, hfilt0, add_zero]
    have hz1 : retrospectiveVar N z Φ u 1 θ₀ = fun _ ↦ (100 : ℝ) := by
      rw [retrospectiveVar_eq_filtered, filteredRegressor_oneTap, hu0]
      simp only [θ₀, Matrix.mulVec_zero, zero_sub, neg_neg, z, zScalar]
    have hΦf1 : filteredRegressor N Φ 1 = Φ 0 := by
      rw [filteredRegressor_oneTap, Matrix.one_mul]
    have hΦ0T : (Φ 0 *ᵥ θTest) 0 = -(1 / 10) := by
      simp only [Φ, pidRegressor_apply, zScalar, derivError_zero, integralError_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, θTest, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hz1T : retrospectiveVar N z Φ u 1 θTest = fun _ ↦ (999 / 10 : ℝ) := by
      ext i; fin_cases i
      rw [retrospectiveVar_eq_filtered, hΦf1, hu0]
      change (Φ 0 *ᵥ θTest) 0 - (0 - z 1 0) = 999 / 10
      rw [hΦ0T]
      dsimp only [z, zScalar]
      norm_num
    have hP₀inv : P₀⁻¹ = ((1e5 : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    have hcost0 : retrospectiveCost P₀ Rz θ₀ N z Φ u 1 θ₀ = 20000 := by
      rw [retrospectiveCost_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, hz0, hz1, hP₀inv]
      simp only [θ₀, sub_self, Matrix.mulVec_zero, Rz, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one]
      norm_num
    have hcostT : retrospectiveCost P₀ Rz θ₀ N z Φ u 1 θTest =
        (100 : ℝ) ^ 2 + (999 / 10 : ℝ) ^ 2 + (1e5 : ℝ) * (-1e-3 : ℝ) ^ 2 := by
      rw [retrospectiveCost_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, hz0T, hz1T, hP₀inv]
      simp only [Rz, θ₀, sub_zero, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct,
        Fin.sum_univ_one, Fin.sum_univ_three, θTest, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    linarith
  exact ⟨hP₀, hRz, hP1, hP2, hmin, hstrict⟩

end Witness

end Papers.arxiv_2506_08157
