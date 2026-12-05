module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Zhang, Wandi Ding, Huaiping Zhu,
   "Universal differential equations for optimal control problems and its application on cancer
   therapy", arXiv:2504.16035, https://arxiv.org/abs/2504.16035. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2504_16035.NeuralNetBackprop

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Optimal Control via Universal Differential Equations and Pontryagin's Principle

Formalization of Section 3 of Wenjing Zhang, Wandi Ding, and Huaiping
Zhu, *Universal differential equations for optimal control problems and its application on cancer
therapy* (`arXiv:2504.16035`):

- Continuous-time optimal control objective (`\eqref{eqn_NN13}` at line 243), terminal payoff
  Bolza formulation, neural-network control parameterization `u(t) = NN(t, p)`
  (`\eqref{eqn_NN24}`–`\eqref{eqn_NN26}`), and equivalence of the control Hamiltonian with
  `Dynamics.pontryaginHamiltonian` (`PaperLib.Optimization.Control.MaximumPrinciple.Basic`).
- Exact adjoint sensitivity gradient derivation (`\eqref{eqn_NN27}`, `\eqref{eqn_NN28}`,
  `\eqref{eqn_NN20}`) via Leibniz differentiation under the integral sign and integration by parts.
- Backward adjoint differential equation (`\eqref{eqn_NN21}`), terminal transversality condition
  `\lambda(t_1) = 0` (`\eqref{eqn_NN22}`), and integral first-order stationarity at optimal
  network parameters (`\eqref{eqn_NN23}`).
- Sharp repaired Pontryagin Minimum Principle (`\eqref{eqn_NN31}` and Theorem 1) under convexity
  of the parameterized Hamiltonian and global Bolza optimality via
  `Dynamics.bolzaCost_le_of_pontryagin_free_endpoint`.
- Compiling counterexamples on concrete 1-state, 1-control systems exhibiting the three
  discrepancies in the compiled source's presentation of `\eqref{eqn_NN22}`, `\eqref{eqn_NN31}`,
  and Theorem 1.

## Main declarations

- `Papers.arxiv_2504_16035.nnTimeInput`, `Papers.arxiv_2504_16035.nnControl`: neural network
  control parameterization `u(t) = NN(t, p)` (`\eqref{eqn_NN24}`).
- `Papers.arxiv_2504_16035.controlHamiltonian`,
  `Papers.arxiv_2504_16035.controlHamiltonian_eq_pontryaginHamiltonian`: control Hamiltonian and
  bridge to `Dynamics.pontryaginHamiltonian`.
- `Papers.arxiv_2504_16035.ude_adjoint_sensitivity_identity`,
  `Papers.arxiv_2504_16035.ude_gradient_eq_integral_hamiltonian_deriv`,
  `Papers.arxiv_2504_16035.ude_stationary_integral_optimality`: variational sensitivity identity
  and integral stationarity (`\eqref{eqn_NN27}`, `\eqref{eqn_NN28}`, `\eqref{eqn_NN20}`,
  `\eqref{eqn_NN21}`, `\eqref{eqn_NN23}`).
- `Papers.arxiv_2504_16035.ude_pointwise_pmp_of_stationarity_and_convexity`,
  `Papers.arxiv_2504_16035.ude_global_bolza_optimality_of_pointwise_pmp`,
  `Papers.arxiv_2504_16035.ude_coordinate_bolza_optimality_of_pmp`: repaired Pontryagin
  Minimum Principle and global Bolza sufficiency (Theorem 1).
- `Papers.arxiv_2504_16035.counterexample_theorem1_inequality_direction`,
  `Papers.arxiv_2504_16035.counterexample_pointwise_stationarity_and_pmp`,
  `Papers.arxiv_2504_16035.counterexample_identically_zero_adjoint`: counterexamples to the
  unrepaired statements in Section 3.3.

## Source correspondence

- `A_OP_Mar2025.tex`:
  - `\eqref{eqn_NN13}` (line 243), `\eqref{eqn_NN24}`–`\eqref{eqn_NN26}`: `nnTimeInput`,
    `nnControl`, `controlObjective`, `bolzaControlObjective`, `IsControlledTrajectory`.
  - `\eqref{eqn_NN27}`, `\eqref{eqn_NN28}`, `\eqref{eqn_NN20}`: `hamiltonian_param_chain_rule`,
    `ude_adjoint_sensitivity_identity`, `leibniz_intervalIntegral_hasDerivAt`.
  - `\eqref{eqn_NN21}`, `\eqref{eqn_NN22}`, `\eqref{eqn_NN23}`: `IsAdjointOde`,
    `ude_gradient_eq_integral_hamiltonian_deriv`, `ude_stationary_integral_optimality`.
  - `\eqref{eqn_NN31}`, Theorem 1 (`\label{proofOCasDNN}`, lines 352–362):
    `ude_pointwise_pmp_of_stationarity_and_convexity`,
    `ude_global_bolza_optimality_of_pointwise_pmp`,
    `ude_coordinate_bolza_optimality_of_pmp`.

## Formalization Notes

1. In `\eqref{eqn_NN22}` (line 338), the terminal transversality condition is printed as
   `\lambda(t) = 0` rather than `\lambda(t_1) = 0`; see
   `counterexample_identically_zero_adjoint`.
2. In `\eqref{eqn_NN31}` (line 348), pointwise vanishing `\partial_{p_r} H(t) = 0` is inferred
   from the integral stationarity condition `\int_{t_0}^{t_1} \partial_{p_r} H(t)\,dt = 0`
   (`\eqref{eqn_NN23}`); see `counterexample_pointwise_stationarity_and_pmp`.
3. In Theorem 1 (line 355), for the minimization problem `\min_u \int_{t_0}^{t_1} f\,dt` with
   `H = f + \lambda \cdot g` and `\lambda' = -\nabla_y H`, the inequality is printed as
   `H(t, y^*(t), u, \lambda(t)) \le H(t, y^*(t), u^*(t), \lambda(t))` rather than the minimum
   inequality `H(t, y^*(t), u^*(t), \lambda(t)) \le H(t, y^*(t), u, \lambda(t))` (which moreover
   requires pointwise stationarity and convexity in `p`); see
   `counterexample_theorem1_inequality_direction` and
   `counterexample_pointwise_stationarity_and_pmp`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16035

open MeasureTheory Set NeuralNetwork

/-! ### Neural network control parameterization and control Hamiltonian -/

section ControlHamiltonian

/-- Replicated time input vector `a^{(1)} = (t, \dots, t)^T ∈ ℝ^m`. -/
def nnTimeInput (m : ℕ) (t : ℝ) : Fin m → ℝ :=
  fun _ ↦ t

@[simp, grind =]
lemma nnTimeInput_apply (m : ℕ) (t : ℝ) (i : Fin m) : nnTimeInput m t i = t := rfl

/-- Neural-network control law `u(t) = NN(t, p)` evaluated at the replicated time input
`nnTimeInput net.inDim t` (`\eqref{eqn_NN24}`). -/
def nnControl (net : ANN) (σ σ_out : ℝ → ℝ) (t : ℝ) : Fin net.outDim → ℝ :=
  realizeWithFinalAct net σ σ_out (nnTimeInput net.inDim t)

lemma nnControl_def (net : ANN) (σ σ_out : ℝ → ℝ) (t : ℝ) :
    nnControl net σ σ_out t = realizeWithFinalAct net σ σ_out (nnTimeInput net.inDim t) := rfl

/-- Continuity of `t ↦ nnControl net σ σ_out t` when `σ` and `σ_out` are continuous. -/
theorem continuous_nnControl (net : ANN) {σ σ_out : ℝ → ℝ}
    (hσ : Continuous σ) (hσ_out : Continuous σ_out) :
    Continuous (nnControl net σ σ_out) :=
  (continuous_realizeWithFinalAct net hσ hσ_out).comp (continuous_pi fun _ ↦ continuous_id)

/-- Pontryagin control Hamiltonian `H(t, y, u, \lambda) = f(t, y, u) + \lambda \cdot g(t, y, u)`
in coordinate space `Fin n → ℝ` (Theorem 1, line 359). -/
def controlHamiltonian {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (t : ℝ) (y : Fin n → ℝ) (u : Fin m → ℝ) (lam : Fin n → ℝ) : ℝ :=
  f t y u + ∑ i : Fin n, lam i * g t y u i

lemma controlHamiltonian_def {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (t : ℝ) (y : Fin n → ℝ) (u : Fin m → ℝ) (lam : Fin n → ℝ) :
    controlHamiltonian f g t y u lam = f t y u + ∑ i : Fin n, lam i * g t y u i := rfl

/-- Exact identification of `controlHamiltonian` with `Dynamics.pontryaginHamiltonian` on the
canonical Euclidean Hilbert space `EuclideanSpace ℝ (Fin n)`. -/
theorem controlHamiltonian_eq_pontryaginHamiltonian {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (t : ℝ) (y : Fin n → ℝ) (u : Fin m → ℝ) (lam : Fin n → ℝ) :
    controlHamiltonian f g t y u lam =
      Dynamics.pontryaginHamiltonian
        (fun s (x : EuclideanSpace ℝ (Fin n)) v ↦ WithLp.toLp 2 (g s (WithLp.ofLp x) v))
        (fun s (x : EuclideanSpace ℝ (Fin n)) v ↦ f s (WithLp.ofLp x) v)
        t (WithLp.toLp 2 y) (WithLp.toLp 2 lam) u := by
  simp [controlHamiltonian, Dynamics.pontryaginHamiltonian_apply, PiLp.inner_apply, mul_comm]

/-- Running-cost optimal control objective `ℒ(u) = \int_{t_0}^{t_1} f(t, y(t), u(t))\,dt`
(`\eqref{eqn_NN13}` at line 243). -/
noncomputable def controlObjective {n m : ℕ} (t₀ t₁ : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (y : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in t₀..t₁, f t (y t) (u t)

/-- Bolza optimal control objective `\int_{t_0}^{t_1} f(t, y(t), u(t))\,dt + \phi(y(t_1))`
(line 246). -/
noncomputable def bolzaControlObjective {n m : ℕ} (t₀ t₁ : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (φ : (Fin n → ℝ) → ℝ)
    (y : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  controlObjective t₀ t₁ f y u + φ (y t₁)

/-- State trajectory `y` solves `y'(t) = g(t, y(t), u(t))` on `[t_0, t_1]` with `y(t_0) = y_0`
(`\eqref{eqn_NN13}` at line 243). -/
def IsControlledTrajectory {n m : ℕ} (t₀ t₁ : ℝ)
    (g : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (y₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ) : Prop :=
  y t₀ = y₀ ∧ ∀ t ∈ Icc t₀ t₁, HasDerivAt y (g t (y t) (u t)) t

end ControlHamiltonian

/-! ### Adjoint sensitivity gradient identity (`\eqref{eqn_NN27}`–`\eqref{eqn_NN20}`) -/

section AdjointSensitivity

/-- Chain-rule transpose identity for `\lambda(t) \cdot (dg / dp_r)` (`\eqref{eqn_NN28}`,
lines 303–316):
`\sum_k \lambda_k (\sum_j (\partial g_k / \partial y_j) y_{p,j} + \partial_{p_r} g_k) =`
`\sum_j (\sum_k \lambda_k (\partial g_k / \partial y_j)) y_{p,j}`
`+ \sum_k \lambda_k \partial_{p_r} g_k`.
-/
theorem hamiltonian_param_chain_rule {n : ℕ}
    (lam : Fin n → ℝ) (dg_dy : Matrix (Fin n) (Fin n) ℝ)
    (y_p dg_dp : Fin n → ℝ) :
    ∑ k : Fin n, lam k * ((∑ j : Fin n, dg_dy k j * y_p j) + dg_dp k) =
      (∑ j : Fin n, (∑ k : Fin n, lam k * dg_dy k j) * y_p j) +
        ∑ k : Fin n, lam k * dg_dp k := by
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Leibniz differentiation under the interval integral on `[t_0, t_1]` (`t_0 ≤ t_1`): if
`F : ℝ → ℝ → ℝ` has `p`-derivative `dF_dp t p` for `p ∈ Metric.ball p₀ ε` and `t ∈ [t_0, t_1]`,
dominated by an integrable bound `B : ℝ → ℝ` on `[t_0, t_1]`, then
`p ↦ \int_{t_0}^{t_1} F(t, p)\,dt` has derivative `\int_{t_0}^{t_1} dF_dp(t, p_0)\,dt` at `p_0`. -/
theorem leibniz_intervalIntegral_hasDerivAt {t₀ t₁ p₀ ε : ℝ}
    (ht : t₀ ≤ t₁) (hε : 0 < ε)
    {F dF_dp : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hF_meas : ∀ᶠ p in nhds p₀, AEStronglyMeasurable (fun t ↦ F t p) (volume.restrict (Ioc t₀ t₁)))
    (hF_int : IntervalIntegrable (fun t ↦ F t p₀) volume t₀ t₁)
    (hdF_meas : AEStronglyMeasurable (fun t ↦ dF_dp t p₀) (volume.restrict (Ioc t₀ t₁)))
    (h_bound : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), ∀ p ∈ Metric.ball p₀ ε, ‖dF_dp t p‖ ≤ B t)
    (hB_int : IntervalIntegrable B volume t₀ t₁)
    (h_diff : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁),
      ∀ p ∈ Metric.ball p₀ ε, HasDerivAt (fun q ↦ F t q) (dF_dp t p) p) :
    HasDerivAt (fun p ↦ ∫ t in t₀..t₁, F t p) (∫ t in t₀..t₁, dF_dp t p₀) p₀ := by
  simp only [intervalIntegral.integral_of_le ht]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p₀ hε) hF_meas
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hF_int)
    hdF_meas h_bound
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hB_int)
    h_diff).2

/-- **Exact Adjoint Sensitivity Gradient Identity** (`\eqref{eqn_NN27}` and `\eqref{eqn_NN20}`,
lines 284–326). Let `t_0 ≤ t_1`, let `y_p : ℝ → (Fin n → ℝ)` be continuous on `[t_0, t_1]` with
initial condition `y_p(t_0) = 0` and linearized state sensitivity derivative
`y_p'(t) = D_y g(t) y_p(t) + \partial_{p_r} g(t)` on `(t_0, t_1)`, and let `\lambda : ℝ → Fin n → ℝ`
be continuous on `[t_0, t_1]` with derivative `\lambda'(t)` on `(t_0, t_1)`. Then:
```
\int_{t_0}^{t_1} (\nabla_y f(t) \cdot y_p(t) + \partial_{p_r} f(t)) dt
  = \int_{t_0}^{t_1} (\nabla_y f(t) + \lambda'(t) + (D_y g(t))^T \lambda(t)) \cdot y_p(t) dt
    + \int_{t_0}^{t_1} (\partial_{p_r} f(t) + \lambda(t) \cdot \partial_{p_r} g(t)) dt
    - \lambda(t_1) \cdot y_p(t_1).
```
-/
theorem ude_adjoint_sensitivity_identity {n : ℕ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {df_dp : ℝ → ℝ}
    {df_dy dg_dp lam lam' y_p : ℝ → Fin n → ℝ}
    {dg_dy : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hyp_init : y_p t₀ = 0)
    (hyp_cont : ContinuousOn y_p (Icc t₀ t₁))
    (hlam_cont : ContinuousOn lam (Icc t₀ t₁))
    (hyp_deriv : ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt y_p (fun k ↦ (∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k) t)
    (hlam_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt lam (lam' t) t)
    (hint_lhs : IntervalIntegrable
      (fun t ↦ (∑ j : Fin n, df_dy t j * y_p t j) + df_dp t) volume t₀ t₁)
    (hint_adj : IntervalIntegrable
      (fun t ↦ ∑ j : Fin n,
        (df_dy t j + lam' t j + ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j)
      volume t₀ t₁)
    (hint_ctrl : IntervalIntegrable
      (fun t ↦ df_dp t + ∑ k : Fin n, lam t k * dg_dp t k) volume t₀ t₁)
    (hint_ibp : IntervalIntegrable
      (fun t ↦ ∑ k : Fin n,
        (lam' t k * y_p t k +
          lam t k * ((∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k)))
      volume t₀ t₁) :
    (∫ t in t₀..t₁, ((∑ j : Fin n, df_dy t j * y_p t j) + df_dp t)) =
      (∫ t in t₀..t₁, ∑ j : Fin n,
        (df_dy t j + lam' t j + ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j) +
      (∫ t in t₀..t₁, (df_dp t + ∑ k : Fin n, lam t k * dg_dp t k)) -
      ∑ j : Fin n, lam t₁ j * y_p t₁ j := by
  have hibp_deriv : ∀ t ∈ Ioo t₀ t₁ \ (∅ : Set ℝ),
      HasDerivAt (fun s ↦ ∑ k : Fin n, lam s k * y_p s k)
        (∑ k : Fin n,
          (lam' t k * y_p t k +
            lam t k * ((∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k))) t := by
    intro t ht
    have ht' : t ∈ Ioo t₀ t₁ := ht.1
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_pi.mp (hlam_deriv t ht') k).mul (hasDerivAt_pi.mp (hyp_deriv t ht') k))
  have hibp_cont : ContinuousOn (fun s ↦ ∑ k : Fin n, lam s k * y_p s k) (uIcc t₀ t₁) := by
    rw [uIcc_of_le ht]
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using continuousOn_const)
      fun k s hk ih ↦ ?_
    simp only [Finset.sum_insert hk]
    exact ((continuousOn_pi.mp hlam_cont k).mul (continuousOn_pi.mp hyp_cont k)).add ih
  have hibp_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (F := ∅) hibp_cont (by simpa [min_eq_left ht, max_eq_right ht] using hibp_deriv) hint_ibp
  simp only [hyp_init, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at hibp_eq
  have hsum_int := intervalIntegral.integral_add hint_lhs hint_ibp
  rw [hibp_eq] at hsum_int
  have hpoint : ∀ t : ℝ,
      ((∑ j : Fin n, df_dy t j * y_p t j) + df_dp t) +
        (∑ k : Fin n, (lam' t k * y_p t k +
          lam t k * ((∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k))) =
      (∑ j : Fin n, (df_dy t j + lam' t j + ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j) +
        (df_dp t + ∑ k : Fin n, lam t k * dg_dp t k) := by
    intro t
    have hchain := hamiltonian_param_chain_rule (lam t) (dg_dy t) (y_p t) (dg_dp t)
    simp_rw [Finset.sum_add_distrib] at hchain ⊢
    simp_rw [add_mul, Finset.sum_add_distrib]
    linarith
  have h_eq : (∫ t in t₀..t₁, ((∑ j : Fin n, df_dy t j * y_p t j) + df_dp t)) +
      ∑ k : Fin n, lam t₁ k * y_p t₁ k =
      (∫ t in t₀..t₁, ∑ j : Fin n,
        (df_dy t j + lam' t j + ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j) +
      (∫ t in t₀..t₁, (df_dp t + ∑ k : Fin n, lam t k * dg_dp t k)) := by
    rw [← hsum_int, ← intervalIntegral.integral_add hint_adj hint_ctrl]
    refine intervalIntegral.integral_congr fun t _ ↦ hpoint t
  linarith

end AdjointSensitivity

/-! ### Adjoint equation, transversality, and integral optimality
(`\eqref{eqn_NN21}`–`\eqref{eqn_NN23}`) -/

section AdjointAndOptimality

/-- Backward adjoint differential equation (`\eqref{eqn_NN21}`, line 333):
`\lambda'_j(t) = -(\partial_{y_j} f(t) + \sum_k \lambda_k(t) \partial_{y_j} g_k(t))`. -/
def IsAdjointOde {n : ℕ} (t₀ t₁ : ℝ)
    (df_dy : ℝ → Fin n → ℝ) (dg_dy : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t₁, HasDerivAt lam
    (fun j ↦ -(df_dy t j + ∑ k : Fin n, lam t k * dg_dy t k j)) t

/-- When `\lambda` solves the backward adjoint ODE (`\eqref{eqn_NN21}`) with terminal
transversality condition `\lambda(t_1) = 0` (`\eqref{eqn_NN22}`), the sensitivity gradient
reduces to `\int_{t_0}^{t_1} (\partial_{p_r} f(t) + \lambda(t) \cdot \partial_{p_r} g(t))\,dt`. -/
theorem ude_gradient_eq_integral_hamiltonian_deriv {n : ℕ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {df_dp : ℝ → ℝ}
    {df_dy dg_dp lam y_p : ℝ → Fin n → ℝ}
    {dg_dy : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hadj : IsAdjointOde t₀ t₁ df_dy dg_dy lam)
    (hterm : lam t₁ = 0)
    (hyp_init : y_p t₀ = 0)
    (hyp_cont : ContinuousOn y_p (Icc t₀ t₁))
    (hyp_deriv : ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt y_p (fun k ↦ (∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k) t)
    (hint_lhs : IntervalIntegrable
      (fun t ↦ (∑ j : Fin n, df_dy t j * y_p t j) + df_dp t) volume t₀ t₁)
    (hint_ctrl : IntervalIntegrable
      (fun t ↦ df_dp t + ∑ k : Fin n, lam t k * dg_dp t k) volume t₀ t₁)
    (hint_ibp : IntervalIntegrable
      (fun t ↦ ∑ k : Fin n,
        (-(df_dy t k + ∑ m : Fin n, lam t m * dg_dy t m k) * y_p t k +
          lam t k * ((∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k)))
      volume t₀ t₁) :
    (∫ t in t₀..t₁, ((∑ j : Fin n, df_dy t j * y_p t j) + df_dp t)) =
      ∫ t in t₀..t₁, (df_dp t + ∑ k : Fin n, lam t k * dg_dp t k) := by
  have hlam_cont : ContinuousOn lam (Icc t₀ t₁) :=
    fun t htm ↦ (hadj t htm).continuousAt.continuousWithinAt
  have hzero_int : IntervalIntegrable
      (fun t ↦ ∑ j : Fin n,
        (df_dy t j + (-(df_dy t j + ∑ k : Fin n, lam t k * dg_dy t k j)) +
          ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j)
      volume t₀ t₁ := by
    have hfun : (fun t ↦ ∑ j : Fin n,
        (df_dy t j + (-(df_dy t j + ∑ k : Fin n, lam t k * dg_dy t k j)) +
          ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j) = fun _ ↦ 0 := by
      ext t
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      ring
    rw [hfun]
    exact intervalIntegrable_const
  have hsens := ude_adjoint_sensitivity_identity ht hyp_init hyp_cont hlam_cont hyp_deriv
    (fun t htm ↦ hadj t (Ioo_subset_Icc_self htm)) hint_lhs hzero_int hint_ctrl hint_ibp
  have hzero_val : (∫ t in t₀..t₁, ∑ j : Fin n,
      (df_dy t j + (-(df_dy t j + ∑ k : Fin n, lam t k * dg_dy t k j)) +
        ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j) = 0 := by
    have hfun : (fun t ↦ ∑ j : Fin n,
        (df_dy t j + (-(df_dy t j + ∑ k : Fin n, lam t k * dg_dy t k j)) +
          ∑ k : Fin n, lam t k * dg_dy t k j) * y_p t j) = fun _ ↦ 0 := by
      ext t
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      ring
    rw [hfun]
    simp
  rw [hzero_val, hterm] at hsens
  simpa using hsens

/-- **Integral First-Order Stationarity Condition** (`\eqref{eqn_NN23}`, line 343): if `p*` is an
interior local minimizer of the parameterized UDE cost `ℒ(p)` whose directional derivative along
coordinate `r` is given by the adjoint sensitivity formula, then
`\int_{t_0}^{t_1} (\partial_{p_r} f(t) + \lambda(t) \cdot \partial_{p_r} g(t))\,dt = 0`. -/
theorem ude_stationary_integral_optimality {n : ℕ} {t₀ t₁ pStar : ℝ} (ht : t₀ ≤ t₁)
    {L : ℝ → ℝ}
    {df_dp : ℝ → ℝ}
    {df_dy dg_dp lam y_p : ℝ → Fin n → ℝ}
    {dg_dy : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmin : IsLocalMin L pStar)
    (hL_deriv : HasDerivAt L
      (∫ t in t₀..t₁, ((∑ j : Fin n, df_dy t j * y_p t j) + df_dp t)) pStar)
    (hadj : IsAdjointOde t₀ t₁ df_dy dg_dy lam)
    (hterm : lam t₁ = 0)
    (hyp_init : y_p t₀ = 0)
    (hyp_cont : ContinuousOn y_p (Icc t₀ t₁))
    (hyp_deriv : ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt y_p (fun k ↦ (∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k) t)
    (hint_lhs : IntervalIntegrable
      (fun t ↦ (∑ j : Fin n, df_dy t j * y_p t j) + df_dp t) volume t₀ t₁)
    (hint_ctrl : IntervalIntegrable
      (fun t ↦ df_dp t + ∑ k : Fin n, lam t k * dg_dp t k) volume t₀ t₁)
    (hint_ibp : IntervalIntegrable
      (fun t ↦ ∑ k : Fin n,
        (-(df_dy t k + ∑ m : Fin n, lam t m * dg_dy t m k) * y_p t k +
          lam t k * ((∑ j : Fin n, dg_dy t k j * y_p t j) + dg_dp t k)))
      volume t₀ t₁) :
    (∫ t in t₀..t₁, (df_dp t + ∑ k : Fin n, lam t k * dg_dp t k)) = 0 := by
  have hzero : deriv L pStar = 0 := hmin.deriv_eq_zero
  rw [hL_deriv.deriv] at hzero
  rw [← ude_gradient_eq_integral_hamiltonian_deriv ht hadj hterm hyp_init hyp_cont hyp_deriv
    hint_lhs hint_ctrl hint_ibp]
  exact hzero

end AdjointAndOptimality

/-! ### Sharp repaired Pontryagin Minimum Principle (Theorem 1) -/

section RepairedTheorem1

/-- **Repaired Pointwise Pontryagin Minimum Principle for Parameterized Controls**
(`\eqref{eqn_NN31}` and Theorem 1, lines 348–362): if at time `t`, the parameterized Hamiltonian
`p ↦ H(t, y*(t), u(t, p), \lambda(t))` is convex on a normed space `P` and satisfies the pointwise
first-order stationarity condition `fderiv ℝ (fun p ↦ H(t, y*(t), u(t, p), \lambda(t))) p* = 0`,
then `u*(t) = u(t, p*)` minimizes the Hamiltonian over all parameterized controls `u(t, p)`:
`H(t, y*(t), u(t, p*), \lambda(t)) \le H(t, y*(t), u(t, p), \lambda(t))`. -/
theorem ude_pointwise_pmp_of_stationarity_and_convexity
    {n m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (uParam : ℝ → P → (Fin m → ℝ))
    (t : ℝ) (yStar lam : Fin n → ℝ) (pStar : P)
    (hconv : ConvexOn ℝ Set.univ (fun p ↦ controlHamiltonian f g t yStar (uParam t p) lam))
    (hstat : HasFDerivAt (fun p ↦ controlHamiltonian f g t yStar (uParam t p) lam)
      (0 : P →L[ℝ] ℝ) pStar)
    (p : P) :
    controlHamiltonian f g t yStar (uParam t pStar) lam ≤
      controlHamiltonian f g t yStar (uParam t p) lam := by
  let φ : ℝ → ℝ := fun s ↦ controlHamiltonian f g t yStar (uParam t (pStar + s • (p - pStar))) lam
  have hline : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ r _ a b ha hb hab ↦ ?_⟩
    have hpt : pStar + (a * s + b * r) • (p - pStar) =
        a • (pStar + s • (p - pStar)) + b • (pStar + r • (p - pStar)) := by
      have h1 : a + b = 1 := hab
      calc pStar + (a * s + b * r) • (p - pStar)
          = (1 : ℝ) • pStar + ((a * s) • (p - pStar) + (b * r) • (p - pStar)) := by
            rw [one_smul, add_smul]
        _ = (a + b) • pStar + ((a * s) • (p - pStar) + (b * r) • (p - pStar)) := by
            rw [h1]
        _ = a • (pStar + s • (p - pStar)) + b • (pStar + r • (p - pStar)) := by
            rw [smul_add, smul_add, add_smul, smul_smul, smul_smul]
            abel
    change controlHamiltonian f g t yStar (uParam t (pStar + (a * s + b * r) • (p - pStar))) lam ≤ _
    rw [hpt]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hpath : HasDerivAt (fun s : ℝ ↦ pStar + s • (p - pStar)) (p - pStar) 0 :=
    ((hasDerivAt_const (0 : ℝ) pStar).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (p - pStar))).congr_deriv (by simp)
  have hstat0 : HasFDerivAt (fun q ↦ controlHamiltonian f g t yStar (uParam t q) lam)
      (0 : P →L[ℝ] ℝ) (pStar + (0 : ℝ) • (p - pStar)) := by
    simpa using hstat
  have hderiv : HasDerivAt φ 0 0 := by
    simpa [φ, Function.comp_def] using hstat0.comp_hasDerivAt (0 : ℝ) hpath
  have hright : derivWithin φ (Ioi 0) 0 = 0 := by
    rw [hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))]
  have hmin0 : IsMinOn φ Set.univ 0 :=
    hline.isMinOn_of_rightDeriv_eq_zero (by simp) hright
  simpa [φ] using hmin0 (Set.mem_univ (1 : ℝ))

/-- **Global Bolza Optimality from Pointwise Pontryagin Minimum Principle**: under convexity of the
Hamiltonian in `(x, u)` and free terminal endpoint (`p(t_1) = ξ` as a subgradient of `Φ`), a
trajectory-control pair `(x_star, u_star)` satisfying the adjoint inequality and pointwise
Hamiltonian minimization achieves the global minimum of the Bolza cost among all piecewise-`C¹`
admissible processes, specializing `Dynamics.bolzaCost_le_of_pontryagin_free_endpoint`. -/
theorem ude_global_bolza_optimality_of_pointwise_pmp
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {φ : H → ℝ}
    {Ω : Set U} {x₀ : H} {x_star x : ℝ → H} {u_star u : ℝ → U} {p p' : ℝ → H} {F_p : Finset ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ v ∈ Ω,
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) v)
    (hadj : ∀ t ∈ Ioo a b, ∀ y : H, ∀ v ∈ Ω,
      -inner ℝ (p' t) (y - x_star t) ≤
        Dynamics.pontryaginHamiltonian f L t y (p t) v -
          Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) v)
    (hφ : ∀ y : H, inner ℝ (p b) (y - x_star b) ≤ φ y - φ (x_star b)) :
    Dynamics.bolzaCost L φ a b x_star u_star ≤ Dynamics.bolzaCost L φ a b x u :=
  Dynamics.bolzaCost_le_of_pontryagin_free_endpoint hab hadm_star hp_cont
    hp'_int hp_deriv hmin hadj hφ hadm

/-- **Coordinate-Space Bolza Optimality for Parameterized Controls**: specialization of
`Dynamics.bolzaCost_le_of_pontryagin_free_endpoint` to Euclidean coordinate space `Fin n → ℝ`,
control space `Fin m → ℝ`, running cost `f`, ODE dynamics `g`, and adjoint `lam` solving
`IsAdjointOde` with terminal condition `lam t₁ = 0` (`\eqref{eqn_NN13}`–`\eqref{eqn_NN22}`,
Theorem 1). -/
theorem ude_coordinate_bolza_optimality_of_pmp
    {n m : ℕ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {g : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} {y₀ : Fin n → ℝ}
    {yStar y : ℝ → Fin n → ℝ} {uStar u : ℝ → Fin m → ℝ}
    {lam lam' : ℝ → Fin n → ℝ}
    (hyStar_init : yStar t₀ = y₀)
    (hyStar_cont : ContinuousOn yStar (Icc t₀ t₁))
    (huStar_mem : ∀ t ∈ Icc t₀ t₁, uStar t ∈ Ω)
    (hgStar_int : IntervalIntegrable (fun t ↦ g t (yStar t) (uStar t)) volume t₀ t₁)
    (hfStar_int : IntervalIntegrable (fun t ↦ f t (yStar t) (uStar t)) volume t₀ t₁)
    (hyStar_ode : ∀ t ∈ Ioo t₀ t₁, HasDerivAt yStar (g t (yStar t) (uStar t)) t)
    (hy_init : y t₀ = y₀)
    (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hu_mem : ∀ t ∈ Icc t₀ t₁, u t ∈ Ω)
    (hg_int : IntervalIntegrable (fun t ↦ g t (y t) (u t)) volume t₀ t₁)
    (hf_int : IntervalIntegrable (fun t ↦ f t (y t) (u t)) volume t₀ t₁)
    (hy_ode : ∀ t ∈ Ioo t₀ t₁, HasDerivAt y (g t (y t) (u t)) t)
    (hlam_cont : ContinuousOn lam (Icc t₀ t₁))
    (hlam'_int : IntervalIntegrable lam' volume t₀ t₁)
    (hlam_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt lam (lam' t) t)
    (hlam_term : lam t₁ = 0)
    (hφ : ∀ z : Fin n → ℝ, φ (yStar t₁) ≤ φ z)
    (hmin : ∀ t ∈ Ioo t₀ t₁, ∀ v ∈ Ω,
      controlHamiltonian f g t (yStar t) (uStar t) (lam t) ≤
        controlHamiltonian f g t (yStar t) v (lam t))
    (hconv : ∀ t ∈ Ioo t₀ t₁, ∀ z : Fin n → ℝ, ∀ v ∈ Ω,
      -(∑ j : Fin n, lam' t j * (z j - yStar t j)) ≤
        controlHamiltonian f g t z v (lam t) -
          controlHamiltonian f g t (yStar t) v (lam t)) :
    bolzaControlObjective t₀ t₁ f φ yStar uStar ≤
      bolzaControlObjective t₀ t₁ f φ y u := by
  let eL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  let gE : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun s x v ↦ eL (g s (WithLp.ofLp x) v)
  let fE : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → ℝ :=
    fun s x v ↦ f s (WithLp.ofLp x) v
  let xStarE : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eL (yStar t)
  let xE : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eL (y t)
  let pE : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eL (lam t)
  let p'E : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eL (lam' t)
  have heL_int : ∀ {q : ℝ → Fin n → ℝ}, IntervalIntegrable q volume t₀ t₁ →
      IntervalIntegrable (fun t ↦ eL (q t)) volume t₀ t₁ := fun hq ↦
    ⟨eL.integrable_comp hq.1, eL.integrable_comp hq.2⟩
  have heL_deriv : ∀ {q : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ},
      HasDerivAt q v t → HasDerivAt (fun s ↦ eL (q s)) (eL v) t :=
    fun hq ↦ eL.hasFDerivAt.comp_hasDerivAt _ hq
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess gE fE Ω t₀ t₁
      (eL y₀) xStarE uStar :=
    ⟨by simp [xStarE, hyStar_init], eL.continuous.comp_continuousOn hyStar_cont, huStar_mem,
      heL_int hgStar_int, hfStar_int, ∅, fun t ht' ↦ by
        simpa [gE, xStarE, eL, PiLp.coe_symm_continuousLinearEquiv] using
          heL_deriv (hyStar_ode t ht'.1)⟩
  have hadm : Dynamics.IsPiecewiseAdmissibleProcess gE fE Ω t₀ t₁ (eL y₀) xE u :=
    ⟨by simp [xE, hy_init], eL.continuous.comp_continuousOn hy_cont, hu_mem,
      heL_int hg_int, hf_int, ∅, fun t ht' ↦ by
        simpa [gE, xE, eL, PiLp.coe_symm_continuousLinearEquiv] using
          heL_deriv (hy_ode t ht'.1)⟩
  have hp_cont : ContinuousOn pE (Icc t₀ t₁) := eL.continuous.comp_continuousOn hlam_cont
  have hp'_int : IntervalIntegrable p'E volume t₀ t₁ := heL_int hlam'_int
  have hp_deriv : ∀ t ∈ Ioo t₀ t₁ \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt pE (p'E t) t :=
    fun t ht' ↦ heL_deriv (hlam_deriv t ht'.1)
  have hminE : ∀ t ∈ Ioo t₀ t₁, ∀ v ∈ Ω,
      Dynamics.pontryaginHamiltonian gE fE t (xStarE t) (pE t) (uStar t) ≤
        Dynamics.pontryaginHamiltonian gE fE t (xStarE t) (pE t) v := by
    intro t ht_Ioo v hv
    have h1 := hmin t ht_Ioo v hv
    simpa [gE, fE, xStarE, pE, eL, PiLp.coe_symm_continuousLinearEquiv,
      Dynamics.pontryaginHamiltonian_apply, controlHamiltonian, PiLp.inner_apply, mul_comm]
      using h1
  have hadjE : ∀ t ∈ Ioo t₀ t₁, ∀ zE : EuclideanSpace ℝ (Fin n), ∀ v ∈ Ω,
      -inner ℝ (p'E t) (zE - xStarE t) ≤
        Dynamics.pontryaginHamiltonian gE fE t zE (pE t) v -
          Dynamics.pontryaginHamiltonian gE fE t (xStarE t) (pE t) v := by
    intro t ht_Ioo zE v hv
    have h1 := hconv t ht_Ioo (WithLp.ofLp zE) v hv
    simpa [gE, fE, xStarE, pE, p'E, eL, PiLp.coe_symm_continuousLinearEquiv,
      Dynamics.pontryaginHamiltonian_apply, controlHamiltonian, PiLp.inner_apply, mul_comm]
      using h1
  have hφE : ∀ zE : EuclideanSpace ℝ (Fin n),
      inner ℝ (pE t₁) (zE - xStarE t₁) ≤
        φ (WithLp.ofLp zE) - φ (WithLp.ofLp (xStarE t₁)) := by
    intro zE
    have hzero : pE t₁ = 0 := by simp [pE, hlam_term]
    rw [hzero, inner_zero_left]
    have hφz := hφ (WithLp.ofLp zE)
    have hx : WithLp.ofLp (xStarE t₁) = yStar t₁ := by simp [xStarE, eL]
    rw [hx]
    linarith
  have hbolza := Dynamics.bolzaCost_le_of_pontryagin_free_endpoint (F_p := ∅) ht hadm_star
    hp_cont hp'_int hp_deriv hminE hadjE hφE hadm
  simpa [Dynamics.bolzaCost_apply, bolzaControlObjective, controlObjective, fE, xStarE, xE, eL,
    PiLp.coe_symm_continuousLinearEquiv] using hbolza

end RepairedTheorem1

/-! ### Compiling counterexamples to unrepaired statements in Section 3.3 -/

section Counterexamples

/-- **Counterexample 1 (Inequality direction in Theorem 1, line 355)**:
Consider the 1-state, 1-control problem on `[0, 1]` with `y'(t) = u(t)`, `y(0) = 0`, running cost
`f(t, y, u) = u^2`, and 1-parameter constant neural control `u(t, p) = p` (a single-layer network
with zero weight and bias `p`). The unique global minimizer is `p* = 0` (`u*(t) \equiv 0`,
`ℒ(p*) = 0`, `\nabla ℒ(p*) = 0`), with adjoint `\lambda(t) \equiv 0`. At `p = 1` (`u(t) \equiv 1`),
`H(t, y*(t), u*(t), \lambda(t)) = 0 < 1 = H(t, y*(t), u(t), \lambda(t))`, refuting the compiled
statement's `H(t, y*(t), u, \lambda(t)) \le H(t, y*(t), u*(t), \lambda(t))`. -/
theorem counterexample_theorem1_inequality_direction :
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ u ↦ (u 0) ^ 2
    let g : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ u ↦ u
    let uParam : ℝ → ℝ → (Fin 1 → ℝ) := fun _ p _ ↦ p
    let yStar : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let lam : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    (∀ p : ℝ, (0 : ℝ) ≤ ∫ t in (0 : ℝ)..1, f t (fun _ ↦ p * t) (uParam t p)) ∧
    ((∫ t in (0 : ℝ)..1, f t (yStar t) (uParam t 0)) = 0) ∧
    (∀ t : ℝ, ¬ (controlHamiltonian f g t (yStar t) (uParam t 1) (lam t) ≤
      controlHamiltonian f g t (yStar t) (uParam t 0) (lam t))) := by
  dsimp only
  refine ⟨fun p ↦ ?_, ?_, fun t ↦ ?_⟩
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    positivity
  · simp
  · simp [controlHamiltonian]

/-- **Counterexample 2 (Integral vs. pointwise stationarity `\eqref{eqn_NN23}` vs.
`\eqref{eqn_NN31}` and pointwise PMP, lines 348–362)**:
On `[0, 1]` with `y'(t) = u(t)`, `y(0) = 0`, running cost
`f(t, y, u) = (1 / 2) * (u - (t - 1 / 2))^2`, and 1-parameter constant neural control
`u(t, p) = p`, the objective is
`ℒ(p) = \int_0^1 (1 / 2) * (p - (t - 1 / 2))^2 dt = (1 / 2) * (p^2 + 1 / 12)`,
whose unique global minimizer is `p* = 0` (`u*(t) \equiv 0`, `\nabla ℒ(p*) = 0`) with adjoint
`\lambda(t) \equiv 0`. While the integral stationarity condition
`\int_0^1 \partial_p H(t)\,dt = 0` (`\eqref{eqn_NN23}`) holds, `\partial_p H(0) = 1 / 2 \ne 0`
(refuting `\eqref{eqn_NN31}`), and at `t = 0` we have
`H(0, y*(0), u(0, -1 / 2), \lambda(0)) = 0 < 1 / 8 = H(0, y*(0), u*(0), \lambda(0))` while
`H(0, y*(0), u(0, 2), \lambda(0)) = 25 / 8 > 1 / 8 = H(0, y*(0), u*(0), \lambda(0))`, refuting
both directions of the pointwise Hamiltonian inequality for finite-dimensional neural controls. -/
theorem counterexample_pointwise_stationarity_and_pmp :
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun t _ u ↦ (1 / 2 : ℝ) * (u 0 - (t - 1 / 2)) ^ 2
    let g : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ u ↦ u
    let uParam : ℝ → ℝ → (Fin 1 → ℝ) := fun _ p _ ↦ p
    let dHdp : ℝ → ℝ → ℝ := fun t p ↦ p - (t - 1 / 2)
    let yStar : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let lam : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    ((∫ t in (0 : ℝ)..1, dHdp t 0) = 0) ∧
    (dHdp 0 0 ≠ 0) ∧
    (controlHamiltonian f g 0 (yStar 0) (uParam 0 (-1 / 2)) (lam 0) <
      controlHamiltonian f g 0 (yStar 0) (uParam 0 0) (lam 0)) ∧
    (controlHamiltonian f g 0 (yStar 0) (uParam 0 0) (lam 0) <
      controlHamiltonian f g 0 (yStar 0) (uParam 0 2) (lam 0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_id : (∫ t in (0 : ℝ)..1, (t : ℝ)) = 1 / 2 := by
      rw [integral_id]
      norm_num
    have h_con : (∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ)) = 1 / 2 := by simp
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have hsub : (∫ t in (0 : ℝ)..1, (0 - (t - 1 / 2 : ℝ))) =
        ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) - t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsub, intervalIntegral.integral_sub hint2 hint1, h_con, h_id]
    ring
  · norm_num
  · simp only [controlHamiltonian, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      zero_mul, add_zero]
    norm_num
  · simp only [controlHamiltonian, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      zero_mul, add_zero]
    norm_num

/-- **Counterexample 3 (Transversality condition `\eqref{eqn_NN22}`, line 338)**:
For the 1-state problem `y'(t) = u(t)` with running cost `f(t, y, u) = y + u^2`, the adjoint
equation `\eqref{eqn_NN21}` requires `\lambda'(t) = -\partial_y f = -1`, which is inconsistent
with `\lambda(t) = 0` for all `t \in [0, 1]` (only `\lambda(t_1) = 0` holds, giving
`\lambda(t) = 1 - t`). -/
theorem counterexample_identically_zero_adjoint :
    ¬ ∃ lam : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt lam (-1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, lam t = 0) := by
  rintro ⟨lam, hderiv, hzero⟩
  have hd := hderiv (1 / 2) ⟨by norm_num, by norm_num⟩
  have hev : lam =ᶠ[nhds (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact hzero t (Ioo_subset_Icc_self ht)
  have hd0 : HasDerivAt lam 0 (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have h10 : (-1 : ℝ) = 0 := hd.unique hd0
  norm_num at h10

end Counterexamples

end Papers.arxiv_2504_16035
