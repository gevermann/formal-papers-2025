module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Savin, Elena Ambrosovskaya, Dmitry
   Romaev, Anton Proskurnikov, "Assessing Linear Control Strategies for Zero-Speed Fin Roll
   Damping", arXiv:2507.05867 (v1), https://arxiv.org/abs/2507.05867v1, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.729. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.CircleCriterion
public import Papers.arxiv_2507_05867.Controller

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Closed-Loop Roll–Fin Lur'e System, Saturation Avoidance, and Incremental Stability

This module formalizes Sections 3.2–3.4 of Savin, Ambrosovskaya, Romaev, and Proskurnikov,
*Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping* (`arXiv:2507.05867v1`), under
standard Lean axioms: the 3-state closed-loop roll–fin Lur'e realization, bounded roll response and
small-gain saturation avoidance, Hurwitz stability and complex transfer function $W(s)$, the
incremental circle criterion with differential Lyapunov decay and $B_w$-weighted supremum ISS, its
closed-loop roll–fin corollaries, and gain-set convexity, small-gain, and scaling feasibility.

## Source correspondence

* Section 3.2, Eq. (11) and Fig. 4:
  `SatisfiesClosedLoopRollFin`, `rollLureA`, `rollLureB`, `rollLureC`, `rollLureState`,
  `rollLureDisturbance`, `dotProduct_rollLureC_rollLureState`, `lureField_rollLure_eq`,
  `rollLureField_eq_iff`, `hasDerivAt_rollLureState`, `hasDerivAt_rollLureState_lureField_iff`.
* Section 3.2 (bounded roll response and small-gain saturation avoidance):
  `rollOscillatorA`, `isHurwitzStable_rollOscillatorA`, `rollState_bounded_of_bounded_forcing`,
  `closedLoop_smallGain_saturation_avoidance`.
* Section 3.3, Eq. (12)–(14), Lemma 1, and Corollary 2: `det_sub_rollLureA`,
  `isHurwitzStable_rollLureA`,
  `rollTransferFun`, `rollNegFreqResp`, `sisoTransferFun_rollLure_eq`,
  `sisoFreqResp_rollLure_eq_neg_rollNegFreqResp`, `re_rollNegFreqResp_eq`,
  `lure_incremental_stability_lemma1`, `lure_linear_gain_exponential_stability`, `rollLureBw`,
  `closedLoopRollFin_incremental_stability`, `closedLoopRollFin_scalar_incremental_stability`,
  `closedLoopRollFin_incremental_stability_saturatedTorque`, `feasibleRollGainSet`,
  `convex_feasibleRollGainSet`.
* Section 3.4: `zero_mem_feasibleRollGainSet`, `exists_uniform_bound_rollNegFreqResp`,
  `exists_small_gains_mem_feasibleRollGainSet`,
  `exists_proportional_gain_scaling_mem_feasibleRollGainSet`.
-/

public section

namespace Papers.arxiv_2507_05867

open Dynamics PaperLib.Dynamics Filter Matrix Metric Polynomial Set Topology

/-! ## Closed-Loop Roll–Fin Lur'e Realization -/

/-- Coupled scalar closed-loop roll-fin differential equations at time `t`:
$\ddot\theta + 2 n_\theta \dot\theta + \omega_0^2 \theta = h(\dot\delta_f) + m_w$ and
$\dot\delta_f + c \delta_f = -k_p \theta - k_d \dot\theta$. -/
def SatisfiesClosedLoopRollFin (ω₀ n_θ c k_p k_d : ℝ)
    (h m_w θ θ' θ'' δ_f δ_f' : ℝ → ℝ) (t : ℝ) : Prop :=
  (θ'' t + 2 * n_θ * θ' t + ω₀ ^ 2 * θ t = h (δ_f' t) + m_w t) ∧
    (δ_f' t + c * δ_f t = -k_p * θ t - k_d * θ' t)

/-- Definitional expansion of `SatisfiesClosedLoopRollFin`. -/
theorem satisfiesClosedLoopRollFin_def (ω₀ n_θ c k_p k_d : ℝ)
    (h m_w θ θ' θ'' δ_f δ_f' : ℝ → ℝ) (t : ℝ) :
    SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ θ' θ'' δ_f δ_f' t =
      ((θ'' t + 2 * n_θ * θ' t + ω₀ ^ 2 * θ t = h (δ_f' t) + m_w t) ∧
        (δ_f' t + c * δ_f t = -k_p * θ t - k_d * θ' t)) := by rfl

/-- Characterization of `SatisfiesClosedLoopRollFin`. -/
@[simp, grind =]
theorem satisfiesClosedLoopRollFin_iff (ω₀ n_θ c k_p k_d : ℝ)
    (h m_w θ θ' θ'' δ_f δ_f' : ℝ → ℝ) (t : ℝ) :
    SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ θ' θ'' δ_f δ_f' t ↔
      (θ'' t + 2 * n_θ * θ' t + ω₀ ^ 2 * θ t = h (δ_f' t) + m_w t) ∧
        (δ_f' t + c * δ_f t = -k_p * θ t - k_d * θ' t) := by rfl

/-- State matrix $A \in \mathbb{R}^{3 \times 3}$ of the closed-loop roll-fin Lur'e system in state
coordinates $x = (\theta, \dot\theta, \delta_f)^\top$. -/
def rollLureA (ω₀ n_θ c k_p k_d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![-(ω₀ ^ 2), -(2 * n_θ), 0], ![-k_p, -k_d, -c]]

/-- Definitional expansion of `rollLureA`. -/
theorem rollLureA_def (ω₀ n_θ c k_p k_d : ℝ) :
    rollLureA ω₀ n_θ c k_p k_d =
      Matrix.of ![![0, 1, 0], ![-(ω₀ ^ 2), -(2 * n_θ), 0], ![-k_p, -k_d, -c]] := by rfl

/-- Input vector $B = (0, 1, 0)^\top$ entering the roll-acceleration equation. -/
def rollLureB : Fin 3 → ℝ := ![0, 1, 0]

/-- Definitional expansion of `rollLureB`. -/
theorem rollLureB_def : rollLureB = ![0, 1, 0] := by rfl

/-- Output functional $C = (-k_p, -k_d, -c)^\top$ mapping $x = (\theta, \dot\theta, \delta_f)^\top$
to the fin angular rate $y = \omega_f = \dot\delta_f$. -/
def rollLureC (c k_p k_d : ℝ) : Fin 3 → ℝ := ![-k_p, -k_d, -c]

/-- Definitional expansion of `rollLureC`. -/
theorem rollLureC_def (c k_p k_d : ℝ) : rollLureC c k_p k_d = ![-k_p, -k_d, -c] := by rfl

/-- Three-component state vector $x = (\theta, \dot\theta, \delta_f)^\top$. -/
def rollLureState (θ θ' δ_f : ℝ) : Fin 3 → ℝ := ![θ, θ', δ_f]

/-- Definitional expansion of `rollLureState`. -/
theorem rollLureState_def (θ θ' δ_f : ℝ) : rollLureState θ θ' δ_f = ![θ, θ', δ_f] := by rfl

/-- External wave disturbance vector $d(t) = m_w(t) B = (0, m_w(t), 0)^\top$. -/
def rollLureDisturbance (m_w : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ := m_w t • rollLureB

/-- Definitional expansion of `rollLureDisturbance`. -/
theorem rollLureDisturbance_def (m_w : ℝ → ℝ) (t : ℝ) :
    rollLureDisturbance m_w t = m_w t • rollLureB := by rfl

/-- Linear output evaluation $C x = -k_p \theta - k_d \dot\theta - c \delta_f$. -/
@[simp, grind =]
theorem dotProduct_rollLureC_rollLureState (c k_p k_d θ θ' δ_f : ℝ) :
    dotProduct (rollLureC c k_p k_d) (rollLureState θ θ' δ_f) =
      -k_p * θ - k_d * θ' - c * δ_f := by
  rw [rollLureC_def, rollLureState_def]; simp [dotProduct, Fin.sum_univ_three]; ring

/-- Component formula for the 3-state roll-fin Lur'e vector field at `rollLureState θ θ' δ_f`. -/
theorem lureField_rollLure_eq (ω₀ n_θ c k_p k_d : ℝ) (h m_w : ℝ → ℝ) (t θ θ' δ_f : ℝ) :
    Dynamics.lureField (rollLureA ω₀ n_θ c k_p k_d) rollLureB (rollLureC c k_p k_d) h
        (rollLureDisturbance m_w) t (rollLureState θ θ' δ_f) =
      ![θ',
        -(ω₀ ^ 2) * θ - 2 * n_θ * θ' + h (-k_p * θ - k_d * θ' - c * δ_f) + m_w t,
        -k_p * θ - k_d * θ' - c * δ_f] := by
  have hC := dotProduct_rollLureC_rollLureState c k_p k_d θ θ' δ_f
  ext i
  fin_cases i <;>
    { rw [Dynamics.lureField_apply, hC, rollLureA_def, rollLureB_def, rollLureState_def,
        rollLureDisturbance_def, rollLureB_def]
      dsimp [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]; dsimp; ring }

/-- Equivalence between the 3-state Lur'e vector-field equation and `SatisfiesClosedLoopRollFin`. -/
theorem rollLureField_eq_iff (ω₀ n_θ c k_p k_d : ℝ)
    (h m_w θ θ' θ'' δ_f δ_f' : ℝ → ℝ) (t : ℝ) :
    ![θ' t, θ'' t, δ_f' t] =
        Dynamics.lureField (rollLureA ω₀ n_θ c k_p k_d) rollLureB (rollLureC c k_p k_d) h
          (rollLureDisturbance m_w) t (rollLureState (θ t) (θ' t) (δ_f t)) ↔
      SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ θ' θ'' δ_f δ_f' t := by
  rw [lureField_rollLure_eq, satisfiesClosedLoopRollFin_iff]
  constructor
  · intro hvec
    have h1 := congrFun hvec 1; have h2 := congrFun hvec 2
    dsimp at h1 h2; rw [← h2] at h1; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hroll, hfin⟩
    have hδ' : -k_p * θ t - k_d * θ' t - c * δ_f t = δ_f' t := by linarith
    rw [hδ']; ext i; fin_cases i
    · rfl
    · dsimp; linarith
    · rfl

/-- Componentwise derivative of `fun s => rollLureState (θ s) (θ' s) (δ_f s)`. -/
theorem hasDerivAt_rollLureState {θ θ' θ'' δ_f δ_f' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) (hθ' : HasDerivAt θ' (θ'' t) t)
    (hδ : HasDerivAt δ_f (δ_f' t) t) :
    HasDerivAt (fun s => rollLureState (θ s) (θ' s) (δ_f s)) ![θ' t, θ'' t, δ_f' t] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [rollLureState_def] using hθ
  · simpa [rollLureState_def] using hθ'
  · simpa [rollLureState_def] using hδ

/-- Differentiable trajectory bridge between the 3-state roll-fin Lur'e ODE and
`SatisfiesClosedLoopRollFin`. -/
theorem hasDerivAt_rollLureState_lureField_iff (ω₀ n_θ c k_p k_d : ℝ)
    {h m_w θ θ' θ'' δ_f δ_f' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) (hθ' : HasDerivAt θ' (θ'' t) t)
    (hδ : HasDerivAt δ_f (δ_f' t) t) :
    HasDerivAt (fun s => rollLureState (θ s) (θ' s) (δ_f s))
        (Dynamics.lureField (rollLureA ω₀ n_θ c k_p k_d) rollLureB (rollLureC c k_p k_d) h
          (rollLureDisturbance m_w) t (rollLureState (θ t) (θ' t) (δ_f t))) t ↔
      SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ θ' θ'' δ_f δ_f' t := by
  have hx := hasDerivAt_rollLureState hθ hθ' hδ
  refine ⟨fun h1 => (rollLureField_eq_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hx.unique h1),
    fun h2 => ?_⟩
  rw [← (rollLureField_eq_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr h2]; exact hx

/-! ## Bounded Roll Response and Small-Gain Saturation Avoidance -/

private lemma re_neg_of_quad_eq_zero {ω₀ n_θ : ℝ} (hω₀ : 0 < ω₀) (hn : 0 < n_θ) {z : ℂ}
    (hquad : z ^ 2 + 2 * (n_θ : ℂ) * z + (ω₀ : ℂ) ^ 2 = 0) : z.re < 0 := by
  have him := congrArg Complex.im hquad
  have hre := congrArg Complex.re hquad
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im, Complex.add_re, Complex.mul_re,
    Complex.zero_re, mul_zero, add_zero, sub_zero, zero_mul] at him hre
  rcases mul_eq_zero.mp (show 2 * z.im * (z.re + n_θ) = 0 by linarith) with hzim | hzre
  · have hzim0 : z.im = 0 := by linarith
    rw [hzim0] at hre
    have hω_sq : 0 < ω₀ * ω₀ := mul_pos hω₀ hω₀
    have hre_sq : 0 ≤ z.re * z.re := mul_self_nonneg z.re
    nlinarith
  · linarith

private lemma norm_finTwo (a b : ℝ) : ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))]
    intro i; fin_cases i <;> simp [Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1

private lemma norm_finOne (a : ℝ) : ‖(![a] : Fin 1 → ℝ)‖ = |a| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg a)]
    intro i; fin_cases i; simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a] : Fin 1 → ℝ) 0

/-- State matrix of the linear damped roll oscillator in coordinates $(\theta, \dot\theta)^\top$. -/
def rollOscillatorA (ω₀ n_θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-(ω₀ ^ 2), -(2 * n_θ)]]

/-- Definitional expansion of `rollOscillatorA`. -/
theorem rollOscillatorA_def (ω₀ n_θ : ℝ) :
    rollOscillatorA ω₀ n_θ = Matrix.of ![![0, 1], ![-(ω₀ ^ 2), -(2 * n_θ)]] := by rfl

/-- The damped linear roll oscillator matrix `rollOscillatorA ω₀ n_θ` is Hurwitz-stable for
$\omega_0 > 0$ and $n_\theta > 0$. -/
theorem isHurwitzStable_rollOscillatorA {ω₀ n_θ : ℝ} (hω₀ : 0 < ω₀) (hn : 0 < n_θ) :
    (rollOscillatorA ω₀ n_θ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro z hz
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (rollOscillatorA ω₀ n_θ).map Complex.ofReal).det = 0 := by
    rw [← Matrix.sisoDenomPoly_eval]
    change (Matrix.sisoDenomPoly ((rollOscillatorA ω₀ n_θ).map (algebraMap ℝ ℂ))).eval z = 0
    rw [Matrix.sisoDenomPoly_map, Matrix.sisoDenomPoly_def, Polynomial.eval_map,
      ← Polynomial.aeval_def]; exact hz
  have hfac : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (rollOscillatorA ω₀ n_θ).map Complex.ofReal).det =
      z ^ 2 + 2 * (n_θ : ℂ) * z + (ω₀ : ℂ) ^ 2 := by
    rw [Matrix.det_fin_two, rollOscillatorA_def]; simp; ring
  exact re_neg_of_quad_eq_zero hω₀ hn (hfac ▸ hdet)

/-- Gain-independent boundedness of $(\theta, \dot\theta)$ under bounded control torque $h$ and
bounded wave disturbance $m_w$ for $\omega_0 > 0$ and $n_\theta > 0$. -/
theorem rollState_bounded_of_bounded_forcing {ω₀ n_θ : ℝ} (hω₀ : 0 < ω₀) (hn : 0 < n_θ) :
    ∃ C₁ C₂ ε : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε ∧
      ∀ {h_max M_w t₀ t₁ : ℝ}, 0 ≤ h_max → 0 ≤ M_w → t₀ ≤ t₁ →
        ∀ (h m_w ω_f θ θ' θ'' : ℝ → ℝ),
          (∀ y, |h y| ≤ h_max) → (∀ t ∈ Ioo t₀ t₁, |m_w t| ≤ M_w) →
          ContinuousOn θ (Icc t₀ t₁) → ContinuousOn θ' (Icc t₀ t₁) →
          (∀ t ∈ Ioo t₀ t₁, HasDerivAt θ (θ' t) t) →
          (∀ t ∈ Ioo t₀ t₁, HasDerivAt θ' (θ'' t) t) →
          (∀ t ∈ Ioo t₀ t₁, θ'' t + 2 * n_θ * θ' t + ω₀ ^ 2 * θ t = h (ω_f t) + m_w t) →
          ∀ t ∈ Icc t₀ t₁,
            max |θ t| |θ' t| ≤
              C₁ * Real.exp (-ε * (t - t₀)) * max |θ t₀| |θ' t₀| + C₂ * (h_max + M_w) := by
  have hA := isHurwitzStable_rollOscillatorA hω₀ hn
  have hfreq : ∀ ω : ℝ,
      (Matrix.sisoFreqResp (rollOscillatorA ω₀ n_θ) (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) ω).re <
        (1 : ℝ)⁻¹ := fun ω => by rw [Matrix.sisoFreqResp_def]; simp [Function.comp_def]
  obtain ⟨C₁, C₂, ε, hC₁, hC₂, hε, horig⟩ :=
    Dynamics.lure_origin_iss hA (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) zero_lt_one hfreq
  refine ⟨C₁, C₂, ε, hC₁, hC₂, hε, ?_⟩
  intro h_max M_w t₀ t₁ hhmax hMw ht₀₁ h m_w ω_f θ θ' θ'' hhbnd hmbnd hθc hθ'c hθd hθ'd hode t ht
  let x : ℝ → (Fin 2 → ℝ) := fun s => ![θ s, θ' s]
  let d : ℝ → (Fin 2 → ℝ) := fun s => ![0, h (ω_f s) + m_w s]
  have hsr0 : Dynamics.SlopeRestricted (1 : ℝ) (fun _ : ℝ => (0 : ℝ)) := by
    rw [Dynamics.slopeRestricted_def]; intro y₁ y₂ h21; exact ⟨by linarith, by linarith⟩
  have hxc : ContinuousOn x (Icc t₀ t₁) := by
    rw [continuousOn_pi]; intro i; fin_cases i <;> simp [x, hθc, hθ'c]
  have hxd : ∀ s ∈ Ioo t₀ t₁, HasDerivAt x
      (Dynamics.lureField (rollOscillatorA ω₀ n_θ) 0 0 (fun _ => 0) d s (x s)) s := by
    intro s hs
    have hvec : Dynamics.lureField (rollOscillatorA ω₀ n_θ) 0 0 (fun _ => 0) d s (x s) =
        ![θ' s, θ'' s] := by
      ext i; fin_cases i <;>
        { rw [Dynamics.lureField_apply, rollOscillatorA_def]
          dsimp [x, d, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; dsimp
          linarith [hode s hs] }
    rw [hvec, hasDerivAt_pi]; intro i; fin_cases i
    · simpa [x] using hθd s hs
    · simpa [x] using hθ'd s hs
  have hdbnd : ∀ s ∈ Ioo t₀ t₁, ‖d s‖ ≤ h_max + M_w := fun s hs => by
    dsimp only [d]; rw [norm_finTwo, abs_zero, max_eq_right (abs_nonneg _)]
    exact (abs_add_le _ _).trans (add_le_add (hhbnd _) (hmbnd s hs))
  simpa only [x, norm_finTwo] using
    horig (fun _ => 0) d x t₀ t₁ (h_max + M_w) hsr0 rfl (add_nonneg hhmax hMw) ht₀₁ hxc hxd hdbnd
      t ht

/-- Small-gain actuator saturation avoidance for the closed-loop roll-fin system: choosing
$|k_p| + |k_d|$ sufficiently small keeps $|\delta_f(t)| \le \delta_{f,\max}$ and
$|\dot\delta_f(t)| \le \omega_{f,\max}$ on $[0, T]$. -/
theorem closedLoop_smallGain_saturation_avoidance
    {ω₀ n_θ c δ_fmax ω_fmax h_max M_w R₀ : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c)
    (hδmax : 0 < δ_fmax) (hωmax : 0 < ω_fmax)
    (hhmax : 0 ≤ h_max) (hMw : 0 ≤ M_w) (hR₀ : 0 ≤ R₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k_p k_d T : ℝ}, |k_p| + |k_d| ≤ δ → 0 ≤ T →
        ∀ (h m_w θ θ' θ'' δ_f δ_f' : ℝ → ℝ),
          (∀ y, |h y| ≤ h_max) → (∀ t ∈ Icc 0 T, |m_w t| ≤ M_w) →
          max |θ 0| |θ' 0| ≤ R₀ → |δ_f 0| ≤ min δ_fmax (ω_fmax / (2 * c)) →
          (∀ t ∈ Icc 0 T, HasDerivAt θ (θ' t) t) →
          (∀ t ∈ Icc 0 T, HasDerivAt θ' (θ'' t) t) →
          (∀ t ∈ Icc 0 T, HasDerivAt δ_f (δ_f' t) t) →
          (∀ t ∈ Icc 0 T,
            SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ θ' θ'' δ_f δ_f' t) →
          ∀ t ∈ Icc 0 T, |δ_f t| ≤ δ_fmax ∧ |δ_f' t| ≤ ω_fmax := by
  obtain ⟨C₁, C₂, ε, hC₁, hC₂, hε, hroll⟩ := rollState_bounded_of_bounded_forcing hω₀ hn
  set Ω_max : ℝ := min (c * δ_fmax) (ω_fmax / 2)
  have hΩ_pos : 0 < Ω_max := lt_min (mul_pos hc hδmax) (half_pos hωmax)
  have hΩ_angle : Ω_max ≤ c * δ_fmax := min_le_left _ _
  have hΩ_rate : 2 * Ω_max ≤ ω_fmax := by linarith [min_le_right (c * δ_fmax) (ω_fmax / 2)]
  have hΩ_div : Ω_max / c = min δ_fmax (ω_fmax / (2 * c)) := by
    dsimp only [Ω_max]
    rcases le_total (c * δ_fmax) (ω_fmax / 2) with hle | hle
    · rw [min_eq_left hle, mul_div_cancel_left₀ _ hc.ne', min_eq_left]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    · rw [min_eq_right hle, div_div, min_eq_right]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  set B_roll : ℝ := C₁ * R₀ + C₂ * (h_max + M_w) + 1
  have hB_pos : 0 < B_roll := by positivity
  refine ⟨Ω_max / B_roll, div_pos hΩ_pos hB_pos, ?_⟩
  intro k_p k_d T hgain hT h m_w θ θ' θ'' δ_f δ_f' hhbnd hmbnd hR hδ0 hθ hθ' hδ hsat t ht
  have hθc : ContinuousOn θ (Icc 0 T) := fun s hs => (hθ s hs).continuousAt.continuousWithinAt
  have hθ'c : ContinuousOn θ' (Icc 0 T) := fun s hs => (hθ' s hs).continuousAt.continuousWithinAt
  have hω_star_bnd : ∀ s ∈ Icc 0 T, |desiredFinRate k_p k_d (θ s) (θ' s)| ≤ Ω_max := by
    intro s hs
    have hstate := hroll hhmax hMw hT h m_w δ_f' θ θ' θ'' hhbnd
      (fun u hu => hmbnd u (Ioo_subset_Icc_self hu)) hθc hθ'c
      (fun u hu => hθ u (Ioo_subset_Icc_self hu)) (fun u hu => hθ' u (Ioo_subset_Icc_self hu))
      (fun u hu => (hsat u (Ioo_subset_Icc_self hu)).1) s hs
    have hexp : Real.exp (-ε * (s - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hmax0_nn : 0 ≤ max |θ 0| |θ' 0| := le_trans (abs_nonneg _) (le_max_left _ _)
    have hterm : C₁ * Real.exp (-ε * (s - 0)) * max |θ 0| |θ' 0| ≤ C₁ * R₀ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC₁.le) hmax0_nn).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hR hC₁.le)
    have hstate_le : max |θ s| |θ' s| ≤ B_roll := by dsimp only [B_roll]; linarith
    calc
      |desiredFinRate k_p k_d (θ s) (θ' s)|
          ≤ |k_p| * B_roll + |k_d| * B_roll :=
            abs_desiredFinRate_le ((le_max_left _ _).trans hstate_le)
              ((le_max_right _ _).trans hstate_le)
      _ = (|k_p| + |k_d|) * B_roll := by ring
      _ ≤ (Ω_max / B_roll) * B_roll := mul_le_mul_of_nonneg_right hgain hB_pos.le
      _ = Ω_max := div_mul_cancel₀ _ hB_pos.ne'
  have hfin_ode : ∀ s ∈ Icc 0 T, δ_f' s + c * δ_f s = desiredFinRate k_p k_d (θ s) (θ' s) :=
    fun s hs => by rw [desiredFinRate_def]; exact (hsat s hs).2
  exact finAngle_and_rate_within_actuator_limits hc hΩ_angle hΩ_rate hδ hfin_ode
    (by rwa [hΩ_div]) hω_star_bnd ht

/-! ## Hurwitz Stability and Complex Transfer Function -/

/-- Characteristic determinant factorization
$\det(s I - A) = (s + c)(s^2 + 2 n_\theta s + \omega_0^2)$. -/
theorem det_sub_rollLureA (ω₀ n_θ c k_p k_d : ℝ) (s : ℂ) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (rollLureA ω₀ n_θ c k_p k_d).map Complex.ofReal).det =
      (s + c) * (s ^ 2 + 2 * n_θ * s + ω₀ ^ 2) := by
  rw [Matrix.det_fin_three, rollLureA_def]; simp; ring

/-- Unconditional Hurwitz stability of `rollLureA ω₀ n_θ c k_p k_d` for $\omega_0, n_\theta, c > 0$
and arbitrary control gains $(k_p, k_d)$. -/
theorem isHurwitzStable_rollLureA {ω₀ n_θ c : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (k_p k_d : ℝ) :
    (rollLureA ω₀ n_θ c k_p k_d).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro z hz
  have hdet : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (rollLureA ω₀ n_θ c k_p k_d).map Complex.ofReal).det = 0 := by
    rw [← Matrix.sisoDenomPoly_eval]
    change (Matrix.sisoDenomPoly ((rollLureA ω₀ n_θ c k_p k_d).map (algebraMap ℝ ℂ))).eval z = 0
    rw [Matrix.sisoDenomPoly_map, Matrix.sisoDenomPoly_def, Polynomial.eval_map,
      ← Polynomial.aeval_def]; exact hz
  rw [det_sub_rollLureA] at hdet
  rcases mul_eq_zero.mp hdet with hzc | hquad
  · have hre := congrArg Complex.re hzc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
  · exact re_neg_of_quad_eq_zero hω₀ hn hquad

/-- Transfer function $W(s) = -\frac{s}{s + c} \frac{k_d s + k_p}{s^2 + 2 n_\theta s + \omega_0^2}$
from fin control torque $h$ to fin angular rate $\omega_f = \dot\delta_f$. -/
noncomputable def rollTransferFun (ω₀ n_θ c k_p k_d : ℝ) (s : ℂ) : ℂ :=
  -(s / (s + c)) * ((k_d * s + k_p) / (s ^ 2 + 2 * n_θ * s + ω₀ ^ 2))

/-- Definitional expansion of `rollTransferFun`. -/
theorem rollTransferFun_def (ω₀ n_θ c k_p k_d : ℝ) (s : ℂ) :
    rollTransferFun ω₀ n_θ c k_p k_d s =
      -(s / (s + c)) * ((k_d * s + k_p) / (s ^ 2 + 2 * n_θ * s + ω₀ ^ 2)) := by rfl

/-- Negated imaginary-axis frequency response
$\tilde W(j\omega) = \frac{j\omega (k_d j\omega + k_p)}{(j\omega + c)(2 n_\theta j\omega +
\omega_0^2 - \omega^2)}$. -/
noncomputable def rollNegFreqResp (ω₀ n_θ c k_p k_d ω : ℝ) : ℂ :=
  ((Complex.I * ω) * (k_d * (Complex.I * ω) + k_p)) /
    ((Complex.I * ω + c) * (2 * n_θ * (Complex.I * ω) + (ω₀ ^ 2 - ω ^ 2)))

/-- Definitional expansion of `rollNegFreqResp`. -/
theorem rollNegFreqResp_def (ω₀ n_θ c k_p k_d ω : ℝ) :
    rollNegFreqResp ω₀ n_θ c k_p k_d ω =
      ((Complex.I * ω) * (k_d * (Complex.I * ω) + k_p)) /
        ((Complex.I * ω + c) * (2 * n_θ * (Complex.I * ω) + (ω₀ ^ 2 - ω ^ 2))) := by rfl

/-- At zero frequency ($\omega = 0$), the negated frequency response vanishes. -/
@[simp, grind =]
theorem rollNegFreqResp_zero (ω₀ n_θ c k_p k_d : ℝ) :
    rollNegFreqResp ω₀ n_θ c k_p k_d 0 = 0 := by
  rw [rollNegFreqResp_def]; simp

/-- Along the imaginary axis $s = j\omega$, $\tilde W(j\omega) = -W(j\omega)$. -/
theorem rollNegFreqResp_eq_neg_rollTransferFun (ω₀ n_θ c k_p k_d ω : ℝ) :
    rollNegFreqResp ω₀ n_θ c k_p k_d ω =
      -rollTransferFun ω₀ n_θ c k_p k_d (Complex.I * ω) := by
  rw [rollNegFreqResp_def, rollTransferFun_def]
  have hsq : (Complex.I * (ω : ℂ)) ^ 2 + 2 * (n_θ : ℂ) * (Complex.I * (ω : ℂ)) + (ω₀ : ℂ) ^ 2 =
      2 * (n_θ : ℂ) * (Complex.I * (ω : ℂ)) + ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hsq, neg_mul, neg_neg, div_mul_div_comm]

/-- General complex transfer-function formula $C (s I - A)^{-1} B = W(s)$ for the 3-state roll-fin
Lur'e realization off the poles $s = -c$ and $s^2 + 2 n_\theta s + \omega_0^2 = 0$. -/
theorem sisoTransferFun_rollLure_eq (ω₀ n_θ c k_p k_d : ℝ) {s : ℂ}
    (hs₁ : s + (c : ℂ) ≠ 0) (hs₂ : s ^ 2 + 2 * (n_θ : ℂ) * s + (ω₀ : ℂ) ^ 2 ≠ 0) :
    dotProduct (Complex.ofReal ∘ rollLureC c k_p k_d)
        ((s • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (rollLureA ω₀ n_θ c k_p k_d).map Complex.ofReal)⁻¹ *ᵥ
          (Complex.ofReal ∘ rollLureB)) =
      rollTransferFun ω₀ n_θ c k_p k_d s := by
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (rollLureA ω₀ n_θ c k_p k_d).map Complex.ofReal
  set D₁ : ℂ := s + (c : ℂ)
  set D₂ : ℂ := s ^ 2 + 2 * (n_θ : ℂ) * s + (ω₀ : ℂ) ^ 2
  have hunit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr ((det_sub_rollLureA ω₀ n_θ c k_p k_d s) ▸ mul_ne_zero hs₁ hs₂)
  set v : Fin 3 → ℂ := ![1 / D₂, s / D₂, -((k_d : ℂ) * s + (k_p : ℂ)) / (D₁ * D₂)]
  have hMv : M *ᵥ v = Complex.ofReal ∘ rollLureB := by
    dsimp only [M]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i
    · rw [rollLureA_def, rollLureB_def]; dsimp [v, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]; dsimp; ring
    · rw [rollLureA_def, rollLureB_def]; dsimp [v, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]; dsimp; push_cast
      have hnum : s * (s / D₂) - (-(ω₀ : ℂ) ^ 2 * (1 / D₂) + -(2 * (n_θ : ℂ)) * (s / D₂) +
          0 * (-((k_d : ℂ) * s + (k_p : ℂ)) / (D₁ * D₂))) = D₂ / D₂ := by dsimp only [D₂]; ring
      rw [hnum, div_self hs₂]
    · rw [rollLureA_def, rollLureB_def]; dsimp [v, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]; dsimp; push_cast
      field_simp [hs₁, hs₂]; dsimp only [D₁]; ring
  have hinv_v : M⁻¹ *ᵥ (Complex.ofReal ∘ rollLureB) = v := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  change dotProduct (Complex.ofReal ∘ rollLureC c k_p k_d)
      (M⁻¹ *ᵥ (Complex.ofReal ∘ rollLureB)) = rollTransferFun ω₀ n_θ c k_p k_d s
  rw [hinv_v, rollLureC_def, rollTransferFun_def]
  dsimp [v, dotProduct]; rw [Fin.sum_univ_three]; dsimp; push_cast
  have hD₁ : D₁ = s + (c : ℂ) := rfl
  have hD₂ : D₂ = s ^ 2 + 2 * (n_θ : ℂ) * s + (ω₀ : ℂ) ^ 2 := rfl
  rw [← hD₁, ← hD₂]; field_simp [hs₁, hs₂]; rw [hD₁]; ring

private lemma rollFreqDenom₁_ne_zero {c : ℝ} (hc : 0 < c) (ω : ℝ) :
    (Complex.I * (ω : ℂ) + (c : ℂ)) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, Complex.zero_re] at hre
  linarith

private lemma rollFreqDenom₂_ne_zero {ω₀ n_θ : ℝ} (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) ^ 2 + 2 * (n_θ : ℂ) * (Complex.I * (ω : ℂ)) + (ω₀ : ℂ) ^ 2) ≠ 0 := by
  intro h; have hlt := re_neg_of_quad_eq_zero hω₀ hn h
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self] at hlt
  exact lt_irrefl 0 hlt

/-- Exact bridge between `Matrix.sisoFreqResp` and $-\tilde W(j\omega) = W(j\omega)$. -/
theorem sisoFreqResp_rollLure_eq_neg_rollNegFreqResp {ω₀ n_θ c : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (k_p k_d ω : ℝ) :
    Matrix.sisoFreqResp (rollLureA ω₀ n_θ c k_p k_d) rollLureB (rollLureC c k_p k_d) ω =
      -rollNegFreqResp ω₀ n_θ c k_p k_d ω := by
  rw [Matrix.sisoFreqResp_def,
    sisoTransferFun_rollLure_eq ω₀ n_θ c k_p k_d
      (rollFreqDenom₁_ne_zero hc ω) (rollFreqDenom₂_ne_zero hω₀ hn ω),
    rollNegFreqResp_eq_neg_rollTransferFun, neg_neg]

/-- Closed-form expression for $\mathrm{Re}\,\tilde W(j\omega)$ along the imaginary axis. -/
theorem re_rollNegFreqResp_eq (ω₀ n_θ c k_p k_d ω : ℝ) :
    (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re =
      (ω ^ 2 * ((k_d * (c + 2 * n_θ) - k_p) * ω ^ 2 +
        (k_p * (ω₀ ^ 2 + 2 * c * n_θ) - k_d * c * ω₀ ^ 2))) /
      ((c ^ 2 + ω ^ 2) * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + 4 * n_θ ^ 2 * ω ^ 2)) := by
  rw [rollNegFreqResp_def, Complex.div_re]
  simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Complex.add_re, Complex.mul_im, one_mul,
    zero_add, Complex.add_im, add_zero, zero_sub, Complex.re_ofNat, Complex.im_ofNat, sub_zero,
    Complex.sub_re, Complex.sub_im, neg_mul, map_mul]
  rw [← add_div]; congr 1 <;> ring

/-! ## Incremental Stability Criterion and Linear-Gain Specialization -/

private lemma norm_mulVec_le {n m : Type*} [Fintype n] [Fintype m]
    (B_w : Matrix n m ℝ) (v : m → ℝ) :
    ‖B_w *ᵥ v‖ ≤ (∑ i : n, ∑ j : m, |B_w i j|) * ‖v‖ := by
  have hsum_nn : 0 ≤ ∑ i : n, ∑ j : m, |B_w i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hsum_nn (norm_nonneg v))]; intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ j : m, B_w i j * v j|
        ≤ ∑ j : m, |B_w i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : m, |B_w i j| * |v j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : m, |B_w i j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _)
    _ = (∑ j : m, |B_w i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ k : n, ∑ j : m, |B_w k j|) * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k => ∑ j : m, |B_w k j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg v)

private lemma eq_zero_of_le_exp_mul {C ε r M : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∃ s ≥ t, r ≤ C * Real.exp (-ε * s) * M) : r = 0 := by
  by_contra hne
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
  set K : ℝ := max (C * M / r) 0 + 2
  have hK1 : 1 < K := by dsimp only [K]; linarith [le_max_right (C * M / r) (0 : ℝ)]
  have hK_pos : 0 < K := by linarith
  have hlog : 0 < Real.log K := Real.log_pos hK1
  obtain ⟨s, hs, hle⟩ := hbound (Real.log K / ε) (div_pos hlog hε).le
  have hexp : Real.exp (-ε * s) ≤ K⁻¹ := by
    rw [← Real.exp_log hK_pos, ← Real.exp_neg, Real.exp_le_exp]
    have hεs : Real.log K ≤ s * ε := (div_le_iff₀ hε).mp hs
    linarith
  have hCM_lt : C * M < K * r := by
    have : C * M / r < K := lt_add_of_le_of_pos (le_max_left _ _) two_pos
    exact (div_lt_iff₀ hr_pos).mp this
  have hprod : C * Real.exp (-ε * s) * M ≤ (max (C * M) 0) * K⁻¹ := by
    have : C * Real.exp (-ε * s) * M = (C * M) * Real.exp (-ε * s) := by ring
    rw [this]
    calc (C * M) * Real.exp (-ε * s)
        ≤ max (C * M) 0 * Real.exp (-ε * s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max (C * M) 0 * K⁻¹ := mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
  have hlt : max (C * M) 0 * K⁻¹ < r := by
    rw [mul_inv_lt_iff₀ hK_pos]
    exact max_lt (by linarith) (mul_pos hr_pos hK_pos)
  linarith

/-- **Incremental stability criterion for SISO Lur'e systems**: if $A \in \mathbb{R}^{n \times n}$
is Hurwitz-stable, $k_f > 0$, and $\mathrm{Re}\,W(j\omega) < 1 / k_f$ for all
$\omega \in \mathbb{R}$, then for any disturbance matrix $B_w \in \mathbb{R}^{n \times m}$ there
exist $P = P^\top > 0$ and $\varepsilon, C_1, C_2 > 0$ yielding pointwise differential and
integrated quadratic Lyapunov decay, $B_w$-weighted supremum incremental and origin ISS, unique
unforced equilibrium convergence, and unique periodic entrainment for all
$[0, k_f]$-slope-restricted $h$. -/
theorem lure_incremental_stability_lemma1 {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B_h C : n → ℝ) (B_w : Matrix n m ℝ)
    {k_f : ℝ} (hk : 0 < k_f)
    (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B_h C ω).re < 1 / k_f) :
    ∃ (P : Matrix n n ℝ) (ε C₁ C₂ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (h : ℝ → ℝ) (w : ℝ → (m → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t : ℝ),
        Dynamics.SlopeRestricted k_f h →
        HasDerivAt x₁ (Dynamics.lureField A B_h C h (fun s => B_w *ᵥ w s) t (x₁ t)) t →
        HasDerivAt x₂ (Dynamics.lureField A B_h C h (fun s => B_w *ᵥ w s) t (x₂ t)) t →
        ∃ V' : ℝ, HasDerivAt (fun s => quadraticStorage P 0 (x₁ s - x₂ s)) V' t ∧
          V' ≤ -ε * quadraticStorage P 0 (x₁ t - x₂ t)) ∧
      (∀ (h : ℝ → ℝ) (w : ℝ → (m → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t₀ t₁ : ℝ),
        Dynamics.SlopeRestricted k_f h → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁
          (Dynamics.lureField A B_h C h (fun s => B_w *ᵥ w s) t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂
          (Dynamics.lureField A B_h C h (fun s => B_w *ᵥ w s) t (x₂ t)) t) →
        ∀ t ∈ Icc t₀ t₁,
          quadraticStorage P 0 (x₁ t - x₂ t) ≤
            Real.exp (-ε * (t - t₀)) * quadraticStorage P 0 (x₁ t₀ - x₂ t₀)) ∧
      (∀ (h : ℝ → ℝ) (w₁ w₂ : ℝ → (m → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t : ℝ),
        Dynamics.SlopeRestricted k_f h → 0 ≤ t →
        ContinuousOn x₁ (Icc 0 t) → ContinuousOn x₂ (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x₁
          (Dynamics.lureField A B_h C h (fun r => B_w *ᵥ w₁ r) s (x₁ s)) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x₂
          (Dynamics.lureField A B_h C h (fun r => B_w *ᵥ w₂ r) s (x₂ s)) s) →
        BddAbove ((fun s => ‖w₁ s - w₂ s‖) '' Icc 0 t) →
        ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x₁ 0 - x₂ 0‖ +
          C₂ * sSup ((fun s => ‖w₁ s - w₂ s‖) '' Icc 0 t)) ∧
      (∀ (h : ℝ → ℝ) (w : ℝ → (m → ℝ)) (x : ℝ → (n → ℝ)) (t : ℝ),
        Dynamics.SlopeRestricted k_f h → h 0 = 0 → 0 ≤ t →
        ContinuousOn x (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x
          (Dynamics.lureField A B_h C h (fun r => B_w *ᵥ w r) s (x s)) s) →
        BddAbove ((fun s => ‖w s‖) '' Icc 0 t) →
        ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖ +
          C₂ * sSup ((fun s => ‖w s‖) '' Icc 0 t)) ∧
      (∀ h : ℝ → ℝ, Dynamics.SlopeRestricted k_f h →
        ∃! xStar : n → ℝ, Dynamics.lureField A B_h C h 0 0 xStar = 0 ∧
          (∀ x : ℝ → (n → ℝ),
            (∀ t, HasDerivAt x (Dynamics.lureField A B_h C h 0 t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xStar‖) ∧
          (h 0 = 0 → xStar = 0)) ∧
      (∀ (h : ℝ → ℝ) (w : ℝ → (m → ℝ)) (T : ℝ),
        Dynamics.SlopeRestricted k_f h → 0 < T → Continuous w → Function.Periodic w T →
        ∃! xPer : ℝ → (n → ℝ),
          ODE.IsNonautPeriodicODESol T
            (Dynamics.lureField A B_h C h (fun s => B_w *ᵥ w s)) xPer ∧
          ∀ x : ℝ → (n → ℝ),
            (∀ t, HasDerivAt x
              (Dynamics.lureField A B_h C h (fun s => B_w *ᵥ w s) t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖) := by
  have hfreq' : ∀ ω : ℝ, (Matrix.sisoFreqResp A B_h C ω).re < k_f⁻¹ :=
    fun ω => by simpa only [one_div] using hfreq ω
  obtain ⟨P, ε₀, hP_symm, hP_pos, hε₀, hkyp⟩ :=
    Matrix.exists_posDef_kyp_of_hurwitz_freq_lt A hA B_h C hk hfreq'
  obtain ⟨_, ε₁, C₁, C₂₀, _, _, hε₁, hC₁, hC₂₀, _, hiss, horig, heq, hper⟩ :=
    Dynamics.lure_circle_criterion hA B_h C hk hfreq'
  set ε : ℝ := min (ε₀ / 4) ε₁
  have hε_pos : 0 < ε := lt_min (by positivity) hε₁
  have hε_le₀ : ε ≤ ε₀ := le_trans (min_le_left _ _) (by linarith)
  have hε_le₁ : ε ≤ ε₁ := min_le_right _ _
  set L_Bw : ℝ := ∑ i : n, ∑ j : m, |B_w i j|
  have hL_nn : 0 ≤ L_Bw := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set C₂ : ℝ := C₂₀ * (L_Bw + 1)
  have hC₂_pos : 0 < C₂ := mul_pos hC₂₀ (by linarith)
  have hexp_mono : ∀ {a b r : ℝ}, a ≤ b → 0 ≤ r → Real.exp (-b * r) ≤ Real.exp (-a * r) :=
    fun hab hr => Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨P, ε, C₁, C₂, hP_symm, hP_pos, hε_pos, hC₁, hC₂_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h w x₁ x₂ t hh hx₁ hx₂
    obtain ⟨V', hV', hle⟩ :=
      Dynamics.lure_quadratic_lyapunov_decay_deriv hP_symm hkyp hk hh hx₁ hx₂
    have hV_nn := quadraticStorage_nonneg_of_posSemidef hP_pos.posSemidef 0 (x₁ t - x₂ t)
    exact ⟨V', hV', hle.trans (by nlinarith)⟩
  · intro h w x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c hx₁ hx₂ t ht
    exact (Dynamics.lure_quadratic_lyapunov_decay hP_symm hkyp hk hh hx₁c hx₂c hx₁ hx₂ t ht).trans
      (mul_le_mul_of_nonneg_right (hexp_mono hε_le₀ (sub_nonneg.mpr ht.1))
        (quadraticStorage_nonneg_of_posSemidef hP_pos.posSemidef 0 _))
  · intro h w₁ w₂ x₁ x₂ t hh ht hx₁c hx₂c hx₁ hx₂ hbdd
    set M_w : ℝ := sSup ((fun s => ‖w₁ s - w₂ s‖) '' Icc 0 t)
    have hMw_nn : 0 ≤ M_w :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr ht, rfl⟩)
    have hdbnd : ∀ s ∈ Ioo 0 t, ‖B_w *ᵥ w₁ s - B_w *ᵥ w₂ s‖ ≤ (L_Bw + 1) * M_w := fun s hs => by
      rw [← Matrix.mulVec_sub]
      have hws : ‖w₁ s - w₂ s‖ ≤ M_w := le_csSup hbdd ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      exact (norm_mulVec_le B_w _).trans (by nlinarith [norm_nonneg (w₁ s - w₂ s)])
    have hbound := hiss h (fun r => B_w *ᵥ w₁ r) (fun r => B_w *ᵥ w₂ r) x₁ x₂ 0 t
      ((L_Bw + 1) * M_w) hh (mul_nonneg (by linarith) hMw_nn) ht hx₁c hx₂c hx₁ hx₂ hdbnd
      t (right_mem_Icc.mpr ht)
    rw [sub_zero] at hbound
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp_mono hε_le₁ ht) hC₁.le) (norm_nonneg (x₁ 0 - x₂ 0))
    dsimp only [C₂, M_w] at hbound ⊢; linarith
  · intro h w x t hh hh0 ht hxc hx hbdd
    set M_w : ℝ := sSup ((fun s => ‖w s‖) '' Icc 0 t)
    have hMw_nn : 0 ≤ M_w :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr ht, rfl⟩)
    have hdbnd : ∀ s ∈ Ioo 0 t, ‖B_w *ᵥ w s‖ ≤ (L_Bw + 1) * M_w := fun s hs => by
      have hws : ‖w s‖ ≤ M_w := le_csSup hbdd ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      exact (norm_mulVec_le B_w _).trans (by nlinarith [norm_nonneg (w s)])
    have hbound := horig h (fun r => B_w *ᵥ w r) x 0 t ((L_Bw + 1) * M_w) hh hh0
      (mul_nonneg (by linarith) hMw_nn) ht hxc hx hdbnd t (right_mem_Icc.mpr ht)
    rw [sub_zero] at hbound
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp_mono hε_le₁ ht) hC₁.le) (norm_nonneg (x 0))
    dsimp only [C₂, M_w] at hbound ⊢; linarith
  · intro h hh
    obtain ⟨xStar, ⟨heq0, hconv, hx0⟩, _⟩ := heq h hh
    refine ⟨xStar, ⟨heq0, fun x hx t ht => (hconv x hx t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_mono hε_le₁ ht) hC₁.le)
        (norm_nonneg _)), hx0⟩, ?_⟩
    intro y ⟨hy0, _, _⟩
    have hy_sol : ∀ s, HasDerivAt (fun _ => y) (Dynamics.lureField A B_h C h 0 s y) s := fun s =>
      (hasDerivAt_const s y).congr_deriv
        (by simpa only [Dynamics.lureField_apply, Pi.zero_apply] using hy0.symm)
    have hzero : ‖y - xStar‖ = 0 := eq_zero_of_le_exp_mul hε₁ (norm_nonneg _) fun t ht =>
      ⟨t, le_rfl, hconv (fun _ => y) hy_sol t ht⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro h w T hh hT hw_cont hw_per
    have hd_cont : Continuous (fun s => B_w *ᵥ w s) :=
      (Matrix.mulVecLin B_w).continuous_of_finiteDimensional.comp hw_cont
    have hd_per : Function.Periodic (fun s => B_w *ᵥ w s) T :=
      fun s => by dsimp only; rw [hw_per s]
    obtain ⟨xPer, ⟨hsol, hconv⟩, _⟩ := hper h (fun s => B_w *ᵥ w s) T hh hT hd_cont hd_per
    refine ⟨xPer, ⟨hsol, fun x hx t ht => (hconv x hx t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_mono hε_le₁ ht) hC₁.le)
        (norm_nonneg _))⟩, ?_⟩
    intro y ⟨hysol, _⟩
    funext s
    have hzero : ‖y s - xPer s‖ = 0 := eq_zero_of_le_exp_mul hε₁ (norm_nonneg _) fun t ht => by
      obtain ⟨k, hk_nat⟩ := exists_nat_gt ((t - s) / T)
      have hs_ge : t ≤ s + (k : ℝ) * T := by have := (div_lt_iff₀ hT).mp hk_nat; linarith
      have hstep := hconv y hysol.2 (s + (k : ℝ) * T) (ht.trans hs_ge)
      have hyk : y (s + (k : ℝ) * T) = y s := by simpa only [mul_comm] using hysol.1.nat_mul k s
      have hxk : xPer (s + (k : ℝ) * T) = xPer s := by
        simpa only [mul_comm] using hsol.1.nat_mul k s
      exact ⟨s + (k : ℝ) * T, hs_ge, by rwa [hyk, hxk] at hstep⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Linear-gain specialization of the incremental stability criterion: every linear feedback gain
$h(y) = k y$ with $k \in [0, k_f]$ yields uniform exponential stability of the origin. -/
theorem lure_linear_gain_exponential_stability {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B_h C : n → ℝ)
    {k_f : ℝ} (hk : 0 < k_f)
    (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B_h C ω).re < 1 / k_f) :
    ∃ C₁ ε : ℝ, 0 < C₁ ∧ 0 < ε ∧
      ∀ k ∈ Icc 0 k_f, ∀ x : ℝ → (n → ℝ),
        (∀ t, HasDerivAt x (Dynamics.lureField A B_h C (fun y => k * y) 0 t (x t)) t) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖ := by
  obtain ⟨_, ε, C₁, _, _, _, hε, hC₁, _, _, _, _, _, heq, _⟩ :=
    lure_incremental_stability_lemma1 hA B_h C (0 : Matrix n (Fin 1) ℝ) hk hfreq
  refine ⟨C₁, ε, hC₁, hε, fun k hk_mem x hx t ht => ?_⟩
  obtain ⟨xStar, ⟨_, hconv, hx0⟩, -⟩ :=
    heq (fun y => k * y) (Dynamics.slopeRestricted_const_mul hk_mem.1 hk_mem.2)
  simpa only [hx0 (mul_zero k), sub_zero] using hconv x hx t ht

/-! ## Closed-Loop Roll–Fin Incremental Stability Corollaries -/

/-- Disturbance input matrix $B_w \in \mathbb{R}^{3 \times 1}$ mapping the scalar wave moment
$m_w(t)$ into the 3-state roll-fin Lur'e dynamics. -/
def rollLureBw : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of (fun i _ => rollLureB i)

/-- Definitional expansion of `rollLureBw`. -/
theorem rollLureBw_def : rollLureBw = Matrix.of (fun i _ => rollLureB i) := by rfl

/-- Applying `rollLureBw` to `![m_w t]` reproduces `rollLureDisturbance m_w t`. -/
theorem rollLureBw_mulVec_eq (m_w : ℝ → ℝ) (t : ℝ) :
    rollLureBw *ᵥ ![m_w t] = rollLureDisturbance m_w t := by
  ext i; rw [rollLureBw_def, rollLureDisturbance_def]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Closed-loop roll-fin incremental stability criterion**: under $\omega_0, n_\theta, c, k_f > 0$
and $\mathrm{Re}\,\tilde W(j\omega) + 1 / k_f > 0$ for all $\omega \in \mathbb{R}$, the 3-state
closed-loop roll-fin Lur'e system satisfies differential and integrated Lyapunov decay, scalar
wave-disturbance supremum incremental and origin ISS, unique equilibrium convergence, and unique
periodic entrainment for every $[0, k_f]$-slope-restricted nonlinearity $h$. -/
theorem closedLoopRollFin_incremental_stability {ω₀ n_θ c k_f : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (hk : 0 < k_f) (k_p k_d : ℝ)
    (hfreq : ∀ ω : ℝ, 0 < (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re + 1 / k_f) :
    let A := rollLureA ω₀ n_θ c k_p k_d
    let B := rollLureB
    let C := rollLureC c k_p k_d
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ε C₁ C₂ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (h m_w : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t : ℝ),
        Dynamics.SlopeRestricted k_f h →
        HasDerivAt x₁ (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₁ t)) t →
        HasDerivAt x₂ (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₂ t)) t →
        ∃ V' : ℝ, HasDerivAt (fun s => quadraticStorage P 0 (x₁ s - x₂ s)) V' t ∧
          V' ≤ -ε * quadraticStorage P 0 (x₁ t - x₂ t)) ∧
      (∀ (h m_w : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t₀ t₁ : ℝ),
        Dynamics.SlopeRestricted k_f h → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁
          (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂
          (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₂ t)) t) →
        ∀ t ∈ Icc t₀ t₁,
          quadraticStorage P 0 (x₁ t - x₂ t) ≤
            Real.exp (-ε * (t - t₀)) * quadraticStorage P 0 (x₁ t₀ - x₂ t₀)) ∧
      (∀ (h m_w₁ m_w₂ : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t : ℝ),
        Dynamics.SlopeRestricted k_f h → 0 ≤ t →
        ContinuousOn x₁ (Icc 0 t) → ContinuousOn x₂ (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x₁
          (Dynamics.lureField A B C h (rollLureDisturbance m_w₁) s (x₁ s)) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x₂
          (Dynamics.lureField A B C h (rollLureDisturbance m_w₂) s (x₂ s)) s) →
        BddAbove ((fun s => |m_w₁ s - m_w₂ s|) '' Icc 0 t) →
        ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x₁ 0 - x₂ 0‖ +
          C₂ * sSup ((fun s => |m_w₁ s - m_w₂ s|) '' Icc 0 t)) ∧
      (∀ (h m_w : ℝ → ℝ) (x : ℝ → (Fin 3 → ℝ)) (t : ℝ),
        Dynamics.SlopeRestricted k_f h → h 0 = 0 → 0 ≤ t →
        ContinuousOn x (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x
          (Dynamics.lureField A B C h (rollLureDisturbance m_w) s (x s)) s) →
        BddAbove ((fun s => |m_w s|) '' Icc 0 t) →
        ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖ +
          C₂ * sSup ((fun s => |m_w s|) '' Icc 0 t)) ∧
      (∀ h : ℝ → ℝ, Dynamics.SlopeRestricted k_f h →
        ∃! xStar : Fin 3 → ℝ, Dynamics.lureField A B C h 0 0 xStar = 0 ∧
          (∀ x : ℝ → (Fin 3 → ℝ),
            (∀ t, HasDerivAt x (Dynamics.lureField A B C h 0 t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xStar‖) ∧
          (h 0 = 0 → xStar = 0)) ∧
      (∀ (h m_w : ℝ → ℝ) (T : ℝ),
        Dynamics.SlopeRestricted k_f h → 0 < T → Continuous m_w → Function.Periodic m_w T →
        ∃! xPer : ℝ → (Fin 3 → ℝ),
          ODE.IsNonautPeriodicODESol T
            (Dynamics.lureField A B C h (rollLureDisturbance m_w)) xPer ∧
          ∀ x : ℝ → (Fin 3 → ℝ),
            (∀ t, HasDerivAt x
              (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖) := by
  dsimp only
  have hfreq_siso : ∀ ω : ℝ, (Matrix.sisoFreqResp (rollLureA ω₀ n_θ c k_p k_d) rollLureB
      (rollLureC c k_p k_d) ω).re < 1 / k_f := fun ω => by
    rw [sisoFreqResp_rollLure_eq_neg_rollNegFreqResp hω₀ hn hc, Complex.neg_re]; linarith [hfreq ω]
  obtain ⟨P, ε, C₁, C₂, hPsym, hPpos, hε, hC₁, hC₂, hderiv, hlyap, hiss, horig, heq, hper⟩ :=
    lure_incremental_stability_lemma1 (isHurwitzStable_rollLureA hω₀ hn hc k_p k_d)
      rollLureB (rollLureC c k_p k_d) rollLureBw hk hfreq_siso
  have hdist : ∀ m_w : ℝ → ℝ, (fun s => rollLureBw *ᵥ ![m_w s]) = rollLureDisturbance m_w :=
    fun m_w => funext fun s => rollLureBw_mulVec_eq m_w s
  refine ⟨P, ε, C₁, C₂, hPsym, hPpos, hε, hC₁, hC₂, ?_, ?_, ?_, ?_, heq, ?_⟩
  · intro h m_w x₁ x₂ t hh hx₁ hx₂
    exact hderiv h (fun s => ![m_w s]) x₁ x₂ t hh (by rwa [hdist]) (by rwa [hdist])
  · intro h m_w x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c hx₁ hx₂ t ht
    exact hlyap h (fun s => ![m_w s]) x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c
      (fun s hs => by rw [hdist]; exact hx₁ s hs) (fun s hs => by rw [hdist]; exact hx₂ s hs) t ht
  · intro h m_w₁ m_w₂ x₁ x₂ t hh ht hx₁c hx₂c hx₁ hx₂ hbdd
    have hnorm : (fun s => ‖(![m_w₁ s] : Fin 1 → ℝ) - ![m_w₂ s]‖) =
        (fun s => |m_w₁ s - m_w₂ s|) := funext fun s => by
      have hsub : (![m_w₁ s] : Fin 1 → ℝ) - ![m_w₂ s] = ![m_w₁ s - m_w₂ s] := by
        ext i; fin_cases i; rfl
      rw [hsub, norm_finOne]
    have hbound := hiss h (fun s => ![m_w₁ s]) (fun s => ![m_w₂ s]) x₁ x₂ t hh ht hx₁c hx₂c
      (fun s hs => by rw [hdist]; exact hx₁ s hs) (fun s hs => by rw [hdist]; exact hx₂ s hs)
      (by rwa [hnorm])
    rwa [hnorm] at hbound
  · intro h m_w x t hh hh0 ht hxc hx hbdd
    have hnorm : (fun s => ‖(![m_w s] : Fin 1 → ℝ)‖) = (fun s => |m_w s|) :=
      funext fun s => norm_finOne (m_w s)
    have hbound := horig h (fun s => ![m_w s]) x t hh hh0 ht hxc
      (fun s hs => by rw [hdist]; exact hx s hs) (by rwa [hnorm])
    rwa [hnorm] at hbound
  · intro h m_w T hh hT hm_cont hm_per
    simpa only [hdist] using hper h (fun s => ![m_w s]) T hh hT
      (continuous_pi fun i => by fin_cases i; exact hm_cont)
      (fun s => by ext i; fin_cases i; exact hm_per s)

private lemma rollLureState_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    rollLureState (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) =
      rollLureState a₁ b₁ c₁ - rollLureState a₂ b₂ c₂ := by
  ext i; fin_cases i <;> simp [rollLureState_def]

/-- Scalar-trajectory incremental stability corollary for coupled roll-fin solutions satisfying
`SatisfiesClosedLoopRollFin` under a shared disturbance $m_w$: yields differential and integrated
quadratic Lyapunov decay and exponential norm contraction for the state difference. -/
theorem closedLoopRollFin_scalar_incremental_stability {ω₀ n_θ c k_f : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (hk : 0 < k_f) (k_p k_d : ℝ)
    (hfreq : ∀ ω : ℝ, 0 < (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re + 1 / k_f) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ε C₁ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧
      (∀ (h m_w θ₁ θ₁' θ₁'' δ₁ δ₁' θ₂ θ₂' θ₂'' δ₂ δ₂' : ℝ → ℝ) (t : ℝ),
        Dynamics.SlopeRestricted k_f h →
        HasDerivAt θ₁ (θ₁' t) t → HasDerivAt θ₁' (θ₁'' t) t → HasDerivAt δ₁ (δ₁' t) t →
        HasDerivAt θ₂ (θ₂' t) t → HasDerivAt θ₂' (θ₂'' t) t → HasDerivAt δ₂ (δ₂' t) t →
        SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ₁ θ₁' θ₁'' δ₁ δ₁' t →
        SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ₂ θ₂' θ₂'' δ₂ δ₂' t →
        ∃ V' : ℝ,
          HasDerivAt (fun s => quadraticStorage P 0
            (rollLureState (θ₁ s - θ₂ s) (θ₁' s - θ₂' s) (δ₁ s - δ₂ s))) V' t ∧
          V' ≤ -ε * quadraticStorage P 0
            (rollLureState (θ₁ t - θ₂ t) (θ₁' t - θ₂' t) (δ₁ t - δ₂ t))) ∧
      (∀ (h m_w θ₁ θ₁' θ₁'' δ₁ δ₁' θ₂ θ₂' θ₂'' δ₂ δ₂' : ℝ → ℝ) (t₀ t₁ : ℝ),
        Dynamics.SlopeRestricted k_f h → t₀ ≤ t₁ →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt θ₁ (θ₁' t) t) →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt θ₁' (θ₁'' t) t) →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt δ₁ (δ₁' t) t) →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt θ₂ (θ₂' t) t) →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt θ₂' (θ₂'' t) t) →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt δ₂ (δ₂' t) t) →
        (∀ t ∈ Ioo t₀ t₁,
          SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ₁ θ₁' θ₁'' δ₁ δ₁' t) →
        (∀ t ∈ Ioo t₀ t₁,
          SatisfiesClosedLoopRollFin ω₀ n_θ c k_p k_d h m_w θ₂ θ₂' θ₂'' δ₂ δ₂' t) →
        ∀ t ∈ Icc t₀ t₁,
          quadraticStorage P 0
            (rollLureState (θ₁ t - θ₂ t) (θ₁' t - θ₂' t) (δ₁ t - δ₂ t)) ≤
            Real.exp (-ε * (t - t₀)) * quadraticStorage P 0
              (rollLureState (θ₁ t₀ - θ₂ t₀) (θ₁' t₀ - θ₂' t₀) (δ₁ t₀ - δ₂ t₀)) ∧
          ‖rollLureState (θ₁ t - θ₂ t) (θ₁' t - θ₂' t) (δ₁ t - δ₂ t)‖ ≤
            C₁ * Real.exp (-ε * (t - t₀)) *
              ‖rollLureState (θ₁ t₀ - θ₂ t₀) (θ₁' t₀ - θ₂' t₀) (δ₁ t₀ - δ₂ t₀)‖) := by
  have hfreq_siso : ∀ ω : ℝ, (Matrix.sisoFreqResp (rollLureA ω₀ n_θ c k_p k_d) rollLureB
      (rollLureC c k_p k_d) ω).re < k_f⁻¹ := fun ω => by
    rw [sisoFreqResp_rollLure_eq_neg_rollNegFreqResp hω₀ hn hc, Complex.neg_re, ← one_div]
    linarith [hfreq ω]
  obtain ⟨P, ε₁, _, _, hPsym, hPpos, hε₁, _, _, hderiv, hlyap, _, _, _, _⟩ :=
    closedLoopRollFin_incremental_stability hω₀ hn hc hk k_p k_d hfreq
  obtain ⟨C₁, ε₂, hC₁, hε₂, hcontr⟩ := Dynamics.lure_same_input_contraction
    (isHurwitzStable_rollLureA hω₀ hn hc k_p k_d) rollLureB (rollLureC c k_p k_d) hk hfreq_siso
  set ε : ℝ := min ε₁ ε₂
  refine ⟨P, ε, C₁, hPsym, hPpos, lt_min hε₁ hε₂, hC₁, ?_, ?_⟩
  · intro h m_w θ₁ θ₁' θ₁'' δ₁ δ₁' θ₂ θ₂' θ₂'' δ₂ δ₂' t hh
      hθ₁ hθ₁' hδ₁ hθ₂ hθ₂' hδ₂ hsat₁ hsat₂
    obtain ⟨V', hV', hle⟩ := hderiv h m_w _ _ t hh
      ((hasDerivAt_rollLureState_lureField_iff ω₀ n_θ c k_p k_d hθ₁ hθ₁' hδ₁).mpr hsat₁)
      ((hasDerivAt_rollLureState_lureField_iff ω₀ n_θ c k_p k_d hθ₂ hθ₂' hδ₂).mpr hsat₂)
    have hV_nn := quadraticStorage_nonneg_of_posSemidef hPpos.posSemidef 0
      (rollLureState (θ₁ t) (θ₁' t) (δ₁ t) - rollLureState (θ₂ t) (θ₂' t) (δ₂ t))
    exact ⟨V', by simpa only [rollLureState_sub] using hV', by
      rw [rollLureState_sub]; exact hle.trans (by nlinarith [min_le_left ε₁ ε₂])⟩
  · intro h m_w θ₁ θ₁' θ₁'' δ₁ δ₁' θ₂ θ₂' θ₂'' δ₂ δ₂' t₀ t₁ hh ht₀₁
      hθ₁ hθ₁' hδ₁ hθ₂ hθ₂' hδ₂ hsat₁ hsat₂ t ht
    let x₁ := fun s => rollLureState (θ₁ s) (θ₁' s) (δ₁ s)
    let x₂ := fun s => rollLureState (θ₂ s) (θ₂' s) (δ₂ s)
    have hx₁c : ContinuousOn x₁ (Icc t₀ t₁) := fun s hs =>
      (hasDerivAt_rollLureState (hθ₁ s hs) (hθ₁' s hs) (hδ₁ s hs)).continuousAt.continuousWithinAt
    have hx₂c : ContinuousOn x₂ (Icc t₀ t₁) := fun s hs =>
      (hasDerivAt_rollLureState (hθ₂ s hs) (hθ₂' s hs) (hδ₂ s hs)).continuousAt.continuousWithinAt
    have hx₁d : ∀ s ∈ Ioo t₀ t₁, HasDerivAt x₁ (Dynamics.lureField (rollLureA ω₀ n_θ c k_p k_d)
        rollLureB (rollLureC c k_p k_d) h (rollLureDisturbance m_w) s (x₁ s)) s := fun s hs =>
      (hasDerivAt_rollLureState_lureField_iff ω₀ n_θ c k_p k_d (hθ₁ s (Ioo_subset_Icc_self hs))
        (hθ₁' s (Ioo_subset_Icc_self hs)) (hδ₁ s (Ioo_subset_Icc_self hs))).mpr (hsat₁ s hs)
    have hx₂d : ∀ s ∈ Ioo t₀ t₁, HasDerivAt x₂ (Dynamics.lureField (rollLureA ω₀ n_θ c k_p k_d)
        rollLureB (rollLureC c k_p k_d) h (rollLureDisturbance m_w) s (x₂ s)) s := fun s hs =>
      (hasDerivAt_rollLureState_lureField_iff ω₀ n_θ c k_p k_d (hθ₂ s (Ioo_subset_Icc_self hs))
        (hθ₂' s (Ioo_subset_Icc_self hs)) (hδ₂ s (Ioo_subset_Icc_self hs))).mpr (hsat₂ s hs)
    have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    simp only [rollLureState_sub]
    refine ⟨(hlyap h m_w x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c hx₁d hx₂d t ht).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [min_le_left ε₁ ε₂]))
          (quadraticStorage_nonneg_of_posSemidef hPpos.posSemidef 0 _)),
      (hcontr h (rollLureDisturbance m_w) x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c hx₁d hx₂d t ht).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_right ε₁ ε₂]))
            hC₁.le) (norm_nonneg _))⟩

/-- Specialization of `closedLoopRollFin_incremental_stability` to the concrete saturated zero-speed
drag rate-moment curve `saturatedZeroSpeedTorque k₀₂ ω_fmax` with maximal incremental slope
`maxTorqueSlope k₀₂ ω_fmax = 2 * k₀₂ * ω_fmax`. -/
theorem closedLoopRollFin_incremental_stability_saturatedTorque {ω₀ n_θ c k₀₂ ω_fmax : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (hk₀₂ : 0 < k₀₂) (hω_max : 0 < ω_fmax)
    (k_p k_d : ℝ)
    (hfreq : ∀ ω : ℝ,
      0 < (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re + 1 / maxTorqueSlope k₀₂ ω_fmax) :
    let A := rollLureA ω₀ n_θ c k_p k_d
    let B := rollLureB
    let C := rollLureC c k_p k_d
    let h := saturatedZeroSpeedTorque k₀₂ ω_fmax
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ε C₁ C₂ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (m_w : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t : ℝ),
        HasDerivAt x₁ (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₁ t)) t →
        HasDerivAt x₂ (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₂ t)) t →
        ∃ V' : ℝ, HasDerivAt (fun s => quadraticStorage P 0 (x₁ s - x₂ s)) V' t ∧
          V' ≤ -ε * quadraticStorage P 0 (x₁ t - x₂ t)) ∧
      (∀ (m_w : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t₀ t₁ : ℝ),
        t₀ ≤ t₁ → ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁
          (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂
          (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₂ t)) t) →
        ∀ t ∈ Icc t₀ t₁,
          quadraticStorage P 0 (x₁ t - x₂ t) ≤
            Real.exp (-ε * (t - t₀)) * quadraticStorage P 0 (x₁ t₀ - x₂ t₀)) ∧
      (∀ (m_w₁ m_w₂ : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t : ℝ),
        0 ≤ t → ContinuousOn x₁ (Icc 0 t) → ContinuousOn x₂ (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x₁
          (Dynamics.lureField A B C h (rollLureDisturbance m_w₁) s (x₁ s)) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x₂
          (Dynamics.lureField A B C h (rollLureDisturbance m_w₂) s (x₂ s)) s) →
        BddAbove ((fun s => |m_w₁ s - m_w₂ s|) '' Icc 0 t) →
        ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x₁ 0 - x₂ 0‖ +
          C₂ * sSup ((fun s => |m_w₁ s - m_w₂ s|) '' Icc 0 t)) ∧
      (∀ (m_w : ℝ → ℝ) (x : ℝ → (Fin 3 → ℝ)) (t : ℝ),
        0 ≤ t → ContinuousOn x (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt x
          (Dynamics.lureField A B C h (rollLureDisturbance m_w) s (x s)) s) →
        BddAbove ((fun s => |m_w s|) '' Icc 0 t) →
        ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖ +
          C₂ * sSup ((fun s => |m_w s|) '' Icc 0 t)) ∧
      (∀ (x : ℝ → (Fin 3 → ℝ)),
        (∀ t, HasDerivAt x (Dynamics.lureField A B C h 0 t (x t)) t) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖) ∧
      (∀ (m_w : ℝ → ℝ) (T : ℝ),
        0 < T → Continuous m_w → Function.Periodic m_w T →
        ∃! xPer : ℝ → (Fin 3 → ℝ),
          ODE.IsNonautPeriodicODESol T (Dynamics.lureField A B C h (rollLureDisturbance m_w))
            xPer ∧
          ∀ x : ℝ → (Fin 3 → ℝ),
            (∀ t, HasDerivAt x
              (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖) := by
  dsimp only
  have hkf : 0 < maxTorqueSlope k₀₂ ω_fmax := by rw [maxTorqueSlope_def]; positivity
  have hsr := slopeRestricted_saturatedZeroSpeedTorque hk₀₂.le hω_max.le
  have hh0 := saturatedZeroSpeedTorque_zero hω_max.le k₀₂
  obtain ⟨P, ε, C₁, C₂, hPsym, hPpos, hε, hC₁, hC₂, hderiv, hlyap, hiss, horig, heq, hper⟩ :=
    closedLoopRollFin_incremental_stability hω₀ hn hc hkf k_p k_d hfreq
  refine ⟨P, ε, C₁, C₂, hPsym, hPpos, hε, hC₁, hC₂,
    fun m_w x₁ x₂ t => hderiv _ m_w x₁ x₂ t hsr,
    fun m_w x₁ x₂ t₀ t₁ => hlyap _ m_w x₁ x₂ t₀ t₁ hsr,
    fun m_w₁ m_w₂ x₁ x₂ t => hiss _ m_w₁ m_w₂ x₁ x₂ t hsr,
    fun m_w x t => horig _ m_w x t hsr hh0, ?_, fun m_w T => hper _ m_w T hsr⟩
  intro x hx t ht
  obtain ⟨xStar, ⟨_, hconv, hx0⟩, -⟩ := heq _ hsr
  simpa only [hx0 hh0, sub_zero] using hconv x hx t ht

/-! ## Gain-Set Convexity, Small-Gain Feasibility, and Proportional Scaling -/

/-- Set of PD gain pairs $(k_p, k_d) \in \mathbb{R}^2$ satisfying
$\mathrm{Re}\,\tilde W(j\omega) + 1 / k_f > 0$ for all $\omega \in \mathbb{R}$. -/
def feasibleRollGainSet (ω₀ n_θ c k_f : ℝ) : Set (ℝ × ℝ) :=
  {g | ∀ ω : ℝ, 0 < (rollNegFreqResp ω₀ n_θ c g.1 g.2 ω).re + 1 / k_f}

/-- Definitional expansion of `feasibleRollGainSet`. -/
theorem feasibleRollGainSet_def (ω₀ n_θ c k_f : ℝ) :
    feasibleRollGainSet ω₀ n_θ c k_f =
      {g | ∀ ω : ℝ, 0 < (rollNegFreqResp ω₀ n_θ c g.1 g.2 ω).re + 1 / k_f} := by rfl

/-- Membership characterization for `feasibleRollGainSet`. -/
@[simp, grind =]
theorem mem_feasibleRollGainSet_iff (ω₀ n_θ c k_f : ℝ) (g : ℝ × ℝ) :
    g ∈ feasibleRollGainSet ω₀ n_θ c k_f ↔
      ∀ ω : ℝ, 0 < (rollNegFreqResp ω₀ n_θ c g.1 g.2 ω).re + 1 / k_f := by rfl

/-- At zero control gains $(k_p, k_d) = (0, 0)$, the frequency response vanishes identically. -/
@[simp, grind =]
theorem rollNegFreqResp_zero_gains (ω₀ n_θ c ω : ℝ) :
    rollNegFreqResp ω₀ n_θ c 0 0 ω = 0 := by
  rw [rollNegFreqResp_def]; simp

/-- Additivity of $\mathrm{Re}\,\tilde W(j\omega)$ in the PD gain pair $(k_p, k_d)$. -/
theorem re_rollNegFreqResp_add (ω₀ n_θ c k_p₁ k_d₁ k_p₂ k_d₂ ω : ℝ) :
    (rollNegFreqResp ω₀ n_θ c (k_p₁ + k_p₂) (k_d₁ + k_d₂) ω).re =
      (rollNegFreqResp ω₀ n_θ c k_p₁ k_d₁ ω).re +
        (rollNegFreqResp ω₀ n_θ c k_p₂ k_d₂ ω).re := by
  simp only [re_rollNegFreqResp_eq, ← add_div]; congr 1; ring

/-- Homogeneity of $\mathrm{Re}\,\tilde W(j\omega)$ under scaling $(k_p, k_d)$. -/
theorem re_rollNegFreqResp_smul (ω₀ n_θ c a k_p k_d ω : ℝ) :
    (rollNegFreqResp ω₀ n_θ c (a * k_p) (a * k_d) ω).re =
      a * (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re := by
  simp only [re_rollNegFreqResp_eq, ← mul_div_assoc]; congr 1; ring

/-- Linear decomposition of $\mathrm{Re}\,\tilde W(j\omega)$ into unit-$k_p$ and unit-$k_d$
basis responses. -/
theorem re_rollNegFreqResp_linear_decomp (ω₀ n_θ c k_p k_d ω : ℝ) :
    (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re =
      k_p * (rollNegFreqResp ω₀ n_θ c 1 0 ω).re +
        k_d * (rollNegFreqResp ω₀ n_θ c 0 1 ω).re := by
  simp only [re_rollNegFreqResp_eq, ← mul_div_assoc, ← add_div]; congr 1; ring

/-- For fixed $c$, the feasible gain set `feasibleRollGainSet ω₀ n_θ c k_f` is convex. -/
theorem convex_feasibleRollGainSet (ω₀ n_θ c : ℝ) {k_f : ℝ} :
    Convex ℝ (feasibleRollGainSet ω₀ n_θ c k_f) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab ω
  change 0 < (rollNegFreqResp ω₀ n_θ c (a * g₁.1 + b * g₂.1) (a * g₁.2 + b * g₂.2) ω).re + 1 / k_f
  rw [re_rollNegFreqResp_add, re_rollNegFreqResp_smul, re_rollNegFreqResp_smul]
  have h1 := hg₁ ω; have h2 := hg₂ ω
  have heq : a * (rollNegFreqResp ω₀ n_θ c g₁.1 g₁.2 ω).re +
      b * (rollNegFreqResp ω₀ n_θ c g₂.1 g₂.2 ω).re + 1 / k_f =
      a * ((rollNegFreqResp ω₀ n_θ c g₁.1 g₁.2 ω).re + 1 / k_f) +
      b * ((rollNegFreqResp ω₀ n_θ c g₂.1 g₂.2 ω).re + 1 / k_f) := by
    linear_combination (1 / k_f) * hab.symm
  rw [heq]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have : b = 1 := by linarith
    rw [this]; linarith
  · linarith [mul_pos ha_pos h1, mul_nonneg hb h2.le]

/-- For $k_f > 0$, the zero gain pair $(0, 0)$ lies in `feasibleRollGainSet ω₀ n_θ c k_f`. -/
theorem zero_mem_feasibleRollGainSet (ω₀ n_θ c : ℝ) {k_f : ℝ} (hk : 0 < k_f) :
    ((0 : ℝ), (0 : ℝ)) ∈ feasibleRollGainSet ω₀ n_θ c k_f := fun ω => by
  simp only [rollNegFreqResp_zero_gains, Complex.zero_re, zero_add]; exact one_div_pos.mpr hk

/-- Uniform boundedness of $|\mathrm{Re}\,\tilde W(j\omega)|$ over $\omega \in \mathbb{R}$ for
$\omega_0, n_\theta, c > 0$. -/
theorem exists_uniform_bound_rollNegFreqResp {ω₀ n_θ c : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (k_p k_d : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ω : ℝ, |(rollNegFreqResp ω₀ n_θ c k_p k_d ω).re| ≤ B := by
  set A := rollLureA ω₀ n_θ c k_p k_d
  set C := rollLureC c k_p k_d
  have hA := isHurwitzStable_rollLureA hω₀ hn hc k_p k_d
  have hcont : Continuous (fun ω : ℝ => |(Matrix.sisoFreqResp A rollLureB C ω).re|) :=
    continuous_abs.comp (Complex.continuous_re.comp
      (Matrix.continuous_sisoFreqResp_of_isHurwitzStable hA rollLureB C))
  have hlim : Tendsto (fun ω : ℝ => |(Matrix.sisoFreqResp A rollLureB C ω).re|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re, abs_zero] using
      ((continuous_abs.comp Complex.continuous_re).tendsto (0 : ℂ)).comp
        (Matrix.tendsto_sisoFreqResp_atTop_zero A rollLureB C)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds zero_lt_one))
  set M : ℝ := max M₀ 0
  obtain ⟨ω_max, _, hω_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨neg_nonpos.mpr (le_max_right M₀ 0), le_max_right M₀ 0⟩⟩ hcont.continuousOn
  refine ⟨max |(Matrix.sisoFreqResp A rollLureB C ω_max).re| 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ω => ?_⟩
  rw [show |(rollNegFreqResp ω₀ n_θ c k_p k_d ω).re| =
      |(Matrix.sisoFreqResp A rollLureB C ω).re| by
    rw [sisoFreqResp_rollLure_eq_neg_rollNegFreqResp hω₀ hn hc, Complex.neg_re, abs_neg]]
  rcases le_total |ω| M with hle | hgt
  · exact (hω_max (abs_le.mp hle)).trans (le_max_left _ _)
  · have habs := hM₀ |ω| ((le_max_left M₀ 0).trans hgt)
    rcases le_total 0 ω with h0 | h0
    · rw [abs_of_nonneg h0] at habs; exact habs.trans (le_max_right _ _)
    · rw [abs_of_nonpos h0, Matrix.re_sisoFreqResp_neg] at habs; exact habs.trans (le_max_right _ _)

/-- **Small-gain feasibility**: for $\omega_0, n_\theta, c, k_f > 0$, all sufficiently small PD
gain pairs $(k_p, k_d)$ lie in `feasibleRollGainSet ω₀ n_θ c k_f`. -/
theorem exists_small_gains_mem_feasibleRollGainSet {ω₀ n_θ c k_f : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (hk : 0 < k_f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ k_p k_d : ℝ, |k_p| + |k_d| < δ → (k_p, k_d) ∈ feasibleRollGainSet ω₀ n_θ c k_f := by
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_uniform_bound_rollNegFreqResp hω₀ hn hc 1 0
  obtain ⟨B₂, _, hB₂⟩ := exists_uniform_bound_rollNegFreqResp hω₀ hn hc 0 1
  set B : ℝ := max B₁ B₂
  have hB_pos : 0 < B := lt_of_lt_of_le hB₁_pos (le_max_left _ _)
  refine ⟨1 / (k_f * B), by positivity, fun k_p k_d hsmall ω => ?_⟩
  rw [re_rollNegFreqResp_linear_decomp]
  have hbound : |k_p * (rollNegFreqResp ω₀ n_θ c 1 0 ω).re +
      k_d * (rollNegFreqResp ω₀ n_θ c 0 1 ω).re| ≤ (|k_p| + |k_d|) * B := by
    calc |k_p * (rollNegFreqResp ω₀ n_θ c 1 0 ω).re +
          k_d * (rollNegFreqResp ω₀ n_θ c 0 1 ω).re|
        ≤ |k_p * (rollNegFreqResp ω₀ n_θ c 1 0 ω).re| +
            |k_d * (rollNegFreqResp ω₀ n_θ c 0 1 ω).re| := abs_add_le _ _
      _ = |k_p| * |(rollNegFreqResp ω₀ n_θ c 1 0 ω).re| +
            |k_d| * |(rollNegFreqResp ω₀ n_θ c 0 1 ω).re| := by rw [abs_mul, abs_mul]
      _ ≤ |k_p| * B + |k_d| * B := add_le_add
          (mul_le_mul_of_nonneg_left ((hB₁ ω).trans (le_max_left _ _)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ((hB₂ ω).trans (le_max_right _ _)) (abs_nonneg _))
      _ = (|k_p| + |k_d|) * B := by ring
  have hlt : (|k_p| + |k_d|) * B < 1 / k_f := by
    have h1 := mul_lt_mul_of_pos_right hsmall hB_pos
    have h2 : 1 / (k_f * B) * B = 1 / k_f := by field_simp [hB_pos.ne']
    linarith
  linarith [(abs_le.mp hbound).1]

/-- **Proportional gain-reduction feasibility**: for any baseline PD gain pair $(k_p, k_d)$ and
$\omega_0, n_\theta, c, k_f > 0$, sufficiently small scalings $(\lambda k_p, \lambda k_d)$ lie in
`feasibleRollGainSet ω₀ n_θ c k_f`. -/
theorem exists_proportional_gain_scaling_mem_feasibleRollGainSet {ω₀ n_θ c k_f : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (hk : 0 < k_f) (k_p k_d : ℝ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam ∈ Set.Ico (0 : ℝ) lam₀, (lam * k_p, lam * k_d) ∈ feasibleRollGainSet ω₀ n_θ c k_f := by
  obtain ⟨δ, hδ_pos, hsmall⟩ := exists_small_gains_mem_feasibleRollGainSet hω₀ hn hc hk
  refine ⟨δ / (|k_p| + |k_d| + 1), by positivity, fun lam hlam => hsmall _ _ ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg hlam.1]
  have hdenom : 0 < |k_p| + |k_d| + 1 := by positivity
  calc lam * |k_p| + lam * |k_d|
      = lam * (|k_p| + |k_d|) := by ring
    _ ≤ lam * (|k_p| + |k_d| + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam.1
    _ < (δ / (|k_p| + |k_d| + 1)) * (|k_p| + |k_d| + 1) := mul_lt_mul_of_pos_right hlam.2 hdenom
    _ = δ := div_mul_cancel₀ δ hdenom.ne'

end Papers.arxiv_2507_05867
