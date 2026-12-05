module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2501_04160.SpacecraftDynamics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# $\rho$-Filter, Distributed Observer, Adaptive Controller, and Smooth Krstic Projection

This module formalizes Section 4.2 of `arXiv:2501.04160v1`:

- Integral and differential formulations of the novel $\rho$-filter (`rhoFilterIntegralRHS`,
  `rhoFilter_hasDerivAt_of_integralEq`, `integralEq_of_rhoFilter_ode`, `eq:rho implemented` ↔
  `eq:rho`).
- Distributed observer dynamics `DistributedObserver` (`eq: Distributed Observer`) and distributed
  adaptive controller `distributedController` (`eq: controller-1`).
- Smooth Krstic projection operator `krsticProj` (`eq:adaptive update law`, `Krstic1995`
  Appendix E) together with the projection Lyapunov inequality `inner_inv_krsticProj_le`
  (`eq:projection inequality`), forward ball invariance
  `norm_le_of_hasDerivWithinAt_krsticProj`, and uniform norm bound `norm_krsticProj_le`.

## Main declarations

- `rhoFilterIntegralRHS`, `rhoFilter_hasDerivAt_of_integralEq`, `integralEq_of_rhoFilter_ode`
- `distributedController`, `distributedController_def`, `DistributedObserver`
- `krsticProj`, `krsticProj_eq_self_of_norm_le`, `inner_inv_krsticProj_le`,
  `norm_le_of_hasDerivWithinAt_krsticProj`, `norm_krsticProj_le`

## Source correspondence

- Section 4.2 (`\label{eq:Filtered Estimation Error}`, `\label{eq:rho implemented}`,
  `\label{eq:rho}`): `rhoFilterIntegralRHS`, `rhoFilter_hasDerivAt_of_integralEq`,
  `integralEq_of_rhoFilter_ode`.
- Section 4.2 (`\label{eq: Distributed Observer}`, `\label{eq: controller-1}`):
  `DistributedObserver`, `distributedController`.
- Section 4.2 & Section 5 (`\label{eq:adaptive update law}`, `\label{eq:projection inequality}`,
  `Krstic1995` Lemma E.1.IV): `krsticProj`, `krsticProj_eq_self_of_norm_le`,
  `inner_inv_krsticProj_le`, `norm_le_of_hasDerivWithinAt_krsticProj`, `norm_krsticProj_le`.

With smoothing parameter `\varepsilon > 0`, smooth Krstic projection (`Krstic1995`, Appendix E)
maintains forward invariance of the expanded ball
`\Vert \hat{\theta}_i(t) \Vert \le \sqrt{1 + \varepsilon}\,\overline{\theta}`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. $\rho$-Filter, Distributed Observer, Controller & Smooth Krstic Projection -/

section ObserverControllerProjection

/-- Integral implementation of the `\rho`-filter (`eq:rho implemented`, line 655):
`\rho_i(t) = -(k_3 + k_4)\tilde{\eta}_i(t) + (1 - k_3^2 - k_3 k_4) \int_{t_0}^t \tilde{\eta}_i`
`- (k_3 + k_4 + k_5) \int_{t_0}^t \rho_i`. -/
noncomputable def rhoFilterIntegralRHS (k3 k4 k5 : ℝ)
    (ηtilde ρ : ℝ → EuclideanSpace ℝ (Fin 3)) (t0 t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a : Fin 3 ↦
    -(k3 + k4) * ηtilde t a +
      (1 - k3 ^ 2 - k3 * k4) * (∫ τ in t0..t, ηtilde τ a) -
      (k3 + k4 + k5) * (∫ τ in t0..t, ρ τ a)

lemma rhoFilterIntegralRHS_apply (k3 k4 k5 : ℝ)
    (ηtilde ρ : ℝ → EuclideanSpace ℝ (Fin 3)) (t0 t : ℝ) (a : Fin 3) :
    rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 t a =
      -(k3 + k4) * ηtilde t a +
        (1 - k3 ^ 2 - k3 * k4) * (∫ τ in t0..t, ηtilde τ a) -
        (k3 + k4 + k5) * (∫ τ in t0..t, ρ τ a) := rfl

/-- Differentiation of the implementable `\rho`-filter integral equation (`eq:rho implemented`)
recovers the `\rho`-filter ODE `\dot{\rho}_i = \tilde{\eta}_i - (k_3 + k_4)\tilde{r}_i - k_5 \rho_i`
(`eq:rho`, line 735) when `\tilde{r}_i = \dot{\tilde{\eta}}_i + k_3 \tilde{\eta}_i + \rho_i`. -/
theorem rhoFilter_hasDerivAt_of_integralEq {k3 k4 k5 t0 t : ℝ}
    {ηtilde ρ : ℝ → EuclideanSpace ℝ (Fin 3)} {ηtilde' : EuclideanSpace ℝ (Fin 3)}
    (hη_cont : Continuous ηtilde) (hρ_cont : Continuous ρ)
    (hη_deriv : HasDerivAt ηtilde ηtilde' t)
    (h_eq : ∀ s, ρ s = rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 s) :
    let rtilde := ηtilde' + k3 • ηtilde t + ρ t
    HasDerivAt ρ (ηtilde t - (k3 + k4) • rtilde - k5 • ρ t) t := by
  dsimp only
  rw [hasDerivAt_euclid_iff]
  intro a
  have hηa_cont : Continuous (fun s ↦ ηtilde s a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hη_cont
  have hρa_cont : Continuous (fun s ↦ ρ s a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hρ_cont
  have hηa_deriv : HasDerivAt (fun s ↦ ηtilde s a) (ηtilde' a) t :=
    (hasDerivAt_euclid_iff ηtilde ηtilde' t).mp hη_deriv a
  have hI1 : HasDerivAt (fun s ↦ ∫ τ in t0..s, ηtilde τ a) (ηtilde t a) t :=
    intervalIntegral.integral_hasDerivAt_right (hηa_cont.intervalIntegrable t0 t)
      (hηa_cont.stronglyMeasurableAtFilter _ _) hηa_cont.continuousAt
  have hI2 : HasDerivAt (fun s ↦ ∫ τ in t0..s, ρ τ a) (ρ t a) t :=
    intervalIntegral.integral_hasDerivAt_right (hρa_cont.intervalIntegrable t0 t)
      (hρa_cont.stronglyMeasurableAtFilter _ _) hρa_cont.continuousAt
  have hcomb : HasDerivAt (fun s ↦ rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 s a)
      (-(k3 + k4) * ηtilde' a + (1 - k3 ^ 2 - k3 * k4) * ηtilde t a -
        (k3 + k4 + k5) * ρ t a) t :=
    ((hηa_deriv.const_mul (-(k3 + k4))).add (hI1.const_mul (1 - k3 ^ 2 - k3 * k4))).sub
      (hI2.const_mul (k3 + k4 + k5))
  have hrew : (fun s ↦ ρ s a) = fun s ↦ rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 s a :=
    funext fun s ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) (h_eq s)
  rw [hrew]
  refine hcomb.congr_deriv ?_
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Converse equivalence (`eq:rho` → `eq:rho implemented`): any solution of the `\rho`-filter ODE
initialized at `\rho_i(t_0) = -(k_3 + k_4)\tilde{\eta}_i(t_0)` (in particular
`\rho_i(0) = \tilde{\eta}_i(0) = 0`) satisfies the integral implementation
(`eq:rho implemented`). -/
theorem integralEq_of_rhoFilter_ode {k3 k4 k5 t0 t : ℝ}
    {ηtilde ρ ηtilde' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hη_cont : Continuous ηtilde) (hρ_cont : Continuous ρ)
    (hη_deriv : ∀ s, HasDerivAt ηtilde (ηtilde' s) s)
    (hρ_deriv : ∀ s,
      HasDerivAt ρ (ηtilde s - (k3 + k4) • (ηtilde' s + k3 • ηtilde s + ρ s) - k5 • ρ s) s)
    (hinit : ρ t0 = -(k3 + k4) • ηtilde t0) :
    ρ t = rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 t := by
  ext a
  have hηa_cont : Continuous (fun s ↦ ηtilde s a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hη_cont
  have hρa_cont : Continuous (fun s ↦ ρ s a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hρ_cont
  have hI1 : ∀ s, HasDerivAt (fun u ↦ ∫ τ in t0..u, ηtilde τ a) (ηtilde s a) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hηa_cont.intervalIntegrable t0 s)
      (hηa_cont.stronglyMeasurableAtFilter _ _) hηa_cont.continuousAt
  have hI2 : ∀ s, HasDerivAt (fun u ↦ ∫ τ in t0..u, ρ τ a) (ρ s a) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hρa_cont.intervalIntegrable t0 s)
      (hρa_cont.stronglyMeasurableAtFilter _ _) hρa_cont.continuousAt
  have hdiff : ∀ s, HasDerivAt
      (fun u ↦ ρ u a - rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 u a) 0 s := fun s ↦ by
    have hηs := (hasDerivAt_euclid_iff ηtilde (ηtilde' s) s).mp (hη_deriv s) a
    have hρs := (hasDerivAt_euclid_iff ρ _ s).mp (hρ_deriv s) a
    have hrhs : HasDerivAt (fun u ↦ rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 u a)
        (-(k3 + k4) * ηtilde' s a + (1 - k3 ^ 2 - k3 * k4) * ηtilde s a -
          (k3 + k4 + k5) * ρ s a) s :=
      ((hηs.const_mul (-(k3 + k4))).add ((hI1 s).const_mul (1 - k3 ^ 2 - k3 * k4))).sub
        ((hI2 s).const_mul (k3 + k4 + k5))
    refine (hρs.sub hrhs).congr_deriv ?_
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t t0
  have h0 : ρ t0 a - rhoFilterIntegralRHS k3 k4 k5 ηtilde ρ t0 t0 a = 0 := by
    have ha := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) hinit
    simp only [PiLp.smul_apply, smul_eq_mul] at ha
    simp [rhoFilterIntegralRHS, ha]
  exact sub_eq_zero.mp (hconst.trans h0)

/-- Distributed adaptive control law (`eq: controller-1`, line 670):
`u_i = g_i⁻¹ (\Phi_i(\kappa_i, \hat{\theta}_i) + k_2 (k_1 \eta_i + \hat{\zeta}_i`
`- k_3 \tilde{\eta}_i - \rho_i))`. -/
noncomputable def distributedController
    (gInv : Matrix (Fin 3) (Fin 3) ℝ) (Φ : EuclideanSpace ℝ (Fin 3))
    (k1 k2 k3 : ℝ) (η ζhat ηtilde ρ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  gInv.toEuclideanLin (Φ + k2 • (k1 • η + ζhat - k3 • ηtilde - ρ))

@[simp, grind =]
lemma distributedController_def
    (gInv : Matrix (Fin 3) (Fin 3) ℝ) (Φ : EuclideanSpace ℝ (Fin 3))
    (k1 k2 k3 : ℝ) (η ζhat ηtilde ρ : EuclideanSpace ℝ (Fin 3)) :
    distributedController gInv Φ k1 k2 k3 η ζhat ηtilde ρ =
      gInv.toEuclideanLin (Φ + k2 • (k1 • η + ζhat - k3 • ηtilde - ρ)) := rfl

/-- Distributed observer dynamics (`eq: Distributed Observer`, lines 662–663) at time `t`. -/
def DistributedObserver {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (k3 k4 k5 : ℝ) (q η ηhat ζhat ρ u : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  ∀ i : Fin N,
    HasDerivAt (ηhat i) (ζhat i t) t ∧
      HasDerivAt (ζhat i)
        ((∑ j ∈ G.neighborFinset i,
            ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))) -
          b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t))) -
          (k3 ^ 2 - 2) • (η i t - ηhat i t) - (2 * k3 + k4 + k5) • ρ i t) t

/-- Smooth Krstic projection operator (`eq:adaptive update law`, `Krstic1995` Appendix E)
with symmetric positive-definite gain `Γ`, parameter bound `θbar > 0`, and smoothing layer
`eps > 0`, mapping raw update `\tau` and parameter estimate `\hat{\theta}` to
`\dot{\hat{\theta}}`. -/
noncomputable def krsticProj {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (θbar eps : ℝ)
    (τ θhat : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  let pVal := (‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)
  let gτ := Γ.toEuclideanLin τ
  if pVal ≤ 0 ∨ ⟪θhat, gτ⟫_ℝ ≤ 0 then gτ
  else
    let gθ := Γ.toEuclideanLin θhat
    gτ - (Real.smoothTransition pVal * (⟪θhat, gτ⟫_ℝ / ⟪θhat, gθ⟫_ℝ)) • gθ

/-- Inside the ball `\Vert \hat{\theta} \Vert \le \overline{\theta}`, `krsticProj` reduces to the
unmodified gradient update `\Gamma \tau`. -/
theorem krsticProj_eq_self_of_norm_le {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    {θbar eps : ℝ} (hθ : 0 < θbar) (heps : 0 < eps)
    (τ θhat : EuclideanSpace ℝ (Fin p)) (hnorm : ‖θhat‖ ≤ θbar) :
    krsticProj Γ θbar eps τ θhat = Γ.toEuclideanLin τ := by
  have hp : (‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [norm_nonneg θhat]
  simp [krsticProj, hp]

/-- Krstic Lemma E.1.IV (`eq:projection inequality`, line 930): for any symmetric positive-definite
gain `\Gamma \succ 0`, `\theta^*` with `\Vert \theta^* \Vert \le \overline{\theta}`, and any
`\hat{\theta}, \tau`,
`-\langle \theta^* - \hat{\theta}, \Gamma⁻¹ \mathrm{proj}(\Gamma\tau, \hat{\theta}) \rangle`
`\le -\langle \theta^* - \hat{\theta}, \tau \rangle`. -/
theorem inner_inv_krsticProj_le {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {θbar eps : ℝ} (hθ : 0 < θbar) (heps : 0 < eps)
    {θstar θhat τ : EuclideanSpace ℝ (Fin p)} (hstar : ‖θstar‖ ≤ θbar) :
    -⟪θstar - θhat, Γ⁻¹.toEuclideanLin (krsticProj Γ θbar eps τ θhat)⟫_ℝ ≤
      -⟪θstar - θhat, τ⟫_ℝ := by
  let pVal := (‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)
  let gτ := Γ.toEuclideanLin τ
  have hinv_cancel : ∀ v : EuclideanSpace ℝ (Fin p),
      Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin v) = v := fun v ↦ by
    have := hΓ.isUnit.invertible
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  by_cases hbranch : pVal ≤ 0 ∨ ⟪θhat, gτ⟫_ℝ ≤ 0
  · simp only [krsticProj, pVal, gτ, hbranch, ↓reduceIte, hinv_cancel, le_refl]
  · push Not at hbranch
    rcases hbranch with ⟨hp_pos, hgτ_pos⟩
    have hdenom_pos : 0 < eps * θbar ^ 2 := by positivity
    have hnorm_gt : θbar ^ 2 < ‖θhat‖ ^ 2 := by
      have hnum : 0 < ‖θhat‖ ^ 2 - θbar ^ 2 := (div_pos_iff_of_pos_right hdenom_pos).mp hp_pos
      linarith
    have hθhat_ne : θhat ≠ 0 := by
      intro h0
      simp [h0] at hnorm_gt
      nlinarith
    let gθ := Γ.toEuclideanLin θhat
    have hgθ_pos : 0 < ⟪θhat, gθ⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hΓ.dotProduct_mulVec_pos (fun h ↦ hθhat_ne (PiLp.ext (congrFun h)))
    have hproj_eq : Γ⁻¹.toEuclideanLin (krsticProj Γ θbar eps τ θhat) =
        τ - (Real.smoothTransition pVal * (⟪θhat, gτ⟫_ℝ / ⟪θhat, gθ⟫_ℝ)) • θhat := by
      simp only [krsticProj, pVal, gτ, gθ, not_le.mpr hp_pos, not_le.mpr hgτ_pos, or_self,
        ↓reduceIte, map_sub, map_smul, hinv_cancel]
    rw [hproj_eq, inner_sub_right, inner_smul_right]
    have hinner_neg : ⟪θstar - θhat, θhat⟫_ℝ < 0 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : ⟪θstar, θhat⟫_ℝ ≤ ‖θstar‖ * ‖θhat‖ := real_inner_le_norm θstar θhat
      have hsq : ‖θstar‖ ^ 2 ≤ θbar ^ 2 := by nlinarith [norm_nonneg θstar]
      have hmul : ‖θstar‖ * ‖θhat‖ ≤ (‖θstar‖ ^ 2 + ‖θhat‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖θstar‖ - ‖θhat‖)]
      linarith
    have hcoeff_nonneg : 0 ≤ Real.smoothTransition pVal * (⟪θhat, gτ⟫_ℝ / ⟪θhat, gθ⟫_ℝ) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg hgτ_pos.le hgθ_pos.le)
    have hprod_nonpos :
        Real.smoothTransition pVal * (⟪θhat, gτ⟫_ℝ / ⟪θhat, gθ⟫_ℝ) * ⟪θstar - θhat, θhat⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nonneg hinner_neg.le
    linarith

private lemma exists_last_nonpos_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Icc tstar b, 0 ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hpos s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge) fun hgt ↦ hpos s ⟨hgt, hs.2⟩

/-- Forward invariance of the projection ball
`\Vert \hat{\theta}(t) \Vert \le \sqrt{1 + \varepsilon}\,\overline{\theta}` under the Krstic
projection update law. -/
theorem norm_le_of_hasDerivWithinAt_krsticProj {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {θbar eps t0 : ℝ} (hθ : 0 < θbar) (heps : 0 < eps)
    {τ θhat : ℝ → EuclideanSpace ℝ (Fin p)} (hcont : ContinuousOn θhat (Ici t0))
    (hderiv : ∀ s ∈ Ici t0,
      HasDerivWithinAt θhat (krsticProj Γ θbar eps (τ s) (θhat s)) (Ici s) s)
    (hinit : ‖θhat t0‖ ≤ Real.sqrt (1 + eps) * θbar) {t : ℝ} (ht : t0 ≤ t) :
    ‖θhat t‖ ≤ Real.sqrt (1 + eps) * θbar := by
  let B : ℝ := (1 + eps) * θbar ^ 2
  have hB_eq : (Real.sqrt (1 + eps) * θbar) ^ 2 = B := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hB_eq]
  by_contra! hgt
  let V : ℝ → ℝ := fun s ↦ ‖θhat s‖ ^ 2
  have hV_cont : ContinuousOn V (Icc t0 t) :=
    ((hcont.mono Icc_subset_Ici_self).norm).pow 2
  have hVa : V t0 ≤ B := by
    dsimp [V]
    rw [← hB_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hinit 2
  obtain ⟨tstar, htstar, hVtstar, hge⟩ :=
    exists_last_nonpos_continuousOn ht (hV_cont.sub continuousOn_const)
      (sub_nonpos.mpr hVa) (sub_pos.mpr hgt)
  have hV_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_cont.mono (fun _ hs ↦ ⟨htstar.1.trans hs.1, hs.2⟩))
    (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hderiv s (htstar.1.trans hs.1)))
    (fun s hs ↦ by
      have hs_ge : B ≤ ‖θhat s‖ ^ 2 := sub_nonneg.mp (hge s ⟨hs.1, hs.2.le⟩)
      have hp_ge : 1 ≤ (‖θhat s‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp [B] at hs_ge
        linarith
      have hp_pos : 0 < (‖θhat s‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2) :=
        lt_of_lt_of_le zero_lt_one hp_ge
      have hsmooth : Real.smoothTransition ((‖θhat s‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) = 1 :=
        Real.smoothTransition.one_of_one_le hp_ge
      have hinner : ⟪θhat s, krsticProj Γ θbar eps (τ s) (θhat s)⟫_ℝ ≤ 0 := by
        dsimp [krsticProj]
        split_ifs with hbr
        · rcases hbr with hp_le | hinner_le
          · linarith
          · exact hinner_le
        · push Not at hbr
          have hθs_ne : θhat s ≠ 0 := by
            intro h0
            simp [h0] at hs_ge
            have hBpos : 0 < B := by positivity
            linarith
          have hgθ_ne : ⟪θhat s, Γ.toEuclideanLin (θhat s)⟫_ℝ ≠ 0 := by
            rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            exact (hΓ.dotProduct_mulVec_pos (fun h ↦ hθs_ne (PiLp.ext (congrFun h)))).ne'
          rw [inner_sub_right, inner_smul_right, hsmooth, one_mul, div_mul_cancel₀ _ hgθ_ne,
            sub_self]
      simpa using mul_nonpos_of_nonneg_of_nonpos zero_le_two hinner)
    ⟨htstar.2.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_le
  have hVtstar_eq : V tstar = B := sub_eq_zero.mp hVtstar
  change V t > B at hgt
  linarith

/-- Uniform norm bound on Krstic's smooth projection operator for `p ≥ 1`:
`\Vert \mathrm{proj}(\Gamma\tau, \hat{\theta}) \Vert \le`
`(1 + \lambda_{\max}(\Gamma) / \lambda_{\min}(\Gamma)) \Vert \Gamma \tau \Vert`. -/
theorem norm_krsticProj_le {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {θbar eps : ℝ} (hθ : 0 < θbar) (heps : 0 < eps)
    (τ θhat : EuclideanSpace ℝ (Fin p)) :
    let lamMin := hΓ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let lamMax := hΓ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    ‖krsticProj Γ θbar eps τ θhat‖ ≤ (1 + lamMax / lamMin) * ‖Γ.toEuclideanLin τ‖ := by
  dsimp only
  set lamMin := hΓ.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax := hΓ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let idxMin : Fin (Fintype.card (Fin p)) :=
    ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamMin_pos : 0 < lamMin := by
    have heq : lamMin = hΓ.isHermitian.eigenvalues (e idxMin) :=
      (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hΓ.isHermitian idxMin).symm
    rw [heq]
    exact hΓ.eigenvalues_pos _
  have hlamMax_nonneg : 0 ≤ lamMax :=
    le_trans hlamMin_pos.le (hΓ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  have hratio_nonneg : 0 ≤ lamMax / lamMin := div_nonneg hlamMax_nonneg hlamMin_pos.le
  dsimp [krsticProj]
  split_ifs with hbr
  · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · push Not at hbr
    rcases hbr with ⟨hp_pos, hgτ_pos⟩
    have hdenom_pos : 0 < eps * θbar ^ 2 := by positivity
    have hnorm_gt : θbar ^ 2 < ‖θhat‖ ^ 2 := by
      have hnum : 0 < ‖θhat‖ ^ 2 - θbar ^ 2 := (div_pos_iff_of_pos_right hdenom_pos).mp hp_pos
      linarith
    have hθhat_pos : 0 < ‖θhat‖ := by
      by_contra! hle
      have h0 : ‖θhat‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hnorm_gt
      nlinarith
    have hlow : lamMin * ‖θhat‖ ^ 2 ≤ ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ :=
      hΓ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin θhat
    have hgθ_pos : 0 < ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ :=
      lt_of_lt_of_le (mul_pos hlamMin_pos (sq_pos_of_pos hθhat_pos)) hlow
    have hup : ‖Γ.toEuclideanLin θhat‖ ≤ lamMax * ‖θhat‖ :=
      hΓ.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm θhat
    have hcs : ⟪θhat, Γ.toEuclideanLin τ⟫_ℝ ≤ ‖θhat‖ * ‖Γ.toEuclideanLin τ‖ :=
      real_inner_le_norm θhat (Γ.toEuclideanLin τ)
    have hsmooth_le : Real.smoothTransition ((‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) ≤ 1 :=
      Real.smoothTransition.le_one _
    have hsmooth_nn : 0 ≤ Real.smoothTransition ((‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) :=
      Real.smoothTransition.nonneg _
    have hterm2 :
        ‖(Real.smoothTransition ((‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) *
            (⟪θhat, Γ.toEuclideanLin τ⟫_ℝ / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ)) •
          Γ.toEuclideanLin θhat‖ ≤ (lamMax / lamMin) * ‖Γ.toEuclideanLin τ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hsmooth_nn (div_nonneg hgτ_pos.le hgθ_pos.le))]
      have hdiv_le : ⟪θhat, Γ.toEuclideanLin τ⟫_ℝ / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ ≤
          (‖θhat‖ * ‖Γ.toEuclideanLin τ‖) / (lamMin * ‖θhat‖ ^ 2) :=
        calc
          ⟪θhat, Γ.toEuclideanLin τ⟫_ℝ / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ
              ≤ (‖θhat‖ * ‖Γ.toEuclideanLin τ‖) / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ :=
                div_le_div_of_nonneg_right hcs hgθ_pos.le
          _ ≤ (‖θhat‖ * ‖Γ.toEuclideanLin τ‖) / (lamMin * ‖θhat‖ ^ 2) :=
                div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_pos hlamMin_pos (sq_pos_of_pos hθhat_pos)) hlow
      calc
        Real.smoothTransition ((‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) *
            (⟪θhat, Γ.toEuclideanLin τ⟫_ℝ / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ) *
            ‖Γ.toEuclideanLin θhat‖
            ≤ 1 * ((‖θhat‖ * ‖Γ.toEuclideanLin τ‖) / (lamMin * ‖θhat‖ ^ 2)) *
                (lamMax * ‖θhat‖) :=
              mul_le_mul (mul_le_mul hsmooth_le hdiv_le (div_nonneg hgτ_pos.le hgθ_pos.le)
                zero_le_one) hup (norm_nonneg _) (by positivity)
        _ = (lamMax / lamMin) * ‖Γ.toEuclideanLin τ‖ := by
              field_simp [hθhat_pos.ne', hlamMin_pos.ne']
    calc
      ‖Γ.toEuclideanLin τ -
          (Real.smoothTransition ((‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) *
              (⟪θhat, Γ.toEuclideanLin τ⟫_ℝ / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ)) •
            Γ.toEuclideanLin θhat‖
          ≤ ‖Γ.toEuclideanLin τ‖ +
              ‖(Real.smoothTransition ((‖θhat‖ ^ 2 - θbar ^ 2) / (eps * θbar ^ 2)) *
                  (⟪θhat, Γ.toEuclideanLin τ⟫_ℝ / ⟪θhat, Γ.toEuclideanLin θhat⟫_ℝ)) •
                Γ.toEuclideanLin θhat‖ := norm_sub_le _ _
      _ ≤ ‖Γ.toEuclideanLin τ‖ + (lamMax / lamMin) * ‖Γ.toEuclideanLin τ‖ :=
            add_le_add_right hterm2 _
      _ = (1 + lamMax / lamMin) * ‖Γ.toEuclideanLin τ‖ := by ring

end ObserverControllerProjection

end Papers.arxiv_2501_04160
