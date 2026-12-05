module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstić, Kwang Hak Kim, and
   Velimir Todorovski, "Half-Global Deadbeat Parking for Dubins Vehicle", arXiv:2509.25571 (v1),
   https://arxiv.org/abs/2509.25571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_25571.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Deadbeat Parking Backstepping Controllers for the Dubins Vehicle

Formalization of Section III of `arXiv:2509.25571v1` ("Deadbeat Parking Backstepping Design"),
covering half-global finite-time deadbeat parking of the constant-speed polar Dubins vehicle under
first-order inverse-distance ($1 / \rho$) and higher-order smooth ($1 / \rho^2$) backstepping
steering laws:

1. **Shared angular norm and first-order backstepping (`dubinsB`, `dubinsOmega1`,
   `dubinsHorizon1`)**: a-priori closed-loop estimates (`dubins_ft_stabilize_apriori`), maximal
   finite-time deadbeat parking existence, uniqueness, and terminal convergence
   (`dubins_ft_stabilize`), steering-saturation velocity slowdown (`dubins_ft_stabilize_slowdown`,
   `dubins_ft_stabilize_slowdown_mul`), and concrete intended-domain inhabitation
   (`dubins_ft_stabilize_witness`).
2. **Smooth higher-order backstepping (`dubinsZeta2`, `dubinsBarOmega2`, `dubinsOmega2`,
   `dubinsHorizon2`)**: explicit $\rho_0$-dependent exponential decay rates and prefactors
   (`dubinsBeta1`, `dubinsBeta2`, `dubinsN1`, `dubinsN2`), a-priori estimates
   (`dubins_ft_stabilize2_apriori`), maximal smooth deadbeat parking (`dubins_ft_stabilize2`),
   concrete witness (`dubins_ft_stabilize2_witness`), and a closed-loop refutation of
   $\rho_0$-independent decay rates (`not_exists_rho0_indep_beta_dubins2`).

## Main declarations

* `dubinsB`, `dubinsB_def`, `dubinsB_zero_zero`, `dubinsB_nonneg`, `dubinsB_sq`
* `dubinsOmega1`, `dubinsOmega1_def`, `dubinsHorizon1`, `dubinsHorizon1_def`, `dubinsHorizon1_pos`
* `dubins_ft_stabilize_apriori`, `dubins_ft_stabilize`, `dubins_ft_stabilize_slowdown`,
  `dubins_ft_stabilize_slowdown_mul`, `dubins_ft_stabilize_witness`
* `dubinsZeta2`, `dubinsZeta2_def`, `dubinsBarOmega2`, `dubinsBarOmega2_def`, `dubinsOmega2`,
  `dubinsOmega2_def`
* `dubinsBeta1`, `dubinsBeta1_def`, `dubinsBeta2`, `dubinsBeta2_def`, `dubinsBeta2_pos`,
  `dubinsBeta2_le_dubinsBeta1`, `dubinsN1`, `dubinsN1_def`, `dubinsN1_pos`, `dubinsN2`,
  `dubinsN2_def`, `dubinsN1_le_dubinsN2`, `dubinsHorizon2`, `dubinsHorizon2_def`,
  `dubinsHorizon2_pos`
* `dubins_ft_stabilize2_apriori`, `dubins_ft_stabilize2`, `dubins_ft_stabilize2_witness`,
  `not_exists_rho0_indep_beta_dubins2`

## Source correspondence

* `\label{thm:Dubins-FT-stabilize}`, `\eqref{eq-control-omega}`, `\eqref{eq-rho-bound}`,
  `\eqref{eq-deltan-bound}`, `\eqref{eq-omega(t)-bound}`, `\eqref{eq-slowdown}`: `dubinsB`,
  `dubinsOmega1`, `dubinsHorizon1`, `dubins_ft_stabilize_apriori`, `dubins_ft_stabilize`,
  `dubins_ft_stabilize_slowdown`, `dubins_ft_stabilize_slowdown_mul`, `dubins_ft_stabilize_witness`.
* `\label{thm:Dubins-FT-stabilize2}`, `\eqref{eq2-control-omega}` (`\eqref{eq-third-controller1}`,
  `\eqref{eq2-control-omega2}`, `\eqref{eq2-control-omega3}`), `\eqref{eq2-rho-bound}`,
  `\eqref{eq2-deltan-bound}`, `\eqref{eq2-omega(t)-bound}`, `\eqref{eq-t1N1beta1}`: `dubinsZeta2`,
  `dubinsBarOmega2`, `dubinsOmega2`, `dubinsBeta1`, `dubinsBeta2`, `dubinsN1`, `dubinsN2`,
  `dubinsHorizon2`, `dubins_ft_stabilize2_apriori`, `dubins_ft_stabilize2`,
  `dubins_ft_stabilize2_witness`, `not_exists_rho0_indep_beta_dubins2`.

## Formalization Notes

* In Section III, the quantifier order introduces constants
  $\beta_1 \ge \beta_2 > 0$ before quantifying over $\rho_0 > 0$ while allowing only $N_2(\rho_0)
  \ge N_1(\rho_0) > 0$ to depend on $\rho_0$. Because the distance-scale Lyapunov decay of $V =
  \delta^2 + \zeta^2$ satisfies $dV / d\rho \ge (2 \underline{c} / \rho^2) V$ (with equality when
  $c_1 = c_2$), the normalized exponential exponent in $1 - t / t_1$ scales as $1 / \rho_0$.
  Consequently, `dubins_ft_stabilize2` places $\rho_0 > 0$ before the existential constants
  (witnessed explicitly by `dubinsBeta1` and `dubinsBeta2`), and
  `not_exists_rho0_indep_beta_dubins2` proves that no $\rho_0$-independent $\beta_1 \ge \beta_2 > 0$
  can satisfy `\eqref{eq2-deltan-bound}` across all $\rho_0 > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

/-! ## 1. Shared Angular Norm and First-Order Backstepping Controller -/

section FirstOrderBackstepping

/-- Angular norm $B(\delta, \gamma) = \sqrt{\delta^2 + \tan^2\gamma}$ measuring combined polar and
line-of-sight angle deviation for the Dubins vehicle. -/
noncomputable def dubinsB (δ γ : ℝ) : ℝ :=
  Real.sqrt (δ ^ 2 + Real.tan γ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsB`. -/
theorem dubinsB_def (δ γ : ℝ) :
    dubinsB δ γ = Real.sqrt (δ ^ 2 + Real.tan γ ^ 2) := rfl

@[simp, grind =]
theorem dubinsB_zero_zero : dubinsB 0 0 = 0 := by simp [dubinsB_def]

/-- Nonnegativity of `Papers.arxiv_2509_25571.dubinsB`. -/
theorem dubinsB_nonneg (δ γ : ℝ) : 0 ≤ dubinsB δ γ := Real.sqrt_nonneg _

/-- Squared angular norm identity $B(\delta, \gamma)^2 = \delta^2 + \tan^2\gamma$. -/
theorem dubinsB_sq (δ γ : ℝ) : dubinsB δ γ ^ 2 = δ ^ 2 + Real.tan γ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma abs_delta_le_dubinsB (δ γ : ℝ) : |δ| ≤ dubinsB δ γ := by
  rw [dubinsB_def]; exact Real.abs_le_sqrt (by linarith [sq_nonneg (Real.tan γ)])

private lemma abs_tan_le_dubinsB (δ γ : ℝ) : |Real.tan γ| ≤ dubinsB δ γ := by
  rw [dubinsB_def]; exact Real.abs_le_sqrt (by linarith [sq_nonneg δ])

private lemma abs_add_abs_tan_le_sqrt_two_mul_dubinsB (δ γ : ℝ) :
    |δ| + |Real.tan γ| ≤ Real.sqrt 2 * dubinsB δ γ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (dubinsB_nonneg δ γ))
  rw [mul_pow, Real.sq_sqrt zero_le_two, dubinsB_sq]
  linarith [sq_nonneg (|δ| - |Real.tan γ|), sq_abs δ, sq_abs (Real.tan γ)]

private lemma tendsto_delta_gamma_zero_of_tendsto_dubinsB {δ γ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hB : Tendsto (fun t ↦ dubinsB (δ t) (γ t)) (𝓝[<] T) (𝓝 0)) :
    Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) := by
  have hδ : Tendsto δ (𝓝[<] T) (𝓝 0) := squeeze_zero_norm'
    (eventually_nhdsWithin_of_forall fun t _ ↦ abs_delta_le_dubinsB (δ t) (γ t)) hB
  have htan : Tendsto (fun t ↦ Real.tan (γ t)) (𝓝[<] T) (𝓝 0) := squeeze_zero_norm'
    (eventually_nhdsWithin_of_forall fun t _ ↦ abs_tan_le_dubinsB (δ t) (γ t)) hB
  have harctan : Tendsto (fun t ↦ Real.arctan (Real.tan (γ t))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp htan
  refine ⟨hδ, harctan.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  exact Real.arctan_tan (hγ t ⟨ht.1.le, ht.2⟩).1 (hγ t ⟨ht.1.le, ht.2⟩).2

private lemma rho_le_init_of_nonpos_deriv {ρ ρ' : ℝ → ℝ} {ρ₀ T : ℝ}
    (hρ₀ : ρ 0 = ρ₀) (hρd : ∀ s ∈ Ico 0 T, HasDerivWithinAt ρ (ρ' s) (Ico 0 T) s)
    (hle : ∀ s ∈ Ico 0 T, ρ' s ≤ 0) :
    ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : ContinuousOn ρ (Icc 0 t) :=
    fun s hs ↦ (hρd s (hsub hs)).continuousWithinAt.mono hsub
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt ρ (ρ' s) s := fun s hs ↦
    (hρd s ⟨hs.1.le, hs.2.trans ht.2⟩).hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans ht.2))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
    (fun s hs ↦
      (hd s (by simpa only [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo 0 t := by simpa only [interior_Icc] using hs
      rw [(hd s hs').deriv]; exact hle s ⟨hs'.1.le, hs'.2.trans ht.2⟩)
  exact hρ₀ ▸ hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

private lemma horizon_ge_of_rho_pos_and_le_linear {ρ : ℝ → ℝ} {ρ₀ t₁ T : ℝ}
    (ht₁ : 0 < t₁) (hpos : ∀ t ∈ Ico 0 T, 0 < ρ t)
    (hlin : ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / t₁)) :
    T ≤ t₁ := by
  by_contra hgt
  have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁.le, not_le.mp hgt⟩
  have h1 := hpos t₁ ht₁_mem
  have h2 := hlin t₁ ht₁_mem
  rw [div_self ht₁.ne', sub_self, mul_zero] at h2
  linarith

/-- First-order backstepping steering control law
$\omega = (v / \rho) \{\sin\gamma + \cos^2\gamma [\cos\gamma (1 + c_1 c_2) \delta +
(c_1 + c_2) \sin\gamma]\}$ for deadbeat parking of the Dubins vehicle. -/
noncomputable def dubinsOmega1 (v c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  (v / ρ) * (Real.sin γ +
    Real.cos γ ^ 2 * (Real.cos γ * (1 + c₁ * c₂) * δ + (c₁ + c₂) * Real.sin γ))

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsOmega1`. -/
theorem dubinsOmega1_def (v c₁ c₂ ρ δ γ : ℝ) :
    dubinsOmega1 v c₁ c₂ ρ δ γ =
      (v / ρ) * (Real.sin γ +
        Real.cos γ ^ 2 * (Real.cos γ * (1 + c₁ * c₂) * δ + (c₁ + c₂) * Real.sin γ)) := rfl

/-- Finite-time parking horizon bound
$t_1(\rho_0, \delta_0, \gamma_0, v, c_1) = (\rho_0 / v) \sqrt{1 + M(c_1)^2 B(\delta_0, \gamma_0)^2}$
for the first-order Dubins backstepping controller. -/
noncomputable def dubinsHorizon1 (ρ₀ δ₀ γ₀ v c₁ : ℝ) : ℝ :=
  (ρ₀ / v) * Real.sqrt (1 + backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsHorizon1`. -/
theorem dubinsHorizon1_def (ρ₀ δ₀ γ₀ v c₁ : ℝ) :
    dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ =
      (ρ₀ / v) * Real.sqrt (1 + backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.dubinsHorizon1` for `0 < ρ₀` and `0 < v`. -/
theorem dubinsHorizon1_pos {ρ₀ v : ℝ} (hρ₀ : 0 < ρ₀) (hv : 0 < v) (δ₀ γ₀ c₁ : ℝ) :
    0 < dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ := by
  rw [dubinsHorizon1_def]; exact mul_pos (div_pos hρ₀ hv) (Real.sqrt_pos.mpr (by positivity))

private lemma abs_dubinsOmega1_le {v c₁ c₂ ρ γ : ℝ} (hv : 0 ≤ v) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hρ : 0 < ρ) (δ : ℝ) (hcos : 0 < Real.cos γ) :
    |dubinsOmega1 v c₁ c₂ ρ δ γ| ≤
      (v / ρ) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * dubinsB δ γ := by
  let K : ℝ := 1 + max (c₁ * c₂) (c₁ + c₂)
  have hK_nonneg : 0 ≤ K := by
    have hm : 0 ≤ max (c₁ * c₂) (c₁ + c₂) := (add_nonneg hc₁ hc₂).trans (le_max_right _ _)
    dsimp only [K]; linarith
  have hcos_le : Real.cos γ ≤ 1 := Real.cos_le_one γ
  have hcos_sq_le : Real.cos γ ^ 2 ≤ 1 := by nlinarith
  have hsin : Real.sin γ = Real.cos γ * Real.tan γ := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
  have hrew : dubinsOmega1 v c₁ c₂ ρ δ γ = (v / ρ) * Real.cos γ *
      ((Real.cos γ ^ 2 * (1 + c₁ * c₂)) * δ + (1 + Real.cos γ ^ 2 * (c₁ + c₂)) * Real.tan γ) := by
    rw [dubinsOmega1_def, hsin]; ring
  have hk1_nonneg : 0 ≤ Real.cos γ ^ 2 * (1 + c₁ * c₂) := by positivity
  have hk2_nonneg : 0 ≤ 1 + Real.cos γ ^ 2 * (c₁ + c₂) := by positivity
  have hk1_le : Real.cos γ ^ 2 * (1 + c₁ * c₂) ≤ K := by
    have h1 : 1 + c₁ * c₂ ≤ K := by dsimp only [K]; linarith [le_max_left (c₁ * c₂) (c₁ + c₂)]
    nlinarith [mul_nonneg hc₁ hc₂]
  have hk2_le : 1 + Real.cos γ ^ 2 * (c₁ + c₂) ≤ K := by
    have h2 : 1 + (c₁ + c₂) ≤ K := by dsimp only [K]; linarith [le_max_right (c₁ * c₂) (c₁ + c₂)]
    nlinarith
  have hinner :
      |(Real.cos γ ^ 2 * (1 + c₁ * c₂)) * δ + (1 + Real.cos γ ^ 2 * (c₁ + c₂)) * Real.tan γ| ≤
        K * (|δ| + |Real.tan γ|) := by
    calc
      |(Real.cos γ ^ 2 * (1 + c₁ * c₂)) * δ + (1 + Real.cos γ ^ 2 * (c₁ + c₂)) * Real.tan γ|
        ≤ |(Real.cos γ ^ 2 * (1 + c₁ * c₂)) * δ| +
            |(1 + Real.cos γ ^ 2 * (c₁ + c₂)) * Real.tan γ| := abs_add_le _ _
      _ = (Real.cos γ ^ 2 * (1 + c₁ * c₂)) * |δ| +
            (1 + Real.cos γ ^ 2 * (c₁ + c₂)) * |Real.tan γ| := by
          rw [abs_mul _ δ, abs_mul _ (Real.tan γ), abs_of_nonneg hk1_nonneg,
            abs_of_nonneg hk2_nonneg]
      _ ≤ K * |δ| + K * |Real.tan γ| :=
          add_le_add (mul_le_mul_of_nonneg_right hk1_le (abs_nonneg δ))
            (mul_le_mul_of_nonneg_right hk2_le (abs_nonneg _))
      _ = K * (|δ| + |Real.tan γ|) := by ring
  rw [hrew, abs_mul (_ * _), abs_mul (v / ρ), abs_of_nonneg (div_nonneg hv hρ.le), abs_of_pos hcos]
  calc
    v / ρ * Real.cos γ *
        |(Real.cos γ ^ 2 * (1 + c₁ * c₂)) * δ + (1 + Real.cos γ ^ 2 * (c₁ + c₂)) * Real.tan γ|
      ≤ v / ρ * 1 * (K * (|δ| + |Real.tan γ|)) := by gcongr
    _ ≤ v / ρ * 1 * (K * (Real.sqrt 2 * dubinsB δ γ)) := by
        gcongr; exact abs_add_abs_tan_le_sqrt_two_mul_dubinsB δ γ
    _ = (v / ρ) * Real.sqrt 2 * K * dubinsB δ γ := by ring

private lemma dubins1_lyapunov_bound {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 1 < min c₁ c₂)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hγ_in : ∀ s ∈ Ico 0 T', γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      dubinsB (δ s) (γ s) ^ 2 ≤
        backstepBoundM c₁ ^ 2 * (ρ s / ρ₀) ^ (2 * min c₁ c₂) * dubinsB δ₀ γ₀ ^ 2 ∧
      ρ s ≤ ρ₀ := by
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s) :=
    fun s hs ↦ Real.cos_pos_of_mem_Ioo (hγ_in s hs)
  have hρ_le : ∀ s ∈ Ico 0 T', ρ s ≤ ρ₀ :=
    rho_le_init_of_nonpos_deriv hsol.rho_zero (fun s hs ↦ hsol.hasDerivWithinAt_rho hs)
      fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (hcos_pos s hs).le
  let ζ : ℝ → ℝ := fun s ↦ Real.tan (γ s) + c₁ * δ s
  let V : ℝ → ℝ := fun s ↦ δ s ^ 2 + ζ s ^ 2
  let V' : ℝ → ℝ := fun s ↦ -2 * (v * Real.cos (γ s) / ρ s) * (c₁ * δ s ^ 2 + c₂ * ζ s ^ 2)
  have hVd : ∀ s ∈ Ico 0 T', HasDerivWithinAt V (V' s) (Ico 0 T') s := by
    intro s hs
    have hcos_ne : Real.cos (γ s) ≠ 0 := (hcos_pos s hs).ne'
    have hsin : Real.sin (γ s) = Real.cos (γ s) * Real.tan (γ s) := by
      rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
    let ωbar : ℝ := (1 + c₁ * c₂) * δ s + (c₁ + c₂) * Real.tan (γ s)
    have hω_eq : dubinsOmega1 v c₁ c₂ (ρ s) (δ s) (γ s) =
        v / ρ s * (Real.sin (γ s) + Real.cos (γ s) ^ 3 * ωbar) := by
      dsimp only [ωbar]; rw [dubinsOmega1_def, hsin]; ring
    have hdtan := hsol.isPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma_of_barOmega hs hcos_ne hω_eq
    have hdδ := hsol.hasDerivWithinAt_delta hs
    refine ((hdδ.pow 2).add ((hdtan.add (hdδ.const_mul c₁)).pow 2)).congr_deriv ?_
    dsimp only [V', ζ, ωbar, Pi.add_apply]; rw [hsin]; ring
  have hV_ineq : ∀ s ∈ Ico 0 T',
      V' s ≤ (2 * min c₁ c₂ * (-v * Real.cos (γ s)) / ρ s) * V s := by
    intro s hs
    have hfactor : 0 ≤ 2 * (v * Real.cos (γ s) / ρ s) :=
      mul_nonneg zero_le_two (div_nonneg (mul_nonneg hv.le (hcos_pos s hs).le)
        (hsol.rho_pos hs).le)
    have hquad : min c₁ c₂ * V s ≤ c₁ * δ s ^ 2 + c₂ * ζ s ^ 2 := by
      dsimp only [V]
      nlinarith [min_le_left c₁ c₂, min_le_right c₁ c₂, sq_nonneg (δ s), sq_nonneg (ζ s)]
    have hmul := mul_le_mul_of_nonneg_left hquad hfactor
    dsimp only [V']
    linarith [show (2 * min c₁ c₂ * (-v * Real.cos (γ s)) / ρ s) * V s =
      -(2 * (v * Real.cos (γ s) / ρ s) * (min c₁ c₂ * V s)) by ring]
  have hV_comp := traj_le_rpow_of_deriv_le hsol.rho_zero
    (fun s hs ↦ hsol.rho_pos hs) hVd (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) hV_ineq
  intro s hs
  have hρ₀_pos : 0 < ρ₀ := hsol.rho_zero ▸ hsol.rho_pos ⟨le_rfl, hsol.pos⟩
  have hVs := hV_comp s hs
  dsimp only [V, ζ] at hVs
  rw [hsol.delta_zero, hsol.gamma_zero, mul_comm (δ₀ ^ 2 + _)] at hVs
  have hC_nonneg : 0 ≤ (ρ s / ρ₀) ^ (2 * min c₁ c₂) :=
    Real.rpow_nonneg (div_nonneg (hsol.rho_pos hs).le hρ₀_pos.le) _
  have htransfer := sq_add_sq_le_backstepBoundM_sq_mul hc₁ hC_nonneg hVs
  refine ⟨?_, hρ_le s hs⟩
  rw [dubinsB_sq, dubinsB_sq]; linarith

/-- **A-priori estimates for the first-order Dubins backstepping controller**: along any closed-loop
polar trajectory `(ρ, δ, γ)` on `[0, T)` starting from `ρ₀ > 0`, `δ₀ ∈ ℝ`, and
`γ₀ ∈ (-π / 2, π / 2)` with `0 < v` and `1 < min c₁ c₂`, the horizon satisfies
`T ≤ dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁`, the line-of-sight angle remains strictly inside
`(-π / 2, π / 2)` via bootstrap invariance, and both distance-ratio bounds and linear-horizon
distance, state-norm, and steering decay bounds hold. -/
theorem dubins_ft_stabilize_apriori {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 1 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ) :
    T ≤ dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ ∧
      (∀ t ∈ Ico 0 T,
        |γ t| ≤ Real.arctan (backstepBoundM c₁ * dubinsB δ₀ γ₀) ∧
          γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t)) ∧
      (∀ t ∈ Ico 0 T, |δ t| ≤ backstepBoundM c₁ * dubinsB δ₀ γ₀) ∧
      (∀ t ∈ Ico 0 T,
        dubinsB (δ t) (γ t) ≤
          backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ ∧
        |dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
            backstepBoundM c₁ * (ρ t / ρ₀) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀) ∧
      ∀ t ∈ Ico 0 (min (dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) T),
        ρ t ≤ ρ₀ * (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ∧
        dubinsB (δ t) (γ t) ^ 2 ≤
          backstepBoundM c₁ ^ 2 *
            (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ^ (2 * min c₁ c₂) * dubinsB δ₀ γ₀ ^ 2 ∧
        |dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
            backstepBoundM c₁ *
            (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀ := by
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  have hM_nonneg : 0 ≤ backstepBoundM c₁ := (backstepBoundM_pos hc₁).le
  have hB0_nonneg : 0 ≤ dubinsB δ₀ γ₀ := dubinsB_nonneg δ₀ γ₀
  have hMB_nonneg : 0 ≤ backstepBoundM c₁ * dubinsB δ₀ γ₀ := mul_nonneg hM_nonneg hB0_nonneg
  let K : ℝ := (backstepBoundM c₁ * dubinsB δ₀ γ₀) ^ 2
  have hboot := abs_gamma_le_arctan_of_bootstrap (K := K) hsol.continuousOn_gamma
    (hsol.gamma_zero.symm ▸ hγ₀) (sq_nonneg _) fun t' ht' hγ_sub s hs ↦ by
      obtain ⟨hB_sub, hρ_sub⟩ :=
        dubins1_lyapunov_bound hv hc (hsol.restrict ht'.1 ht'.2) hγ_sub s hs
      have hq_nonneg : 0 ≤ ρ s / ρ₀ :=
        div_nonneg (hsol.rho_pos ⟨hs.1, hs.2.trans_le ht'.2⟩).le hρ₀.le
      have hrpow_le : (ρ s / ρ₀) ^ (2 * min c₁ c₂) ≤ 1 :=
        (Real.rpow_le_rpow hq_nonneg ((div_le_one hρ₀).mpr hρ_sub) (by linarith)).trans_eq
          (Real.one_rpow _)
      have htan_le : Real.tan (γ s) ^ 2 ≤ dubinsB (δ s) (γ s) ^ 2 := by
        rw [dubinsB_sq]; linarith [sq_nonneg (δ s)]
      calc
        Real.tan (γ s) ^ 2 ≤ backstepBoundM c₁ ^ 2 * (ρ s / ρ₀) ^ (2 * min c₁ c₂) *
            dubinsB δ₀ γ₀ ^ 2 := htan_le.trans hB_sub
        _ ≤ backstepBoundM c₁ ^ 2 * 1 * dubinsB δ₀ γ₀ ^ 2 := by gcongr
        _ = K := by dsimp only [K]; ring
  have hγ_all : ∀ t ∈ Ico 0 T,
      |γ t| ≤ Real.arctan (backstepBoundM c₁ * dubinsB δ₀ γ₀) ∧
        γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t) :=
    fun t ht ↦ by simpa only [K, Real.sqrt_sq hMB_nonneg] using hboot t ht
  have hlyap := dubins1_lyapunov_bound hv hc hsol fun t ht ↦ (hγ_all t ht).2.1
  have hB_ratio : ∀ t ∈ Ico 0 T,
      dubinsB (δ t) (γ t) ≤ backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ := by
    intro t ht
    have hq_nonneg : 0 ≤ ρ t / ρ₀ := div_nonneg (hsol.rho_pos ht).le hρ₀.le
    have hsq_eq : ((ρ t / ρ₀) ^ min c₁ c₂) ^ 2 = (ρ t / ρ₀) ^ (2 * min c₁ c₂) := by
      rw [← Real.rpow_natCast ((ρ t / ρ₀) ^ min c₁ c₂) 2, ← Real.rpow_mul hq_nonneg]
      congr 1; ring
    have hrhs_nonneg : 0 ≤ backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ :=
      mul_nonneg (mul_nonneg hM_nonneg (Real.rpow_nonneg hq_nonneg _)) hB0_nonneg
    refine le_of_sq_le_sq ((hlyap t ht).1.trans_eq ?_) hrhs_nonneg
    linear_combination backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2 * hsq_eq.symm
  have hδ_all : ∀ t ∈ Ico 0 T, |δ t| ≤ backstepBoundM c₁ * dubinsB δ₀ γ₀ := by
    intro t ht
    have hq_nonneg : 0 ≤ ρ t / ρ₀ := div_nonneg (hsol.rho_pos ht).le hρ₀.le
    have hrpow_le : (ρ t / ρ₀) ^ min c₁ c₂ ≤ 1 :=
      (Real.rpow_le_rpow hq_nonneg ((div_le_one hρ₀).mpr (hlyap t ht).2) (by linarith)).trans_eq
        (Real.one_rpow _)
    calc
      |δ t| ≤ backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ :=
        (abs_delta_le_dubinsB (δ t) (γ t)).trans (hB_ratio t ht)
      _ ≤ backstepBoundM c₁ * 1 * dubinsB δ₀ γ₀ := by gcongr
      _ = backstepBoundM c₁ * dubinsB δ₀ γ₀ := by ring
  have hω_ratio : ∀ t ∈ Ico 0 T,
      |dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
        (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
          backstepBoundM c₁ * (ρ t / ρ₀) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀ := by
    intro t ht
    have hρ_pos := hsol.rho_pos ht
    have hq_pos : 0 < ρ t / ρ₀ := div_pos hρ_pos hρ₀
    have hsplit : (v / ρ t) * (ρ t / ρ₀) ^ min c₁ c₂ =
        (v / ρ₀) * (ρ t / ρ₀) ^ (min c₁ c₂ - 1) := by
      have hexp : (ρ t / ρ₀) ^ min c₁ c₂ = (ρ t / ρ₀) ^ (min c₁ c₂ - 1) * (ρ t / ρ₀) := by
        conv_lhs => rw [show min c₁ c₂ = (min c₁ c₂ - 1) + 1 by ring]
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hexp]; field_simp [hρ_pos.ne', hρ₀.ne']
    have h1 := abs_dubinsOmega1_le hv.le hc₁ hc₂ hρ_pos (δ t) (hγ_all t ht).2.2
    have h2 : 0 ≤ (v / ρ t) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) := by positivity
    calc
      |dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)|
        ≤ (v / ρ t) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
            (backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀) :=
          h1.trans (mul_le_mul_of_nonneg_left (hB_ratio t ht) h2)
      _ = ((v / ρ t) * (ρ t / ρ₀) ^ min c₁ c₂) *
            (Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁ * dubinsB δ₀ γ₀) := by
          ring
      _ = (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
            backstepBoundM c₁ * (ρ t / ρ₀) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀ := by
          rw [hsplit]; ring
  have htan_const : ∀ t ∈ Ico 0 T,
      Real.tan (γ t) ^ 2 ≤ backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2 := by
    intro t ht
    have hq_nonneg : 0 ≤ ρ t / ρ₀ := div_nonneg (hsol.rho_pos ht).le hρ₀.le
    have hrpow_le : (ρ t / ρ₀) ^ (2 * min c₁ c₂) ≤ 1 :=
      (Real.rpow_le_rpow hq_nonneg ((div_le_one hρ₀).mpr (hlyap t ht).2) (by linarith)).trans_eq
        (Real.one_rpow _)
    have htan_le : Real.tan (γ t) ^ 2 ≤ dubinsB (δ t) (γ t) ^ 2 := by
      rw [dubinsB_sq]; linarith [sq_nonneg (δ t)]
    calc
      Real.tan (γ t) ^ 2 ≤ backstepBoundM c₁ ^ 2 * (ρ t / ρ₀) ^ (2 * min c₁ c₂) *
          dubinsB δ₀ γ₀ ^ 2 := htan_le.trans (hlyap t ht).1
      _ ≤ backstepBoundM c₁ ^ 2 * 1 * dubinsB δ₀ γ₀ ^ 2 := by gcongr
      _ = backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2 := by ring
  have hρ_lin : ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) := by
    simpa only [dubinsHorizon1_def] using
      rho_le_linear_of_tan_sq_le hv hρ₀ (by positivity) hsol.rho_zero
        (fun t ht ↦ hsol.hasDerivWithinAt_rho ht) (fun t ht ↦ (hγ_all t ht).2.2) htan_const
  have hT_le : T ≤ dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ :=
    horizon_ge_of_rho_pos_and_le_linear (dubinsHorizon1_pos hρ₀ hv δ₀ γ₀ c₁)
      (fun t ht ↦ hsol.rho_pos ht) hρ_lin
  refine ⟨hT_le, hγ_all, hδ_all, fun t ht ↦ ⟨hB_ratio t ht, hω_ratio t ht⟩, fun t ht ↦ ?_⟩
  have ht_T : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hρt_lin := hρ_lin t ht_T
  have hq_nonneg : 0 ≤ ρ t / ρ₀ := div_nonneg (hsol.rho_pos ht_T).le hρ₀.le
  have hq_lin : ρ t / ρ₀ ≤ 1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ :=
    (div_le_iff₀ hρ₀).mpr (by linarith)
  have hrpow1 := Real.rpow_le_rpow hq_nonneg hq_lin (show 0 ≤ 2 * min c₁ c₂ by linarith)
  have hrpow2 := Real.rpow_le_rpow hq_nonneg hq_lin (show 0 ≤ min c₁ c₂ - 1 by linarith)
  refine ⟨hρt_lin, (hlyap t ht_T).1.trans ?_, (hω_ratio t ht_T).trans ?_⟩
  · gcongr
  · have hpref : 0 ≤ (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
        backstepBoundM c₁ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow2 hpref) hB0_nonneg

/-- **Half-global finite-time deadbeat parking under first-order backstepping**: for any constant
forward velocity `0 < v`, gains `1 < min c₁ c₂`, initial radial distance `0 < ρ₀`, polar angle
`δ₀ ∈ ℝ`, and line-of-sight angle `γ₀ ∈ (-π / 2, π / 2)`, there exist a unique maximal deadbeat
parking horizon `0 < T ≤ dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁` and a closed-loop polar trajectory
`(ρ, δ, γ)` under `Papers.arxiv_2509_25571.dubinsOmega1` such that `ρ`, `δ`, `γ`, and the steering
input `ω` all
converge to `0` as `t → T⁻`, `(ρ T, δ T, γ T) = (0, 0, 0)`, and the linear-horizon distance,
polynomial state-norm, and steering decay bounds hold on `[0, min t₁ T)`. -/
theorem dubins_ft_stabilize {v c₁ c₂ ρ₀ : ℝ} (hv : 0 < v) (hc : 1 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (δ₀ : ℝ) {γ₀ : ℝ} (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ T ≤ dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ ∧
      (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
      (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
        IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
        (∀ t ∈ Ico 0 T', γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
        T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
      ∀ t ∈ Ico 0 (min (dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) T),
        ρ t ≤ ρ₀ * (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ∧
        dubinsB (δ t) (γ t) ^ 2 ≤
          backstepBoundM c₁ ^ 2 *
            (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ^ (2 * min c₁ c₂) * dubinsB δ₀ γ₀ ^ 2 ∧
        |dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
            backstepBoundM c₁ *
            (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀ := by
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ univ ∧ z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have hvec : ContDiffOn ℝ 1 (polarClosedLoopVec (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂)) Ω := by
    refine contDiffOn_polarClosedLoopVec (fun z hz ↦ hz.1.ne') contDiffOn_const ?_
    have hz0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) Ω := (contDiffOn_pi.mp contDiffOn_id) 0
    have hz1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) Ω := (contDiffOn_pi.mp contDiffOn_id) 1
    have hz2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) Ω := (contDiffOn_pi.mp contDiffOn_id) 2
    have hsin : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.sin (z 2)) Ω :=
      Real.contDiff_sin.contDiffOn.comp hz2 (mapsTo_univ _ _)
    have hcos : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.cos (z 2)) Ω :=
      Real.contDiff_cos.contDiffOn.comp hz2 (mapsTo_univ _ _)
    exact (contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul
      (hsin.add ((hcos.pow 2).mul
        (((hcos.mul contDiffOn_const).mul hz1).add (contDiffOn_const.mul hsin))))
  let Rδ : ℝ := backstepBoundM c₁ * dubinsB δ₀ γ₀
  let Kδγ : Set (ℝ × ℝ) := Icc (-Rδ) Rδ ×ˢ Icc (-Real.arctan Rδ) (Real.arctan Rδ)
  have hK_sub : Kδγ ⊆ univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro ⟨d, g⟩ ⟨_, hg⟩
    exact ⟨mem_univ d, (neg_lt_neg (Real.arctan_lt_pi_div_two Rδ)).trans_le hg.1,
      hg.2.trans_lt (Real.arctan_lt_pi_div_two Rδ)⟩
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hmem, htend_ρ, hρT, hδT, hγT, hmax⟩ :=
    exists_maximal_closedLoopPolarSol isOpen_univ hvec hρ₀ (mem_univ δ₀) hγ₀
      (fun _ _ ↦ hv) (isCompact_Icc.prod isCompact_Icc) hK_sub
      (dubinsHorizon1_pos hρ₀ hv δ₀ γ₀ c₁) fun T' ρ' δ' γ' _ hsol' _ ↦ by
        obtain ⟨hT'_le, hγ', hδ', _, _⟩ := dubins_ft_stabilize_apriori hv hc hρ₀ hγ₀ hsol'
        exact ⟨hT'_le, fun t ht ↦ ⟨abs_le.mp (hδ' t ht), abs_le.mp (hγ' t ht).1⟩⟩
  obtain ⟨_, _, _, hratios, hbounds⟩ := dubins_ft_stabilize_apriori hv hc hρ₀ hγ₀ hsol
  have hq_tend : Tendsto (fun t ↦ ρ t / ρ₀) (𝓝[<] T) (𝓝 0) := by
    simpa only [zero_div] using htend_ρ.div_const ρ₀
  have hrpow_tend : ∀ {a : ℝ}, 0 < a → Tendsto (fun t ↦ (ρ t / ρ₀) ^ a) (𝓝[<] T) (𝓝 0) :=
    fun ha ↦ by
      simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using
        ((Real.continuous_rpow_const ha.le).tendsto 0).comp hq_tend
  have hB_tend : Tendsto (fun t ↦ dubinsB (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hupper : Tendsto
        (fun t ↦ backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀) (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hrpow_tend (zero_lt_one.trans hc)).const_mul (backstepBoundM c₁)).mul_const
          (dubinsB δ₀ γ₀)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ dubinsB_nonneg (δ t) (γ t)) ?_
      hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).1
  obtain ⟨hδ_tend, hγ_tend⟩ :=
    tendsto_delta_gamma_zero_of_tendsto_dubinsB hT_pos (fun t ht ↦ (hmem t ht).2) hB_tend
  have hω_tend : Tendsto (fun t ↦ dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    let Cω : ℝ := (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁
    have hupper : Tendsto (fun t ↦ Cω * (ρ t / ρ₀) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀)
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hrpow_tend (sub_pos.mpr hc)).const_mul Cω).mul_const (dubinsB δ₀ γ₀)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).2
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, fun t ht ↦ (hmem t ht).2,
    htend_ρ, hδ_tend, hγ_tend, hω_tend, hρT, hδT, hγT,
    fun T' ρ' δ' γ' hT' hsol' hγ' ↦
      hmax T' ρ' δ' γ' hT' hsol' (fun t ht ↦ ⟨mem_univ _, hγ' t ht⟩),
    hbounds⟩

/-- **Steering-saturation velocity slowdown (cleared-denominator form)**: for any `Ω : ℝ`, if the
constant speed `0 < v` satisfies
`v * (Real.sqrt 2 * backstepBoundM c₁ * (1 + max (c₁ * c₂) (c₁ + c₂)) * dubinsB δ₀ γ₀) ≤ Ω * ρ₀`,
then along any closed-loop polar trajectory under `Papers.arxiv_2509_25571.dubinsOmega1` with `1 <
min c₁ c₂`, `0 < ρ₀`,
and `γ₀ ∈ (-π / 2, π / 2)`, the steering input remains in `[-Ω, Ω]` across
`[0, min (dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) T)`. -/
theorem dubins_ft_stabilize_slowdown_mul {v c₁ c₂ ρ₀ δ₀ γ₀ Ω T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 1 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hslow : v * (Real.sqrt 2 * backstepBoundM c₁ * (1 + max (c₁ * c₂) (c₁ + c₂)) *
      dubinsB δ₀ γ₀) ≤ Ω * ρ₀)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ) :
    ∀ t ∈ Ico 0 (min (dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) T),
      dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t) ∈ Icc (-Ω) Ω := by
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  have hM_nonneg : 0 ≤ backstepBoundM c₁ := (backstepBoundM_pos hc₁).le
  obtain ⟨_, _, _, _, hbounds⟩ := dubins_ft_stabilize_apriori hv hc hρ₀ hγ₀ hsol
  intro t ht
  obtain ⟨_, _, hω_le⟩ := hbounds t ht
  have ht₁_pos := dubinsHorizon1_pos hρ₀ hv δ₀ γ₀ c₁
  have ht_lt_t₁ : t < dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ := ht.2.trans_le (min_le_left _ _)
  have h1_nonneg : 0 ≤ 1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ := by
    linarith [(div_le_one ht₁_pos).mpr ht_lt_t₁.le]
  have h1_le_one : 1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁ ≤ 1 := by
    linarith [div_nonneg ht.1 ht₁_pos.le]
  have hrpow_le : (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ^ (min c₁ c₂ - 1) ≤ 1 :=
    (Real.rpow_le_rpow h1_nonneg h1_le_one (by linarith)).trans_eq (Real.one_rpow _)
  have hpref : 0 ≤ (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁ := by
    positivity
  have hamp_le : (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
      backstepBoundM c₁ * dubinsB δ₀ γ₀ ≤ Ω :=
    calc
      (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁ * dubinsB δ₀ γ₀
        = (v * (Real.sqrt 2 * backstepBoundM c₁ * (1 + max (c₁ * c₂) (c₁ + c₂)) *
            dubinsB δ₀ γ₀)) / ρ₀ := by ring
      _ ≤ (Ω * ρ₀) / ρ₀ := div_le_div_of_nonneg_right hslow hρ₀.le
      _ = Ω := mul_div_cancel_right₀ Ω hρ₀.ne'
  refine abs_le.mp (hω_le.trans ?_)
  calc
    (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁ *
        (1 - t / dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) ^ (min c₁ c₂ - 1) * dubinsB δ₀ γ₀
      ≤ (v / ρ₀) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁ *
          1 * dubinsB δ₀ γ₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hpref)
          (dubinsB_nonneg δ₀ γ₀)
    _ ≤ Ω := by linarith

/-- **Steering-saturation velocity slowdown**: for `0 < Ω` and nonvanishing initial angular norm
`dubinsB δ₀ γ₀ ≠ 0`, choosing `0 < v` at or below the slowdown velocity threshold
`Ω * (ρ₀ / sqrt (δ₀ ^ 2 + tan γ₀ ^ 2)) *`
`(1 / (sqrt 2 * backstepBoundM c₁ * (1 + max (c₁ * c₂) (c₁ + c₂))))`
guarantees `dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t) ∈ [-Ω, Ω]` across
`[0, min (dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) T)`. -/
theorem dubins_ft_stabilize_slowdown {v c₁ c₂ ρ₀ δ₀ γ₀ Ω T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 1 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hΩ : 0 < Ω) (hB₀ : dubinsB δ₀ γ₀ ≠ 0)
    (hslow : v ≤ Ω * (ρ₀ / Real.sqrt (δ₀ ^ 2 + Real.tan γ₀ ^ 2)) *
      (1 / (Real.sqrt 2 * backstepBoundM c₁ * (1 + max (c₁ * c₂) (c₁ + c₂)))))
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega1 v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ) :
    ∀ t ∈ Ico 0 (min (dubinsHorizon1 ρ₀ δ₀ γ₀ v c₁) T),
      dubinsOmega1 v c₁ c₂ (ρ t) (δ t) (γ t) ∈ Icc (-Ω) Ω := by
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  have hB₀_pos : 0 < dubinsB δ₀ γ₀ := lt_of_le_of_ne (dubinsB_nonneg δ₀ γ₀) hB₀.symm
  have hM_pos : 0 < backstepBoundM c₁ := backstepBoundM_pos hc₁
  have hK_pos : 0 < 1 + max (c₁ * c₂) (c₁ + c₂) := by
    linarith [(add_nonneg hc₁ hc₂).trans (le_max_right (c₁ * c₂) (c₁ + c₂))]
  have hden_pos : 0 < Real.sqrt 2 * backstepBoundM c₁ * (1 + max (c₁ * c₂) (c₁ + c₂)) *
      dubinsB δ₀ γ₀ := by positivity
  refine dubins_ft_stabilize_slowdown_mul hv hc hρ₀ hγ₀ ?_ hsol
  rw [← dubinsB_def] at hslow
  refine (mul_le_mul_of_nonneg_right hslow hden_pos.le).trans_eq ?_
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hΩ.ne', hB₀_pos.ne', hM_pos.ne', hK_pos.ne', hsqrt2_ne]

/-- Concrete intended-domain witness for `Papers.arxiv_2509_25571.dubins_ft_stabilize` at
`(v, c₁, c₂, ρ₀, δ₀, γ₀) = (1 / 2, 2, 5, 1, -π / 2, -π / 3)`. -/
theorem dubins_ft_stabilize_witness :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ T ≤ dubinsHorizon1 1 (-(Real.pi / 2)) (-(Real.pi / 3)) (1 / 2) 2 ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 / 2 : ℝ)) (dubinsOmega1 (1 / 2) 2 5)
        1 (-(Real.pi / 2)) (-(Real.pi / 3)) T ρ δ γ ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ dubinsOmega1 (1 / 2) 2 5 (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 := by
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, _, hρ, hδ, hγ, hω, hρT, hδT, hγT, _, _⟩ :=
    dubins_ft_stabilize (v := 1 / 2) (c₁ := 2) (c₂ := 5) (ρ₀ := 1) (γ₀ := -(Real.pi / 3))
      (by norm_num) (by norm_num) (by norm_num) (-(Real.pi / 2))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hρ, hδ, hγ, hω, hρT, hδT, hγT⟩

end FirstOrderBackstepping

/-! ## 2. Higher-Order Smooth Backstepping Controller and Decay-Rate Sharpness -/

section SmoothBackstepping

/-- Higher-order backstepping error variable $\zeta = \tan\gamma + (c_1 / \rho) \delta$. -/
noncomputable def dubinsZeta2 (c₁ ρ δ γ : ℝ) : ℝ :=
  Real.tan γ + (c₁ / ρ) * δ

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsZeta2`. -/
theorem dubinsZeta2_def (c₁ ρ δ γ : ℝ) :
    dubinsZeta2 c₁ ρ δ γ = Real.tan γ + (c₁ / ρ) * δ := rfl

/-- Virtual steering input
$\bar{\omega} = \delta + (c_1 (\tan\gamma + \delta) + c_2 \zeta) / \rho$. -/
noncomputable def dubinsBarOmega2 (c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  δ + (c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ) / ρ

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsBarOmega2`. -/
theorem dubinsBarOmega2_def (c₁ c₂ ρ δ γ : ℝ) :
    dubinsBarOmega2 c₁ c₂ ρ δ γ =
      δ + (c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ) / ρ := rfl

/-- Higher-order smooth backstepping steering control law
$\omega = (v / \rho) (\sin\gamma + \cos^3\gamma\, \bar{\omega})$. -/
noncomputable def dubinsOmega2 (v c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  (v / ρ) * (Real.sin γ + Real.cos γ ^ 3 * dubinsBarOmega2 c₁ c₂ ρ δ γ)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsOmega2`. -/
theorem dubinsOmega2_def (v c₁ c₂ ρ δ γ : ℝ) :
    dubinsOmega2 v c₁ c₂ ρ δ γ =
      (v / ρ) * (Real.sin γ + Real.cos γ ^ 3 * dubinsBarOmega2 c₁ c₂ ρ δ γ) := rfl

/-- Explicit state-norm exponential rate $\beta_1(c_1, c_2, \rho_0) = \min(c_1, c_2) / \rho_0$ for
the higher-order Dubins backstepping controller. -/
noncomputable def dubinsBeta1 (c₁ c₂ ρ₀ : ℝ) : ℝ := min c₁ c₂ / ρ₀

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsBeta1`. -/
theorem dubinsBeta1_def (c₁ c₂ ρ₀ : ℝ) : dubinsBeta1 c₁ c₂ ρ₀ = min c₁ c₂ / ρ₀ := rfl

/-- Explicit steering exponential rate
$\beta_2(c_1, c_2, \rho_0) = \min(c_1, c_2) / (4 \rho_0)$ for the higher-order Dubins backstepping
controller. -/
noncomputable def dubinsBeta2 (c₁ c₂ ρ₀ : ℝ) : ℝ := min c₁ c₂ / (4 * ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsBeta2`. -/
theorem dubinsBeta2_def (c₁ c₂ ρ₀ : ℝ) : dubinsBeta2 c₁ c₂ ρ₀ = min c₁ c₂ / (4 * ρ₀) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.dubinsBeta2` for `0 < min c₁ c₂` and `0 < ρ₀`. -/
theorem dubinsBeta2_pos {c₁ c₂ ρ₀ : ℝ} (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    0 < dubinsBeta2 c₁ c₂ ρ₀ := by rw [dubinsBeta2_def]; positivity

/-- Ordering `dubinsBeta2 c₁ c₂ ρ₀ ≤ dubinsBeta1 c₁ c₂ ρ₀` for `0 < min c₁ c₂` and `0 < ρ₀`. -/
theorem dubinsBeta2_le_dubinsBeta1 {c₁ c₂ ρ₀ : ℝ} (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    dubinsBeta2 c₁ c₂ ρ₀ ≤ dubinsBeta1 c₁ c₂ ρ₀ := by
  rw [dubinsBeta2_def, dubinsBeta1_def]; exact div_le_div_of_nonneg_left hc.le hρ₀ (by linarith)

/-- Explicit state-norm prefactor $N_1(c_1, c_2, \rho_0)$ for the squared angular-norm decay
bound under `Papers.arxiv_2509_25571.dubinsOmega2`. -/
noncomputable def dubinsN1 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
    Real.exp (2 * min c₁ c₂ / ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsN1`. -/
theorem dubinsN1_def (c₁ c₂ ρ₀ : ℝ) :
    dubinsN1 c₁ c₂ ρ₀ =
      (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
        Real.exp (2 * min c₁ c₂ / ρ₀) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.dubinsN1` across all real parameters. -/
theorem dubinsN1_pos (c₁ c₂ ρ₀ : ℝ) : 0 < dubinsN1 c₁ c₂ ρ₀ := by rw [dubinsN1_def]; positivity

/-- Explicit steering prefactor $N_2(c_1, c_2, \rho_0) \ge N_1(c_1, c_2, \rho_0)$ for the
steering-input decay bound under `Papers.arxiv_2509_25571.dubinsOmega2`. -/
noncomputable def dubinsN2 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  max (dubinsN1 c₁ c₂ ρ₀)
    (Real.sqrt (dubinsN1 c₁ c₂ ρ₀) *
      (8 / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
        384 * c₁ * c₂ / min c₁ c₂ ^ 3))

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsN2`. -/
theorem dubinsN2_def (c₁ c₂ ρ₀ : ℝ) :
    dubinsN2 c₁ c₂ ρ₀ =
      max (dubinsN1 c₁ c₂ ρ₀)
        (Real.sqrt (dubinsN1 c₁ c₂ ρ₀) *
          (8 / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
            384 * c₁ * c₂ / min c₁ c₂ ^ 3)) := rfl

/-- Ordering `dubinsN1 c₁ c₂ ρ₀ ≤ dubinsN2 c₁ c₂ ρ₀`. -/
theorem dubinsN1_le_dubinsN2 (c₁ c₂ ρ₀ : ℝ) :
    dubinsN1 c₁ c₂ ρ₀ ≤ dubinsN2 c₁ c₂ ρ₀ := le_max_left _ _

/-- Finite-time parking horizon bound
$t_1(\rho_0, \delta_0, \gamma_0, v, \beta_1, N_1) =
(\rho_0 / v) \sqrt{1 + N_1 e^{-\beta_1} B(\delta_0, \gamma_0)^2}$
for the higher-order smooth backstepping controller. -/
noncomputable def dubinsHorizon2 (ρ₀ δ₀ γ₀ v β₁ N₁ : ℝ) : ℝ :=
  (ρ₀ / v) * Real.sqrt (1 + N₁ * Real.exp (-β₁) * dubinsB δ₀ γ₀ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsHorizon2`. -/
theorem dubinsHorizon2_def (ρ₀ δ₀ γ₀ v β₁ N₁ : ℝ) :
    dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁ =
      (ρ₀ / v) * Real.sqrt (1 + N₁ * Real.exp (-β₁) * dubinsB δ₀ γ₀ ^ 2) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.dubinsHorizon2` for `0 < ρ₀`, `0 < v`, and `0 ≤ N₁`. -/
theorem dubinsHorizon2_pos {ρ₀ v N₁ : ℝ} (hρ₀ : 0 < ρ₀) (hv : 0 < v) (hN₁ : 0 ≤ N₁)
    (δ₀ γ₀ β₁ : ℝ) :
    0 < dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁ := by
  rw [dubinsHorizon2_def]; exact mul_pos (div_pos hρ₀ hv) (Real.sqrt_pos.mpr (by positivity))

private lemma sq_add_linear_sq_le (k d y : ℝ) :
    d ^ 2 + (y + k * d) ^ 2 ≤ (2 + 2 * k ^ 2) * (d ^ 2 + y ^ 2) := by
  have hid : (2 + 2 * k ^ 2) * (d ^ 2 + y ^ 2) - (d ^ 2 + (y + k * d) ^ 2) =
      (y - k * d) ^ 2 + d ^ 2 + 2 * (k * y) ^ 2 := by ring
  have hnonneg : 0 ≤ (y - k * d) ^ 2 + d ^ 2 + 2 * (k * y) ^ 2 := by positivity
  linarith

private lemma zeta2_lyap_le_dubinsB_sq (c₁ ρ δ γ : ℝ) :
    δ ^ 2 + dubinsZeta2 c₁ ρ δ γ ^ 2 ≤ (2 + 2 * c₁ ^ 2 / ρ ^ 2) * dubinsB δ γ ^ 2 := by
  rw [dubinsZeta2_def, dubinsB_sq, show 2 * c₁ ^ 2 / ρ ^ 2 = 2 * (c₁ / ρ) ^ 2 by ring]
  exact sq_add_linear_sq_le (c₁ / ρ) δ (Real.tan γ)

private lemma dubinsB_sq_le_zeta2_lyap (c₁ ρ δ γ : ℝ) :
    dubinsB δ γ ^ 2 ≤ (2 + 2 * c₁ ^ 2 / ρ ^ 2) * (δ ^ 2 + dubinsZeta2 c₁ ρ δ γ ^ 2) := by
  rw [dubinsB_sq, show Real.tan γ = dubinsZeta2 c₁ ρ δ γ + (-(c₁ / ρ)) * δ by
    rw [dubinsZeta2_def]; ring, show 2 * c₁ ^ 2 / ρ ^ 2 = 2 * (-(c₁ / ρ)) ^ 2 by ring]
  exact sq_add_linear_sq_le (-(c₁ / ρ)) δ (dubinsZeta2 c₁ ρ δ γ)

private lemma dubins2_lyapunov_deriv {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega2 v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hγ_in : ∀ s ∈ Ico 0 T', γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      HasDerivWithinAt (fun u ↦ δ u ^ 2 + dubinsZeta2 c₁ (ρ u) (δ u) (γ u) ^ 2)
        (-2 * (v * Real.cos (γ s) / ρ s ^ 2) *
          (c₁ * δ s ^ 2 + c₂ * dubinsZeta2 c₁ (ρ s) (δ s) (γ s) ^ 2))
        (Ico 0 T') s := by
  intro s hs
  have hcos_ne : Real.cos (γ s) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hγ_in s hs)).ne'
  have hρ_ne : ρ s ≠ 0 := (hsol.rho_pos hs).ne'
  have hsin : Real.sin (γ s) = Real.cos (γ s) * Real.tan (γ s) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have hdtan := hsol.isPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma_of_barOmega hs hcos_ne
    (dubinsOmega2_def v c₁ c₂ (ρ s) (δ s) (γ s))
  have hdρ := hsol.hasDerivWithinAt_rho hs
  have hdδ := hsol.hasDerivWithinAt_delta hs
  have hcρ : HasDerivWithinAt (fun u ↦ c₁ / ρ u)
      (-(c₁ * (-v * Real.cos (γ s)) / ρ s ^ 2)) (Ico 0 T') s :=
    (((hdρ.inv hρ_ne).const_mul c₁).congr (fun u _ ↦ div_eq_mul_inv c₁ (ρ u))
      (div_eq_mul_inv c₁ (ρ s))).congr_deriv (by ring)
  refine ((hdδ.pow 2).add ((hdtan.add (hcρ.mul hdδ)).pow 2)).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [hsin, dubinsBarOmega2_def, show Real.tan (γ s) =
      dubinsZeta2 c₁ (ρ s) (δ s) (γ s) - (c₁ / ρ s) * δ s by rw [dubinsZeta2_def]; ring]
  ring

private lemma dubins2_lyapunov_bound {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega2 v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hγ_in : ∀ s ∈ Ico 0 T', γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      dubinsB (δ s) (γ s) ^ 2 ≤
        dubinsN1 c₁ c₂ ρ₀ *
          Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * dubinsB δ₀ γ₀ ^ 2 ∧
      ρ s ≤ ρ₀ := by
  let c : ℝ := min c₁ c₂
  have hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s) :=
    fun s hs ↦ Real.cos_pos_of_mem_Ioo (hγ_in s hs)
  have hρ_le : ∀ s ∈ Ico 0 T', ρ s ≤ ρ₀ :=
    rho_le_init_of_nonpos_deriv hsol.rho_zero (fun s hs ↦ hsol.hasDerivWithinAt_rho hs)
      fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (hcos_pos s hs).le
  let V : ℝ → ℝ := fun s ↦ δ s ^ 2 + dubinsZeta2 c₁ (ρ s) (δ s) (γ s) ^ 2
  let V' : ℝ → ℝ := fun s ↦
    -2 * (v * Real.cos (γ s) / ρ s ^ 2) *
      (c₁ * δ s ^ 2 + c₂ * dubinsZeta2 c₁ (ρ s) (δ s) (γ s) ^ 2)
  have hV_ineq : ∀ s ∈ Ico 0 T',
      V' s ≤ (2 * c * (-v * Real.cos (γ s)) / ρ s ^ 2) * V s := by
    intro s hs
    have hfactor : 0 ≤ 2 * (v * Real.cos (γ s) / ρ s ^ 2) := by
      have := hcos_pos s hs; positivity
    have hquad : c * V s ≤ c₁ * δ s ^ 2 + c₂ * dubinsZeta2 c₁ (ρ s) (δ s) (γ s) ^ 2 := by
      dsimp only [V, c]
      nlinarith [min_le_left c₁ c₂, min_le_right c₁ c₂, sq_nonneg (δ s),
        sq_nonneg (dubinsZeta2 c₁ (ρ s) (δ s) (γ s))]
    have hmul := mul_le_mul_of_nonneg_left hquad hfactor
    dsimp only [V']
    linarith [show (2 * c * (-v * Real.cos (γ s)) / ρ s ^ 2) * V s =
      -(2 * (v * Real.cos (γ s) / ρ s ^ 2) * (c * V s)) by ring]
  have hV_comp := traj_le_exp_inv_of_deriv_le hsol.rho_zero
    (fun s hs ↦ hsol.rho_pos hs) (dubins2_lyapunov_deriv hsol hγ_in)
    (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) hV_ineq
  intro s hs
  have hρs_pos := hsol.rho_pos hs
  have hV0_le : V 0 ≤ (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * dubinsB δ₀ γ₀ ^ 2 := by
    dsimp only [V]; rw [hsol.rho_zero, hsol.delta_zero, hsol.gamma_zero]
    exact zeta2_lyap_le_dubinsB_sq c₁ ρ₀ δ₀ γ₀
  have hexp_split : Real.exp (2 * c * (1 / ρ₀ - 1 / ρ s)) =
      Real.exp (2 * c / ρ₀) * Real.exp (-c / ρ s) *
        Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) := by
    rw [← Real.exp_add, ← Real.exp_add, dubinsBeta1_def]; congr 1
    dsimp only [c]; field_simp [hρ₀.ne', hρs_pos.ne']; ring
  have habsorb : (2 + 2 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-c / ρ s) ≤
      2 + 4 * c₁ ^ 2 / c ^ 2 := by
    have hexp_le_one : Real.exp (-c / ρ s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hρs_pos.le)
    have hmul_sq := mul_le_mul_of_nonneg_left (inv_sq_mul_exp_neg_div_le hc hρs_pos)
      (show 0 ≤ 2 * c₁ ^ 2 by positivity)
    calc
      (2 + 2 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-c / ρ s)
        = 2 * Real.exp (-c / ρ s) + 2 * c₁ ^ 2 * ((1 / ρ s ^ 2) * Real.exp (-c / ρ s)) := by ring
      _ ≤ 2 * 1 + 2 * c₁ ^ 2 * (2 / c ^ 2) := by linarith
      _ = 2 + 4 * c₁ ^ 2 / c ^ 2 := by ring
  refine ⟨?_, hρ_le s hs⟩
  have hp1 : 0 ≤ 2 + 2 * c₁ ^ 2 / ρ s ^ 2 := by positivity
  have hstep1 := (dubinsB_sq_le_zeta2_lyap c₁ (ρ s) (δ s) (γ s)).trans
    (mul_le_mul_of_nonneg_left
      ((hV_comp s hs).trans (mul_le_mul_of_nonneg_right hV0_le (Real.exp_nonneg _))) hp1)
  rw [hexp_split] at hstep1
  refine hstep1.trans ?_
  rw [dubinsN1_def]
  have hrest_nonneg : 0 ≤ (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * Real.exp (2 * c / ρ₀) *
      Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * dubinsB δ₀ γ₀ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right habsorb hrest_nonneg
  dsimp only [c] at hmul ⊢
  linarith [show (2 + 2 * c₁ ^ 2 / ρ s ^ 2) *
      (((2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * dubinsB δ₀ γ₀ ^ 2) *
        (Real.exp (2 * min c₁ c₂ / ρ₀) * Real.exp (-min c₁ c₂ / ρ s) *
          Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)))) =
    ((2 + 2 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-min c₁ c₂ / ρ s)) *
      ((2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * Real.exp (2 * min c₁ c₂ / ρ₀) *
        Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * dubinsB δ₀ γ₀ ^ 2) by ring,
    show (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
        ((2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * Real.exp (2 * min c₁ c₂ / ρ₀) *
          Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * dubinsB δ₀ γ₀ ^ 2) =
      (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
        Real.exp (2 * min c₁ c₂ / ρ₀) *
        Real.exp (-dubinsBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * dubinsB δ₀ γ₀ ^ 2 by ring]

private lemma abs_dubinsOmega2_le {v c₁ c₂ ρ γ : ℝ} (hv : 0 ≤ v) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hρ : 0 < ρ) (δ : ℝ) (hcos : 0 < Real.cos γ) :
    |dubinsOmega2 v c₁ c₂ ρ δ γ| ≤
      v * dubinsB δ γ * (2 / ρ + (2 * c₁ + c₂) / ρ ^ 2 + c₁ * c₂ / ρ ^ 3) := by
  let B : ℝ := dubinsB δ γ
  have hδ_le : |δ| ≤ B := abs_delta_le_dubinsB δ γ
  have htan_le : |Real.tan γ| ≤ B := abs_tan_le_dubinsB δ γ
  have hcos_le : Real.cos γ ≤ 1 := Real.cos_le_one γ
  have hcos3_pos : 0 < Real.cos γ ^ 3 := pow_pos hcos 3
  have hcos3_le : Real.cos γ ^ 3 ≤ 1 := pow_le_one₀ hcos.le hcos_le
  have hsin_le : |Real.sin γ| ≤ B := by
    rw [show Real.sin γ = Real.cos γ * Real.tan γ by
      rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne'], abs_mul, abs_of_pos hcos]
    exact (mul_le_mul hcos_le htan_le (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hζ_le : |dubinsZeta2 c₁ ρ δ γ| ≤ B * (1 + c₁ / ρ) := by
    rw [dubinsZeta2_def]
    calc
      |Real.tan γ + (c₁ / ρ) * δ| ≤ |Real.tan γ| + |(c₁ / ρ) * δ| := abs_add_le _ _
      _ = |Real.tan γ| + (c₁ / ρ) * |δ| := by rw [abs_mul, abs_of_nonneg (div_nonneg hc₁ hρ.le)]
      _ ≤ B + (c₁ / ρ) * B :=
          add_le_add htan_le (mul_le_mul_of_nonneg_left hδ_le (div_nonneg hc₁ hρ.le))
      _ = B * (1 + c₁ / ρ) := by ring
  have hbar_le : |dubinsBarOmega2 c₁ c₂ ρ δ γ| ≤
      B * (1 + (2 * c₁ + c₂) / ρ + c₁ * c₂ / ρ ^ 2) := by
    rw [dubinsBarOmega2_def]
    have htd : |Real.tan γ + δ| ≤ 2 * B :=
      (abs_add_le _ _).trans ((add_le_add htan_le hδ_le).trans_eq (by ring))
    have hnum : |c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ| ≤
        c₁ * (2 * B) + c₂ * (B * (1 + c₁ / ρ)) := by
      calc
        |c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ|
          ≤ |c₁ * (Real.tan γ + δ)| + |c₂ * dubinsZeta2 c₁ ρ δ γ| := abs_add_le _ _
        _ = c₁ * |Real.tan γ + δ| + c₂ * |dubinsZeta2 c₁ ρ δ γ| := by
            rw [abs_mul c₁, abs_mul c₂, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
        _ ≤ c₁ * (2 * B) + c₂ * (B * (1 + c₁ / ρ)) :=
            add_le_add (mul_le_mul_of_nonneg_left htd hc₁) (mul_le_mul_of_nonneg_left hζ_le hc₂)
    calc
      |δ + (c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ) / ρ|
        ≤ |δ| + |(c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ) / ρ| := abs_add_le _ _
      _ = |δ| + |c₁ * (Real.tan γ + δ) + c₂ * dubinsZeta2 c₁ ρ δ γ| / ρ := by
          rw [abs_div, abs_of_pos hρ]
      _ ≤ B + (c₁ * (2 * B) + c₂ * (B * (1 + c₁ / ρ))) / ρ :=
          add_le_add hδ_le (div_le_div_of_nonneg_right hnum hρ.le)
      _ = B * (1 + (2 * c₁ + c₂) / ρ + c₁ * c₂ / ρ ^ 2) := by field_simp [hρ.ne']; ring
  rw [dubinsOmega2_def, abs_mul, abs_of_nonneg (div_nonneg hv hρ.le)]
  have hsum : |Real.sin γ + Real.cos γ ^ 3 * dubinsBarOmega2 c₁ c₂ ρ δ γ| ≤
      B * (2 + (2 * c₁ + c₂) / ρ + c₁ * c₂ / ρ ^ 2) := by
    calc
      |Real.sin γ + Real.cos γ ^ 3 * dubinsBarOmega2 c₁ c₂ ρ δ γ|
        ≤ |Real.sin γ| + |Real.cos γ ^ 3 * dubinsBarOmega2 c₁ c₂ ρ δ γ| := abs_add_le _ _
      _ = |Real.sin γ| + Real.cos γ ^ 3 * |dubinsBarOmega2 c₁ c₂ ρ δ γ| := by
          rw [abs_mul, abs_of_pos hcos3_pos]
      _ ≤ B + 1 * (B * (1 + (2 * c₁ + c₂) / ρ + c₁ * c₂ / ρ ^ 2)) :=
          add_le_add hsin_le (mul_le_mul hcos3_le hbar_le (abs_nonneg _) zero_le_one)
      _ = B * (2 + (2 * c₁ + c₂) / ρ + c₁ * c₂ / ρ ^ 2) := by ring
  calc
    v / ρ * |Real.sin γ + Real.cos γ ^ 3 * dubinsBarOmega2 c₁ c₂ ρ δ γ|
      ≤ v / ρ * (B * (2 + (2 * c₁ + c₂) / ρ + c₁ * c₂ / ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hv hρ.le)
    _ = v * B * (2 / ρ + (2 * c₁ + c₂) / ρ ^ 2 + c₁ * c₂ / ρ ^ 3) := by
        field_simp [hρ.ne']

private lemma dubinsB_le_sqrt_mul_exp {B N₁ b q B₀ : ℝ}
    (hN₁ : 0 ≤ N₁) (hB₀ : 0 ≤ B₀)
    (hsq : B ^ 2 ≤ N₁ * Real.exp (-b / q) * B₀ ^ 2) :
    B ≤ Real.sqrt N₁ * Real.exp (-(b / 2) / q) * B₀ := by
  have hrhs : 0 ≤ Real.sqrt N₁ * Real.exp (-(b / 2) / q) * B₀ := by positivity
  have hexp_sq : Real.exp (-(b / 2) / q) ^ 2 = Real.exp (-b / q) := by
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  refine le_of_sq_le_sq (hsq.trans_eq ?_) hrhs
  rw [mul_pow, mul_pow, Real.sq_sqrt hN₁, hexp_sq]

/-- **A-priori estimates for the higher-order smooth Dubins backstepping controller**: along any
closed-loop polar trajectory `(ρ, δ, γ)` on `[0, T)` starting from `ρ₀ > 0`, `δ₀ ∈ ℝ`, and
`γ₀ ∈ (-π / 2, π / 2)` with `0 < v` and `0 < min c₁ c₂`, using the explicit constants
`β₁ = dubinsBeta1 c₁ c₂ ρ₀`, `β₂ = dubinsBeta2 c₁ c₂ ρ₀`, `N₁ = dubinsN1 c₁ c₂ ρ₀`, and
`N₂ = dubinsN2 c₁ c₂ ρ₀` and horizon `t₁ = dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁`, the horizon satisfies
`T ≤ t₁`, `γ` remains strictly in `(-π / 2, π / 2)`, and both singular distance-ratio bounds and
linear-horizon exponential decay bounds hold. -/
theorem dubins_ft_stabilize2_apriori {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega2 v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ) :
    let β₁ := dubinsBeta1 c₁ c₂ ρ₀
    let β₂ := dubinsBeta2 c₁ c₂ ρ₀
    let N₁ := dubinsN1 c₁ c₂ ρ₀
    let N₂ := dubinsN2 c₁ c₂ ρ₀
    let t₁ := dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁
    T ≤ t₁ ∧
      (∀ t ∈ Ico 0 T,
        |γ t| ≤ Real.arctan (Real.sqrt N₁ * Real.exp (-β₁ / 2) * dubinsB δ₀ γ₀) ∧
          γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t)) ∧
      (∀ t ∈ Ico 0 T,
        |δ t| ≤ Real.sqrt N₁ * Real.exp (-β₁ / 2) * dubinsB δ₀ γ₀) ∧
      (∀ t ∈ Ico 0 T,
        dubinsB (δ t) (γ t) ^ 2 ≤
          N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀ ^ 2 ∧
        |dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀) ∧
      ∀ t ∈ Ico 0 (min t₁ T),
        ρ t ≤ ρ₀ * (1 - t / t₁) ∧
        dubinsB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁ / (1 - t / t₁)) * dubinsB δ₀ γ₀ ^ 2 ∧
        |dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (1 - t / t₁)) * dubinsB δ₀ γ₀ := by
  intro β₁ β₂ N₁ N₂ t₁
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  have hN₁_pos : 0 < N₁ := dubinsN1_pos c₁ c₂ ρ₀
  have hβ₁_pos : 0 < β₁ := div_pos hc hρ₀
  have hβ₂_pos : 0 < β₂ := dubinsBeta2_pos hc hρ₀
  have hB0_nonneg : 0 ≤ dubinsB δ₀ γ₀ := dubinsB_nonneg δ₀ γ₀
  let R : ℝ := Real.sqrt N₁ * Real.exp (-β₁ / 2) * dubinsB δ₀ γ₀
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = N₁ * Real.exp (-β₁) * dubinsB δ₀ γ₀ ^ 2 := by
    dsimp only [R]
    have hexp_sq : Real.exp (-β₁ / 2) ^ 2 = Real.exp (-β₁) := by
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hN₁_pos.le, hexp_sq]
  have hboot := abs_gamma_le_arctan_of_bootstrap (K := R ^ 2) hsol.continuousOn_gamma
    (hsol.gamma_zero.symm ▸ hγ₀) (sq_nonneg R) fun t' ht' hγ_sub s hs ↦ by
      obtain ⟨hB_sub, hρ_sub⟩ :=
        dubins2_lyapunov_bound hv hc hρ₀ (hsol.restrict ht'.1 ht'.2) hγ_sub s hs
      have hq_pos : 0 < ρ s / ρ₀ := div_pos (hsol.rho_pos ⟨hs.1, hs.2.trans_le ht'.2⟩) hρ₀
      have hexp_le : Real.exp (-β₁ / (ρ s / ρ₀)) ≤ Real.exp (-β₁) := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonpos_left (one_le_one_div hq_pos ((div_le_one hρ₀).mpr hρ_sub))
          (neg_nonpos.mpr hβ₁_pos.le)
        linarith [show -β₁ * (1 / (ρ s / ρ₀)) = -β₁ / (ρ s / ρ₀) by ring]
      have htan_le : Real.tan (γ s) ^ 2 ≤ dubinsB (δ s) (γ s) ^ 2 := by
        rw [dubinsB_sq]; linarith [sq_nonneg (δ s)]
      calc
        Real.tan (γ s) ^ 2 ≤ N₁ * Real.exp (-β₁ / (ρ s / ρ₀)) * dubinsB δ₀ γ₀ ^ 2 :=
          htan_le.trans hB_sub
        _ ≤ N₁ * Real.exp (-β₁) * dubinsB δ₀ γ₀ ^ 2 := by gcongr
        _ = R ^ 2 := hR_sq.symm
  have hγ_all : ∀ t ∈ Ico 0 T,
      |γ t| ≤ Real.arctan R ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t) :=
    fun t ht ↦ by simpa only [Real.sqrt_sq hR_nonneg] using hboot t ht
  have hlyap := dubins2_lyapunov_bound hv hc hρ₀ hsol fun t ht ↦ (hγ_all t ht).2.1
  have hB_const : ∀ t ∈ Ico 0 T, dubinsB (δ t) (γ t) ^ 2 ≤ R ^ 2 := by
    intro t ht
    have hq_pos : 0 < ρ t / ρ₀ := div_pos (hsol.rho_pos ht) hρ₀
    have hexp_le : Real.exp (-β₁ / (ρ t / ρ₀)) ≤ Real.exp (-β₁) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonpos_left
        (one_le_one_div hq_pos ((div_le_one hρ₀).mpr (hlyap t ht).2)) (neg_nonpos.mpr hβ₁_pos.le)
      linarith [show -β₁ * (1 / (ρ t / ρ₀)) = -β₁ / (ρ t / ρ₀) by ring]
    calc
      dubinsB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀ ^ 2 :=
        (hlyap t ht).1
      _ ≤ N₁ * Real.exp (-β₁) * dubinsB δ₀ γ₀ ^ 2 := by gcongr
      _ = R ^ 2 := hR_sq.symm
  have hδ_all : ∀ t ∈ Ico 0 T, |δ t| ≤ R := fun t ht ↦
    (abs_delta_le_dubinsB (δ t) (γ t)).trans (le_of_sq_le_sq (hB_const t ht) hR_nonneg)
  have hω_ratio : ∀ t ∈ Ico 0 T,
      |dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
        v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀ := by
    intro t ht
    have hρt_pos := hsol.rho_pos ht
    have hB_unsq := dubinsB_le_sqrt_mul_exp hN₁_pos.le hB0_nonneg (hlyap t ht).1
    let c₄ : ℝ := min c₁ c₂ / 4
    have hc₄_pos : 0 < c₄ := by dsimp only [c₄]; positivity
    have hexp_split : Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) =
        Real.exp (-c₄ / ρ t) * Real.exp (-β₂ / (ρ t / ρ₀)) := by
      rw [← Real.exp_add]; congr 1
      dsimp only [β₁, β₂, c₄]; rw [dubinsBeta1_def, dubinsBeta2_def]
      field_simp [hρ₀.ne', hρt_pos.ne']; ring
    have habsorb : (2 / ρ t + (2 * c₁ + c₂) / ρ t ^ 2 + c₁ * c₂ / ρ t ^ 3) *
        Real.exp (-c₄ / ρ t) ≤
        8 / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
          384 * c₁ * c₂ / min c₁ c₂ ^ 3 := by
      have hm1 := mul_le_mul_of_nonneg_left (inv_mul_exp_neg_div_le hc₄_pos hρt_pos) zero_le_two
      have hm2 := mul_le_mul_of_nonneg_left (inv_sq_mul_exp_neg_div_le hc₄_pos hρt_pos)
        (show 0 ≤ 2 * c₁ + c₂ by positivity)
      have hm3 := mul_le_mul_of_nonneg_left (inv_cube_mul_exp_neg_div_le hc₄_pos hρt_pos)
        (mul_nonneg hc₁ hc₂)
      calc
        (2 / ρ t + (2 * c₁ + c₂) / ρ t ^ 2 + c₁ * c₂ / ρ t ^ 3) * Real.exp (-c₄ / ρ t)
          = 2 * ((1 / ρ t) * Real.exp (-c₄ / ρ t)) +
              (2 * c₁ + c₂) * ((1 / ρ t ^ 2) * Real.exp (-c₄ / ρ t)) +
              c₁ * c₂ * ((1 / ρ t ^ 3) * Real.exp (-c₄ / ρ t)) := by ring
        _ ≤ 2 * (1 / c₄) + (2 * c₁ + c₂) * (2 / c₄ ^ 2) + c₁ * c₂ * (6 / c₄ ^ 3) := by linarith
        _ = 8 / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
              384 * c₁ * c₂ / min c₁ c₂ ^ 3 := by dsimp only [c₄]; field_simp [hc.ne']; ring
    have hN₂_ge : Real.sqrt N₁ *
        (8 / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
          384 * c₁ * c₂ / min c₁ c₂ ^ 3) ≤ N₂ := le_max_right _ _
    have hpoly_nonneg : 0 ≤ 2 / ρ t + (2 * c₁ + c₂) / ρ t ^ 2 + c₁ * c₂ / ρ t ^ 3 := by
      positivity
    calc
      |dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)|
        ≤ v * dubinsB (δ t) (γ t) *
            (2 / ρ t + (2 * c₁ + c₂) / ρ t ^ 2 + c₁ * c₂ / ρ t ^ 3) :=
          abs_dubinsOmega2_le hv.le hc₁ hc₂ hρt_pos (δ t) (hγ_all t ht).2.2
      _ ≤ v * (Real.sqrt N₁ * Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) * dubinsB δ₀ γ₀) *
            (2 / ρ t + (2 * c₁ + c₂) / ρ t ^ 2 + c₁ * c₂ / ρ t ^ 3) := by gcongr
      _ = (Real.sqrt N₁ * ((2 / ρ t + (2 * c₁ + c₂) / ρ t ^ 2 + c₁ * c₂ / ρ t ^ 3) *
            Real.exp (-c₄ / ρ t))) *
            (v * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀) := by rw [hexp_split]; ring
      _ ≤ (Real.sqrt N₁ * (8 / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
            384 * c₁ * c₂ / min c₁ c₂ ^ 3)) *
            (v * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀) := by gcongr
      _ ≤ N₂ * (v * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀) := by gcongr
      _ = v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀ := by ring
  have htan_const : ∀ t ∈ Ico 0 T,
      Real.tan (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁) * dubinsB δ₀ γ₀ ^ 2 := by
    intro t ht
    have htan_le : Real.tan (γ t) ^ 2 ≤ dubinsB (δ t) (γ t) ^ 2 := by
      rw [dubinsB_sq]; linarith [sq_nonneg (δ t)]
    exact htan_le.trans ((hB_const t ht).trans_eq hR_sq)
  have hρ_lin : ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / t₁) := by
    simpa only [t₁, dubinsHorizon2_def] using
      rho_le_linear_of_tan_sq_le hv hρ₀ (by positivity) hsol.rho_zero
        (fun t ht ↦ hsol.hasDerivWithinAt_rho ht) (fun t ht ↦ (hγ_all t ht).2.2) htan_const
  have hT_le : T ≤ t₁ :=
    horizon_ge_of_rho_pos_and_le_linear (dubinsHorizon2_pos hρ₀ hv hN₁_pos.le δ₀ γ₀ β₁)
      (fun t ht ↦ hsol.rho_pos ht) hρ_lin
  refine ⟨hT_le, hγ_all, hδ_all, fun t ht ↦ ⟨(hlyap t ht).1, hω_ratio t ht⟩, fun t ht ↦ ?_⟩
  have ht_T : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hρt_lin := hρ_lin t ht_T
  have hq_pos : 0 < ρ t / ρ₀ := div_pos (hsol.rho_pos ht_T) hρ₀
  have hq_lin : ρ t / ρ₀ ≤ 1 - t / t₁ := (div_le_iff₀ hρ₀).mpr (by linarith)
  have hinv_le := one_div_le_one_div_of_le hq_pos hq_lin
  have hexp_mon : ∀ {b : ℝ}, 0 ≤ b →
      Real.exp (-b / (ρ t / ρ₀)) ≤ Real.exp (-b / (1 - t / t₁)) := by
    intro b hb
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left hinv_le (neg_nonpos.mpr hb)
    linarith [show -b * (1 / (ρ t / ρ₀)) = -b / (ρ t / ρ₀) by ring,
      show -b * (1 / (1 - t / t₁)) = -b / (1 - t / t₁) by ring]
  have hN₂_nonneg : 0 ≤ N₂ := hN₁_pos.le.trans (dubinsN1_le_dubinsN2 c₁ c₂ ρ₀)
  refine ⟨hρt_lin, (hlyap t ht_T).1.trans ?_, (hω_ratio t ht_T).trans ?_⟩
  · have hm := hexp_mon hβ₁_pos.le; gcongr
  · have hm := hexp_mon hβ₂_pos.le; gcongr

private lemma tendsto_exp_neg_div_zero {r : ℝ → ℝ} {b T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hr_pos : ∀ t ∈ Ico 0 T, 0 < r t)
    (hr_tend : Tendsto r (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ Real.exp (-b / r t)) (𝓝[<] T) (𝓝 0) := by
  have hupper : Tendsto (fun t ↦ (1 / b) * r t) (𝓝[<] T) (𝓝 0) := by
    simpa only [mul_zero] using hr_tend.const_mul (1 / b)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ Real.exp_nonneg _) ?_ hupper
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have hrt := hr_pos t ⟨ht.1.le, ht.2⟩
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (inv_mul_exp_neg_div_le hb hrt) hrt.le)
  field_simp [hrt.ne']

/-- **Half-global smooth finite-time deadbeat parking under higher-order backstepping**: for any
`0 < v`, `0 < min c₁ c₂`, and `0 < ρ₀`, there exist decay rates `β₁ ≥ β₂ > 0` and prefactors
`N₂ ≥ N₁ > 0` such that for every `δ₀ ∈ ℝ` and `γ₀ ∈ (-π / 2, π / 2)` there exist a unique maximal
deadbeat parking horizon `0 < T ≤ dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁` and a closed-loop trajectory
`(ρ, δ, γ)` under `Papers.arxiv_2509_25571.dubinsOmega2` with `(ρ, δ, γ, ω) → 0` as `t → T⁻`, `(ρ
T, δ T, γ T) = 0`,
and linear-horizon distance and exponential state/steering decay bounds on `[0, min t₁ T)`. -/
theorem dubins_ft_stabilize2 {v c₁ c₂ ρ₀ : ℝ} (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    ∃ β₁ β₂ N₁ N₂ : ℝ,
      β₁ ≥ β₂ ∧ β₂ > 0 ∧ N₂ ≥ N₁ ∧ N₁ > 0 ∧
      ∀ (δ₀ γ₀ : ℝ), γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
          0 < T ∧ T ≤ dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁ ∧
          IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega2 v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ ∧
          (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
          Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
          Tendsto (fun t ↦ dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
          ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
          (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
            IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (dubinsOmega2 v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
            (∀ t ∈ Ico 0 T', γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
            T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
          ∀ t ∈ Ico 0 (min (dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁) T),
            ρ t ≤ ρ₀ * (1 - t / dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁) ∧
            dubinsB (δ t) (γ t) ^ 2 ≤
              N₁ * Real.exp (-β₁ / (1 - t / dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁)) *
                dubinsB δ₀ γ₀ ^ 2 ∧
            |dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
              v * N₂ * Real.exp (-β₂ / (1 - t / dubinsHorizon2 ρ₀ δ₀ γ₀ v β₁ N₁)) *
                dubinsB δ₀ γ₀ := by
  let β₁ := dubinsBeta1 c₁ c₂ ρ₀
  let β₂ := dubinsBeta2 c₁ c₂ ρ₀
  let N₁ := dubinsN1 c₁ c₂ ρ₀
  let N₂ := dubinsN2 c₁ c₂ ρ₀
  have hβ₁_pos : 0 < β₁ := div_pos hc hρ₀
  have hβ₂_pos : 0 < β₂ := dubinsBeta2_pos hc hρ₀
  have hN₁_pos : 0 < N₁ := dubinsN1_pos c₁ c₂ ρ₀
  refine ⟨β₁, β₂, N₁, N₂, dubinsBeta2_le_dubinsBeta1 hc hρ₀, hβ₂_pos,
    dubinsN1_le_dubinsN2 c₁ c₂ ρ₀, hN₁_pos, fun δ₀ γ₀ hγ₀ ↦ ?_⟩
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ univ ∧ z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have hvec : ContDiffOn ℝ 1 (polarClosedLoopVec (fun _ _ _ ↦ v) (dubinsOmega2 v c₁ c₂)) Ω := by
    refine contDiffOn_polarClosedLoopVec (fun z hz ↦ hz.1.ne') contDiffOn_const ?_
    have hz0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) Ω := (contDiffOn_pi.mp contDiffOn_id) 0
    have hz1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) Ω := (contDiffOn_pi.mp contDiffOn_id) 1
    have hz2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) Ω := (contDiffOn_pi.mp contDiffOn_id) 2
    have hsin : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.sin (z 2)) Ω :=
      Real.contDiff_sin.contDiffOn.comp hz2 (mapsTo_univ _ _)
    have hcos : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.cos (z 2)) Ω :=
      Real.contDiff_cos.contDiffOn.comp hz2 (mapsTo_univ _ _)
    have htan : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.tan (z 2)) Ω :=
      (hsin.div hcos fun z hz ↦ (Real.cos_pos_of_mem_Ioo hz.2.2).ne').congr
        fun z _ ↦ Real.tan_eq_sin_div_cos (z 2)
    have hζ : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ dubinsZeta2 c₁ (z 0) (z 1) (z 2)) Ω :=
      htan.add ((contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul hz1)
    have hbar : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ dubinsBarOmega2 c₁ c₂ (z 0) (z 1) (z 2)) Ω :=
      hz1.add (((contDiffOn_const.mul (htan.add hz1)).add (contDiffOn_const.mul hζ)).div
        hz0 fun z hz ↦ hz.1.ne')
    exact (contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul (hsin.add ((hcos.pow 3).mul hbar))
  let Rδ : ℝ := Real.sqrt N₁ * Real.exp (-β₁ / 2) * dubinsB δ₀ γ₀
  let Kδγ : Set (ℝ × ℝ) := Icc (-Rδ) Rδ ×ˢ Icc (-Real.arctan Rδ) (Real.arctan Rδ)
  have hK_sub : Kδγ ⊆ univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro ⟨d, g⟩ ⟨_, hg⟩
    exact ⟨mem_univ d, (neg_lt_neg (Real.arctan_lt_pi_div_two Rδ)).trans_le hg.1,
      hg.2.trans_lt (Real.arctan_lt_pi_div_two Rδ)⟩
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hmem, htend_ρ, hρT, hδT, hγT, hmax⟩ :=
    exists_maximal_closedLoopPolarSol isOpen_univ hvec hρ₀ (mem_univ δ₀) hγ₀
      (fun _ _ ↦ hv) (isCompact_Icc.prod isCompact_Icc) hK_sub
      (dubinsHorizon2_pos hρ₀ hv hN₁_pos.le δ₀ γ₀ β₁) fun T' ρ' δ' γ' _ hsol' _ ↦ by
        obtain ⟨hT'_le, hγ', hδ', _, _⟩ := dubins_ft_stabilize2_apriori hv hc hρ₀ hγ₀ hsol'
        exact ⟨hT'_le, fun t ht ↦ ⟨abs_le.mp (hδ' t ht), abs_le.mp (hγ' t ht).1⟩⟩
  obtain ⟨_, _, _, hratios, hbounds⟩ := dubins_ft_stabilize2_apriori hv hc hρ₀ hγ₀ hsol
  have hq_pos : ∀ t ∈ Ico 0 T, 0 < ρ t / ρ₀ := fun t ht ↦ div_pos (hsol.rho_pos ht) hρ₀
  have hq_tend : Tendsto (fun t ↦ ρ t / ρ₀) (𝓝[<] T) (𝓝 0) := by
    simpa only [zero_div] using htend_ρ.div_const ρ₀
  have hB_tend : Tendsto (fun t ↦ dubinsB (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hexp_half := tendsto_exp_neg_div_zero hT_pos (half_pos hβ₁_pos) hq_pos hq_tend
    have hupper : Tendsto
        (fun t ↦ Real.sqrt N₁ * Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) * dubinsB δ₀ γ₀)
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hexp_half.const_mul (Real.sqrt N₁)).mul_const (dubinsB δ₀ γ₀)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ dubinsB_nonneg (δ t) (γ t)) ?_
      hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    exact dubinsB_le_sqrt_mul_exp hN₁_pos.le (dubinsB_nonneg δ₀ γ₀) (hratios t ⟨ht.1.le, ht.2⟩).1
  obtain ⟨hδ_tend, hγ_tend⟩ :=
    tendsto_delta_gamma_zero_of_tendsto_dubinsB hT_pos (fun t ht ↦ (hmem t ht).2) hB_tend
  have hω_tend : Tendsto (fun t ↦ dubinsOmega2 v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hexp2 := tendsto_exp_neg_div_zero hT_pos hβ₂_pos hq_pos hq_tend
    have hupper : Tendsto
        (fun t ↦ v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * dubinsB δ₀ γ₀) (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hexp2.const_mul (v * N₂)).mul_const (dubinsB δ₀ γ₀)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).2
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, fun t ht ↦ (hmem t ht).2,
    htend_ρ, hδ_tend, hγ_tend, hω_tend, hρT, hδT, hγT,
    fun T' ρ' δ' γ' hT' hsol' hγ' ↦
      hmax T' ρ' δ' γ' hT' hsol' (fun t ht ↦ ⟨mem_univ _, hγ' t ht⟩),
    hbounds⟩

/-- Concrete intended-domain witness for `Papers.arxiv_2509_25571.dubins_ft_stabilize2` at
`(v, c₁, c₂, ρ₀, δ₀, γ₀) = (1 / 2, 6 / 5, 6 / 5, 1, -π / 2, -π / 3)`. -/
theorem dubins_ft_stabilize2_witness :
    ∃ (β₁ β₂ N₁ N₂ T : ℝ) (ρ δ γ : ℝ → ℝ),
      β₁ ≥ β₂ ∧ β₂ > 0 ∧ N₂ ≥ N₁ ∧ N₁ > 0 ∧
      0 < T ∧ T ≤ dubinsHorizon2 1 (-(Real.pi / 2)) (-(Real.pi / 3)) (1 / 2) β₁ N₁ ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 / 2 : ℝ))
        (dubinsOmega2 (1 / 2) (6 / 5) (6 / 5))
        1 (-(Real.pi / 2)) (-(Real.pi / 3)) T ρ δ γ ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ dubinsOmega2 (1 / 2) (6 / 5) (6 / 5) (ρ t) (δ t) (γ t))
        (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 := by
  obtain ⟨β₁, β₂, N₁, N₂, hβ, hβ₂, hN, hN₁, hall⟩ :=
    dubins_ft_stabilize2 (v := 1 / 2) (c₁ := 6 / 5) (c₂ := 6 / 5) (ρ₀ := 1)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, _, hρ, hδ, hγ, hω, hρT, hδT, hγT, _, _⟩ :=
    hall (-(Real.pi / 2)) (-(Real.pi / 3)) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨β₁, β₂, N₁, N₂, T, ρ, δ, γ, hβ, hβ₂, hN, hN₁, hT_pos, hT_le, hsol,
    hρ, hδ, hγ, hω, hρT, hδT, hγT⟩

private lemma exists_unit_dubins2_sol {ρ₀ γ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ ρ₀ ≤ T ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 : ℝ)) (dubinsOmega2 1 1 1) ρ₀ 0 γ₀ T ρ δ γ ∧
      (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      ∀ t ∈ Ico 0 T, ρ₀ - t ≤ ρ t := by
  obtain ⟨_, _, _, _, _, _, _, _, hexists⟩ :=
    dubins_ft_stabilize2 (v := 1) (c₁ := 1) (c₂ := 1) (ρ₀ := ρ₀)
      zero_lt_one (by norm_num) hρ₀
  obtain ⟨T, ρ, δ, γ, hT_pos, _, hsol, hγ_in, htend_ρ, _, _, _, _, _, _, _, _⟩ :=
    hexists 0 γ₀ hγ₀
  have hρ_lower : ∀ s ∈ Ico 0 T, ρ₀ - s ≤ ρ s := fun s hs ↦ by
    have h :=
      rho_ge_sub_mul zero_le_one hsol.rho_zero (fun u hu ↦ hsol.hasDerivWithinAt_rho hu) s hs
    linarith
  have hlin_tend : Tendsto (fun s ↦ ρ₀ - s) (𝓝[<] T) (𝓝 (ρ₀ - T)) :=
    (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  have hle : ρ₀ - T ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlin_tend htend_ρ ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs using hρ_lower s ⟨hs.1.le, hs.2⟩
  exact ⟨T, ρ, δ, γ, hT_pos, by linarith, hsol, hγ_in, hρ_lower⟩

private lemma exp_quarter_contradiction {β₁ ρ₀ N₁ ε : ℝ}
    (hβ₁ : 0 < β₁) (hρ₀ : 0 < ρ₀) (hN₁ : 0 < N₁) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hε_small : ε ≤ (β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2))))
    (hgap : Real.exp (-β₁ / (2 * ε)) ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * N₁ * Real.exp (-3 * β₁ / (4 * ε))) :
    False := by
  have hm := mul_le_mul_of_nonneg_right hgap (Real.exp_nonneg (3 * β₁ / (4 * ε)))
  have hlhs : Real.exp (-β₁ / (2 * ε)) * Real.exp (3 * β₁ / (4 * ε)) =
      Real.exp (β₁ / (4 * ε)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  have hrhs : (2 + 2 / (ρ₀ * ε) ^ 2) * N₁ * Real.exp (-3 * β₁ / (4 * ε)) *
      Real.exp (3 * β₁ / (4 * ε)) = N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) := by
    rw [mul_assoc (_ * N₁), ← Real.exp_add,
      show -3 * β₁ / (4 * ε) + 3 * β₁ / (4 * ε) = 0 by ring, Real.exp_zero]; ring
  have hexp_le : Real.exp (β₁ / (4 * ε)) ≤ N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) := by linarith
  have hx_nonneg : 0 ≤ β₁ / (4 * ε) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hx3 : (β₁ / (4 * ε)) ^ 3 / 6 ≤ N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) := by
    have hx2 : 0 ≤ (β₁ / (4 * ε)) ^ 2 / 2 := by positivity
    linarith
  have hm3 := mul_le_mul_of_nonneg_right hx3 (pow_nonneg hε.le 3)
  have hl3 : (β₁ / (4 * ε)) ^ 3 / 6 * ε ^ 3 = β₁ ^ 3 / 384 := by field_simp [hε.ne']; ring
  have hr3 : N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) * ε ^ 3 = N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2) := by
    field_simp [hρ₀.ne', hε.ne']
  have hpoly : β₁ ^ 3 / 384 ≤ N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2) := by linarith
  have hε3_le : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε, show ε ≤ 1 by linarith]
  have hC_pos : 0 < N₁ * (2 + 2 / ρ₀ ^ 2) := by positivity
  have hL_pos : 0 < β₁ ^ 3 / 384 := by positivity
  have hrhs_lt : N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2) ≤ (β₁ ^ 3 / 384) / 2 := calc
    N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2)
      ≤ N₁ * (2 * ε + 2 * ε / ρ₀ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hN₁.le
    _ = ε * (N₁ * (2 + 2 / ρ₀ ^ 2)) := by ring
    _ ≤ ((β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2)))) * (N₁ * (2 + 2 / ρ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_right hε_small hC_pos.le
    _ = (β₁ ^ 3 / 384) / 2 := by field_simp [hC_pos.ne']
  linarith

/-- **Sharpness of $\rho_0$-dependent exponential decay rates**: for `(v, c₁, c₂) = (1, 1, 1)`,
there do not exist $\rho_0$-independent constants `β₁ ≥ β₂ > 0` such that for every `ρ₀ > 0` some
`N₂ ≥ N₁ > 0` makes the linear-horizon squared-norm bound
`dubinsB (δ t) (γ t) ^ 2 ≤ N₁ * exp (-β₁ / (1 - t / t₁)) * dubinsB δ₀ γ₀ ^ 2`
hold across all initial angles `δ₀ ∈ ℝ`, `γ₀ ∈ (-π / 2, π / 2)` and closed-loop trajectories of
`Papers.arxiv_2509_25571.dubinsOmega2 1 1 1`. -/
theorem not_exists_rho0_indep_beta_dubins2 :
    ¬ ∃ β₁ β₂ : ℝ, β₁ ≥ β₂ ∧ β₂ > 0 ∧
      ∀ ρ₀ : ℝ, 0 < ρ₀ →
        ∃ N₁ N₂ : ℝ, N₂ ≥ N₁ ∧ N₁ > 0 ∧
          ∀ (δ₀ γ₀ : ℝ), γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
            ∀ (T : ℝ) (ρ δ γ : ℝ → ℝ),
              IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 : ℝ)) (dubinsOmega2 1 1 1)
                ρ₀ δ₀ γ₀ T ρ δ γ →
              (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
              ∀ t ∈ Ico 0 (min (dubinsHorizon2 ρ₀ δ₀ γ₀ 1 β₁ N₁) T),
                dubinsB (δ t) (γ t) ^ 2 ≤
                  N₁ * Real.exp (-β₁ / (1 - t / dubinsHorizon2 ρ₀ δ₀ γ₀ 1 β₁ N₁)) *
                    dubinsB δ₀ γ₀ ^ 2 := by
  rintro ⟨β₁, β₂, hβ, hβ₂_pos, hforall_ρ₀⟩
  have hβ₁_pos : 0 < β₁ := hβ₂_pos.trans_le hβ
  have hρ₀_pos : 0 < 4 / β₁ := div_pos (by norm_num) hβ₁_pos
  obtain ⟨N₁, _, _, hN₁_pos, hclaim⟩ := hforall_ρ₀ (4 / β₁) hρ₀_pos
  obtain ⟨ρ₀, hρ₀_def⟩ : ∃ r : ℝ, r = 4 / β₁ := ⟨4 / β₁, rfl⟩
  rw [← hρ₀_def] at hρ₀_pos hclaim
  obtain ⟨ε, hε_def⟩ : ∃ e : ℝ,
      e = min (1 / 2) ((β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2)))) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; exact lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := hε_def ▸ min_le_left _ _
  have hε_small : ε ≤ (β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2))) := hε_def ▸ min_le_right _ _
  obtain ⟨τ, hτ_def⟩ : ∃ s : ℝ, s = Real.sqrt ((ε / 3) / (N₁ * Real.exp (-β₁))) := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hτ_sq : τ ^ 2 = (ε / 3) / (N₁ * Real.exp (-β₁)) := by
    rw [hτ_def]; exact Real.sq_sqrt (by positivity)
  have hγ₀_mem : Real.arctan τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt.mp (by rw [← Real.arctan_neg]; exact Real.arctan_lt_pi_div_two (-τ)),
      Real.arctan_lt_pi_div_two τ⟩
  obtain ⟨T, ρ, δ, γ, hT_pos, hρ₀_le_T, hsol, hγ_in, hρ_lower⟩ :=
    exists_unit_dubins2_sol hρ₀_pos hγ₀_mem
  obtain ⟨t₁, ht₁_def⟩ : ∃ h : ℝ, h = dubinsHorizon2 ρ₀ 0 (Real.arctan τ) 1 β₁ N₁ := ⟨_, rfl⟩
  have hB0_sq : dubinsB 0 (Real.arctan τ) ^ 2 = τ ^ 2 := by
    rw [dubinsB_sq, Real.tan_arctan, zero_pow two_ne_zero, zero_add]
  have ht₁_eq : t₁ = ρ₀ * Real.sqrt (1 + ε / 3) := by
    rw [ht₁_def, dubinsHorizon2_def, div_one, hB0_sq, hτ_sq]
    congr 2
    have hexp_ne : Real.exp (-β₁) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hN₁_pos.ne', hexp_ne]
  have hρ₀_le_t₁ : ρ₀ ≤ t₁ := by
    rw [ht₁_eq]
    have h1 : 1 ≤ Real.sqrt (1 + ε / 3) := Real.one_le_sqrt.mpr (by linarith)
    nlinarith
  have ht₁_le : t₁ ≤ ρ₀ * (1 + ε / 3) := by
    rw [ht₁_eq]
    have hsqrt_le : Real.sqrt (1 + ε / 3) ≤ 1 + ε / 3 := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_left hsqrt_le hρ₀_pos.le
  obtain ⟨t, ht_def⟩ : ∃ u : ℝ, u = ρ₀ * (1 - ε) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [ht_def]; exact mul_pos hρ₀_pos (by linarith)
  have ht_lt_ρ₀ : t < ρ₀ := by rw [ht_def]; nlinarith
  have ht_mem_T : t ∈ Ico 0 T := ⟨ht_pos.le, ht_lt_ρ₀.trans_le hρ₀_le_T⟩
  have hupper := hclaim 0 (Real.arctan τ) hγ₀_mem T ρ δ γ hsol hγ_in t
    ⟨ht_pos.le, ht_lt_ρ₀.trans_le (ht₁_def ▸ le_min hρ₀_le_t₁ hρ₀_le_T)⟩
  rw [← ht₁_def, hB0_sq] at hupper
  have hVt_eq := traj_eq_exp_inv_of_deriv_eq (a := 2) hT_pos hsol.rho_zero
    (fun s hs ↦ hsol.rho_pos hs)
    (fun s hs ↦ (dubins2_lyapunov_deriv hsol hγ_in s hs).congr_deriv (by ring))
    (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) (fun _ _ ↦ rfl) t ht_mem_T
  have hV0_eq : δ 0 ^ 2 + dubinsZeta2 1 (ρ 0) (δ 0) (γ 0) ^ 2 = τ ^ 2 := by
    rw [hsol.rho_zero, hsol.delta_zero, hsol.gamma_zero, dubinsZeta2_def, Real.tan_arctan]; ring
  have hρt_ge : ρ₀ * ε ≤ ρ t := by linarith [hρ_lower t ht_mem_T]
  have hexp_low : Real.exp (-β₁ / (2 * ε)) ≤ Real.exp (2 * (1 / ρ₀ - 1 / ρ t)) := by
    apply Real.exp_le_exp.mpr
    have hinv_le := one_div_le_one_div_of_le (mul_pos hρ₀_pos hε_pos) hρt_ge
    have hrew : -2 / (ρ₀ * ε) = -β₁ / (2 * ε) := by
      rw [hρ₀_def]; field_simp [hβ₁_pos.ne', hε_pos.ne']; ring
    have hpos_term : 0 ≤ 2 / ρ₀ := by positivity
    linarith [show 2 * (1 / ρ₀ - 1 / ρ t) = 2 / ρ₀ - 2 * (1 / ρ t) by ring,
      show -2 * (1 / (ρ₀ * ε)) = -2 / (ρ₀ * ε) by ring]
  have hVt_low : τ ^ 2 * Real.exp (-β₁ / (2 * ε)) ≤
      δ t ^ 2 + dubinsZeta2 1 (ρ t) (δ t) (γ t) ^ 2 := by
    rw [hVt_eq, hV0_eq]; exact mul_le_mul_of_nonneg_left hexp_low (sq_nonneg τ)
  have hVt_le_B : δ t ^ 2 + dubinsZeta2 1 (ρ t) (δ t) (γ t) ^ 2 ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * dubinsB (δ t) (γ t) ^ 2 := by
    have hsq_le : (ρ₀ * ε) ^ 2 ≤ ρ t ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hρ₀_pos.le hε_pos.le) hρt_ge 2
    have hdiv_le : 2 * 1 ^ 2 / ρ t ^ 2 ≤ 2 / (ρ₀ * ε) ^ 2 := by
      rw [one_pow, mul_one]
      exact div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos (mul_pos hρ₀_pos hε_pos)) hsq_le
    exact (zeta2_lyap_le_dubinsB_sq 1 (ρ t) (δ t) (γ t)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hρ₀_pos hρ₀_le_t₁
  have h1mt_pos : 0 < 1 - t / t₁ := by
    linarith [(div_lt_one ht₁_pos).mpr (ht_lt_ρ₀.trans_le hρ₀_le_t₁)]
  have h1mt_le : 1 - t / t₁ ≤ 4 * ε / 3 := by
    rw [show 1 - t / t₁ = (t₁ - t) / t₁ by field_simp [ht₁_pos.ne']]
    calc
      (t₁ - t) / t₁ ≤ (ρ₀ * (4 * ε / 3)) / t₁ :=
        div_le_div_of_nonneg_right (by linarith) ht₁_pos.le
      _ ≤ (ρ₀ * (4 * ε / 3)) / ρ₀ :=
          div_le_div_of_nonneg_left (by positivity) hρ₀_pos hρ₀_le_t₁
      _ = 4 * ε / 3 := mul_div_cancel_left₀ _ hρ₀_pos.ne'
  have hexp_high : Real.exp (-β₁ / (1 - t / t₁)) ≤ Real.exp (-3 * β₁ / (4 * ε)) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le h1mt_pos h1mt_le)
      (neg_nonpos.mpr hβ₁_pos.le)
    have hrew : -β₁ * (1 / (4 * ε / 3)) = -3 * β₁ / (4 * ε) := by field_simp [hε_pos.ne']
    linarith [show -β₁ * (1 / (1 - t / t₁)) = -β₁ / (1 - t / t₁) by ring]
  have hupper' : dubinsB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-3 * β₁ / (4 * ε)) * τ ^ 2 :=
    hupper.trans (by gcongr)
  have hcomb : τ ^ 2 * Real.exp (-β₁ / (2 * ε)) ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * (N₁ * Real.exp (-3 * β₁ / (4 * ε)) * τ ^ 2) :=
    hVt_low.trans (hVt_le_B.trans (mul_le_mul_of_nonneg_left hupper' (by positivity)))
  have hgap : Real.exp (-β₁ / (2 * ε)) ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * N₁ * Real.exp (-3 * β₁ / (4 * ε)) :=
    le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hτ_pos)
  exact exp_quarter_contradiction hβ₁_pos hρ₀_pos hN₁_pos hε_pos hε_half hε_small hgap

end SmoothBackstepping

end Papers.arxiv_2509_25571
