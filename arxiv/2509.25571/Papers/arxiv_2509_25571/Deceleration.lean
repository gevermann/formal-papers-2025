module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstić, Kwang Hak Kim, and
   Velimir Todorovski, "Half-Global Deadbeat Parking for Dubins Vehicle", arXiv:2509.25571 (v1),
   https://arxiv.org/abs/2509.25571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_25571.Backstepping

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Decelerating Deadbeat Parking for the Unicycle

Formalization of Section IV-B of `arXiv:2509.25571v1` ("Decelerating towards the target"),
establishing half-global finite-time deadbeat parking of the polar unicycle under a decelerating
forward velocity profile $v(\rho) = c_0 \rho^{n / (n + 1)}$ paired with first-order inverse-distance
backstepping steering:

1. **Decelerating controller, steering constant, and parking horizon**: forward velocity profile
   `decelV` ($v(\rho) = c_0 \rho^{n / (n + 1)}$), steering law `decelOmega`, steering-bound constant
   `decelConstA` ($a = \sqrt{2}(1 + \max\{c_1 c_2, c_1 + c_2\}) M(c_1)$), and horizon bound
   `decelHorizon` ($t_1 = (n + 1)(\rho_0^{1 / (n + 1)} / c_0)\sqrt{1 + M(c_1)^2 B_0^2}$), recovering
   constant-speed `dubinsHorizon1` at $n = 0$.
2. **Radial power-law change of variables and closed-loop estimates**: exact derivative
   transformation `hasDerivWithinAt_rpow_inv_succ_of_decelV` sending $\dot{\rho} = -c_0 \rho^{n / (n
   + 1)} \cos\gamma$ to $\frac{d}{dt}(\rho^{1 / (n + 1)}) = -(c_0 / (n + 1)) \cos\gamma$, Lyapunov
   power-law decay of $V = \delta^2 + (\tan\gamma + c_1 \delta)^2$, bootstrap trapping of $\gamma(t)
   \in (-\pi/2, \pi/2)$, and a-priori closed-loop estimates `decel_ft_stabilize_apriori`.
3. **Maximal finite-time deadbeat parking and terminal velocity decay**: existence, uniqueness, and
   terminal convergence of $(\rho, \delta, \gamma, \omega)$ (and of $v(\rho(t))$ for $0 < n$) to
   zero as $t \to T^-$ (`decel_ft_stabilize`, `decel_ft_stabilize_exists_a`), together with a
   concrete intended-domain witness (`decel_ft_stabilize_witness`).

## Main declarations

* `decelV`, `decelV_def`, `decelV_pos`, `decelV_nonneg`, `decelV_zero_of_pos`, `decelV_zero_nat`
* `decelOmega`, `decelOmega_def`
* `decelConstA`, `decelConstA_def`, `decelConstA_pos`, `decelConstA_nonneg`
* `decelHorizon`, `decelHorizon_def`, `decelHorizon_pos`, `decelHorizon_zero_nat`
* `hasDerivWithinAt_rpow_inv_succ_of_decelV`
* `decel_ft_stabilize_apriori`, `decel_ft_stabilize`, `decel_ft_stabilize_exists_a`,
  `decel_ft_stabilize_witness`

## Source correspondence

* Section IV-B, `\eqref{eq:unicycle_polar}`,
  `\eqref{eq-rho-boundslow1}`, `\eqref{eq-omega(t)-boundslow1}`, `\label{fig:sim_thrm9}`: `decelV`,
  `decelOmega`, `decelConstA`, `decelHorizon`, `hasDerivWithinAt_rpow_inv_succ_of_decelV`,
  `decel_ft_stabilize_apriori`, `decel_ft_stabilize`, `decel_ft_stabilize_exists_a`,
  `decel_ft_stabilize_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

/-! ## 1. Decelerating Controller, Steering Constant, and Horizon -/

section DecelController

/-- Decelerating forward velocity law $v(\rho) = c_0 \rho^{n / (n + 1)}$ for deadbeat parking of the
polar unicycle. -/
noncomputable def decelV (c₀ : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  c₀ * ρ ^ ((n : ℝ) / ((n : ℝ) + 1))

/-- Defining equality for `Papers.arxiv_2509_25571.decelV`. -/
theorem decelV_def (c₀ : ℝ) (n : ℕ) (ρ : ℝ) :
    decelV c₀ n ρ = c₀ * ρ ^ ((n : ℝ) / ((n : ℝ) + 1)) := rfl

/-- Strict positivity of `Papers.arxiv_2509_25571.decelV` for `0 < c₀` and `0 < ρ`. -/
theorem decelV_pos {c₀ ρ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) (hρ : 0 < ρ) :
    0 < decelV c₀ n ρ := by
  rw [decelV_def]
  exact mul_pos hc₀ (Real.rpow_pos_of_pos hρ _)

/-- Nonnegativity of `Papers.arxiv_2509_25571.decelV` for `0 ≤ c₀` and `0 ≤ ρ`. -/
theorem decelV_nonneg {c₀ ρ : ℝ} (hc₀ : 0 ≤ c₀) (n : ℕ) (hρ : 0 ≤ ρ) :
    0 ≤ decelV c₀ n ρ := by
  rw [decelV_def]
  exact mul_nonneg hc₀ (Real.rpow_nonneg hρ _)

/-- For `0 < n`, `Papers.arxiv_2509_25571.decelV` vanishes at zero radial distance `ρ = 0`. -/
theorem decelV_zero_of_pos (c₀ : ℝ) {n : ℕ} (hn : 0 < n) :
    decelV c₀ n 0 = 0 := by
  have hexp_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) :=
    div_pos (Nat.cast_pos.mpr hn) (by positivity)
  rw [decelV_def, Real.zero_rpow hexp_pos.ne', mul_zero]

/-- At `n = 0`, `Papers.arxiv_2509_25571.decelV` reduces to the constant forward velocity `c₀`. -/
@[simp, grind =]
theorem decelV_zero_nat (c₀ ρ : ℝ) : decelV c₀ 0 ρ = c₀ := by
  simp [decelV_def]

/-- First-order backstepping steering control law paired with the decelerating velocity profile
`Papers.arxiv_2509_25571.decelV`. -/
noncomputable def decelOmega (c₀ c₁ c₂ : ℝ) (n : ℕ) (ρ δ γ : ℝ) : ℝ :=
  dubinsOmega1 (decelV c₀ n ρ) c₁ c₂ ρ δ γ

/-- Defining equality for `Papers.arxiv_2509_25571.decelOmega`. -/
theorem decelOmega_def (c₀ c₁ c₂ : ℝ) (n : ℕ) (ρ δ γ : ℝ) :
    decelOmega c₀ c₁ c₂ n ρ δ γ = dubinsOmega1 (decelV c₀ n ρ) c₁ c₂ ρ δ γ := rfl

/-- Steering-bound constant $a = \sqrt{2}(1 + \max\{c_1 c_2, c_1 + c_2\}) M(c_1)$ for
decelerating unicycle deadbeat parking. -/
noncomputable def decelConstA (c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁

/-- Defining equality for `Papers.arxiv_2509_25571.decelConstA`. -/
theorem decelConstA_def (c₁ c₂ : ℝ) :
    decelConstA c₁ c₂ = Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * backstepBoundM c₁ := rfl

/-- Positivity of `Papers.arxiv_2509_25571.decelConstA` for `0 ≤ c₁` and `0 ≤ c₂`. -/
theorem decelConstA_pos {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    0 < decelConstA c₁ c₂ := by
  rw [decelConstA_def]
  have hmax : 0 ≤ max (c₁ * c₂) (c₁ + c₂) := (add_nonneg hc₁ hc₂).trans (le_max_right _ _)
  have hM : 0 < backstepBoundM c₁ := backstepBoundM_pos hc₁
  positivity

/-- Nonnegativity of `Papers.arxiv_2509_25571.decelConstA` for `0 ≤ c₁` and `0 ≤ c₂`. -/
theorem decelConstA_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    0 ≤ decelConstA c₁ c₂ :=
  (decelConstA_pos hc₁ hc₂).le

/-- Finite-time deadbeat parking horizon bound
$t_1 = (n + 1) (\rho_0^{1 / (n + 1)} / c_0) \sqrt{1 + M(c_1)^2 B(\delta_0, \gamma_0)^2}$ for the
decelerating unicycle controller. -/
noncomputable def decelHorizon (ρ₀ δ₀ γ₀ c₀ c₁ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (ρ₀ ^ (1 / ((n : ℝ) + 1)) / c₀) *
    Real.sqrt (1 + backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.decelHorizon`. -/
theorem decelHorizon_def (ρ₀ δ₀ γ₀ c₀ c₁ : ℝ) (n : ℕ) :
    decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n =
      ((n : ℝ) + 1) * (ρ₀ ^ (1 / ((n : ℝ) + 1)) / c₀) *
        Real.sqrt (1 + backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.decelHorizon` for `0 < ρ₀` and `0 < c₀`. -/
theorem decelHorizon_pos {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (δ₀ γ₀ c₁ : ℝ) (n : ℕ) :
    0 < decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n := by
  rw [decelHorizon_def]
  have hrpow : 0 < ρ₀ ^ (1 / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hρ₀ _
  exact mul_pos (mul_pos (by positivity) (div_pos hrpow hc₀)) (Real.sqrt_pos.mpr (by positivity))

/-- At `n = 0`, `Papers.arxiv_2509_25571.decelHorizon` coincides with the constant-speed horizon
`Papers.arxiv_2509_25571.dubinsHorizon1`. -/
@[simp, grind =]
theorem decelHorizon_zero_nat (ρ₀ δ₀ γ₀ c₀ c₁ : ℝ) :
    decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ 0 = dubinsHorizon1 ρ₀ δ₀ γ₀ c₀ c₁ := by
  simp [decelHorizon_def, dubinsHorizon1_def]

end DecelController

/-! ## 2. Radial Change of Variables, Closed-Loop Estimates, and Deadbeat Parking -/

section DecelStabilization

/-- **Radial power-law change of variables**: if `0 < ρ t` and
$\dot{\rho}(t) = -v_{\mathrm{decel}}(\rho(t)) \cos\gamma(t)$ within `s` at `t` under
`Papers.arxiv_2509_25571.decelV c₀ n`, then the transformed radial coordinate $r(u) = \rho(u)^{1 /
(n + 1)}$ satisfies
$\dot{r}(t) = -(c_0 / (n + 1)) \cos\gamma(t)$ within `s` at `t`. -/
theorem hasDerivWithinAt_rpow_inv_succ_of_decelV {ρ γ : ℝ → ℝ} {c₀ t : ℝ} {n : ℕ} {s : Set ℝ}
    (hρ : 0 < ρ t)
    (hd : HasDerivWithinAt ρ (-decelV c₀ n (ρ t) * Real.cos (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ ρ u ^ (1 / ((n : ℝ) + 1)))
      (-(c₀ / ((n : ℝ) + 1)) * Real.cos (γ t)) s t := by
  refine (hd.rpow_const (Or.inl hρ.ne')).congr_deriv ?_
  rw [decelV_def]
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : (n : ℝ) / ((n : ℝ) + 1) + (1 / ((n : ℝ) + 1) - 1) = 0 := by
    field_simp [hm]; ring
  have hmul : ρ t ^ ((n : ℝ) / ((n : ℝ) + 1)) * ρ t ^ (1 / ((n : ℝ) + 1) - 1) = 1 := by
    rw [← Real.rpow_add hρ, hexp, Real.rpow_zero]
  have hdiv : -(c₀ / ((n : ℝ) + 1)) * Real.cos (γ t) =
      -(c₀ * Real.cos (γ t) * (1 / ((n : ℝ) + 1))) := by ring
  rw [hdiv]
  linear_combination -(c₀ * Real.cos (γ t) * (1 / ((n : ℝ) + 1))) * hmul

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

private lemma horizon_ge_of_pos_and_le_linear {r : ℝ → ℝ} {r₀ t₁ T : ℝ}
    (ht₁ : 0 < t₁) (hpos : ∀ t ∈ Ico 0 T, 0 < r t)
    (hlin : ∀ t ∈ Ico 0 T, r t ≤ r₀ * (1 - t / t₁)) :
    T ≤ t₁ := by
  by_contra hgt
  have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁.le, not_le.mp hgt⟩
  have h1 := hpos t₁ ht₁_mem
  have h2 := hlin t₁ ht₁_mem
  rw [div_self ht₁.ne', sub_self, mul_zero] at h2
  linarith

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

private lemma decelV_div_self {c₀ ρ : ℝ} (n : ℕ) (hρ : 0 < ρ) :
    decelV c₀ n ρ / ρ = c₀ / ρ ^ (1 / ((n : ℝ) + 1)) := by
  rw [decelV_def]
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : (n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 1 := by
    field_simp [hm]
  have hpow : ρ ^ ((n : ℝ) / ((n : ℝ) + 1)) * ρ ^ (1 / ((n : ℝ) + 1)) = ρ := by
    rw [← Real.rpow_add hρ, hexp, Real.rpow_one]
  have hr_ne : ρ ^ (1 / ((n : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  rw [div_eq_div_iff hρ.ne' hr_ne]
  linear_combination c₀ * hpow

private lemma rpow_inv_succ_pow_succ {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = x := by
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hx, Nat.cast_add, Nat.cast_one,
    one_div_mul_cancel hm, Real.rpow_one]

private lemma rpow_inv_succ_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / ((n : ℝ) + 1))) ^ n = x ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hx, one_div_mul_eq_div]

private lemma decel_lyapunov_bound {c₀ c₁ c₂ : ℝ} {n : ℕ} {ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hc : 1 / ((n : ℝ) + 1) < min c₁ c₂)
    (hsol : IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)
      ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hγ_in : ∀ s ∈ Ico 0 T', γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      dubinsB (δ s) (γ s) ^ 2 ≤
        backstepBoundM c₁ ^ 2 * (ρ s / ρ₀) ^ (2 * min c₁ c₂) * dubinsB δ₀ γ₀ ^ 2 ∧
      ρ s ≤ ρ₀ := by
  have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s) :=
    fun s hs ↦ Real.cos_pos_of_mem_Ioo (hγ_in s hs)
  have hρ_le : ∀ s ∈ Ico 0 T', ρ s ≤ ρ₀ :=
    rho_le_init_of_nonpos_deriv hsol.rho_zero (fun s hs ↦ hsol.hasDerivWithinAt_rho hs)
      fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (decelV_pos hc₀ n (hsol.rho_pos hs)).le) (hcos_pos s hs).le
  let ζ : ℝ → ℝ := fun s ↦ Real.tan (γ s) + c₁ * δ s
  let V : ℝ → ℝ := fun s ↦ δ s ^ 2 + ζ s ^ 2
  let V' : ℝ → ℝ := fun s ↦
    -2 * (decelV c₀ n (ρ s) * Real.cos (γ s) / ρ s) * (c₁ * δ s ^ 2 + c₂ * ζ s ^ 2)
  have hVd : ∀ s ∈ Ico 0 T', HasDerivWithinAt V (V' s) (Ico 0 T') s := by
    intro s hs
    have hcos_ne : Real.cos (γ s) ≠ 0 := (hcos_pos s hs).ne'
    have hsin : Real.sin (γ s) = Real.cos (γ s) * Real.tan (γ s) := by
      rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
    let ωbar : ℝ := (1 + c₁ * c₂) * δ s + (c₁ + c₂) * Real.tan (γ s)
    have hω_eq : decelOmega c₀ c₁ c₂ n (ρ s) (δ s) (γ s) =
        decelV c₀ n (ρ s) / ρ s * (Real.sin (γ s) + Real.cos (γ s) ^ 3 * ωbar) := by
      dsimp only [ωbar]; rw [decelOmega_def, dubinsOmega1_def, hsin]; ring
    have hdtan := hsol.isPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma_of_barOmega hs hcos_ne hω_eq
    have hdδ := hsol.hasDerivWithinAt_delta hs
    refine ((hdδ.pow 2).add ((hdtan.add (hdδ.const_mul c₁)).pow 2)).congr_deriv ?_
    dsimp only [V', ζ, ωbar, Pi.add_apply]; rw [hsin]; ring
  have hV_ineq : ∀ s ∈ Ico 0 T',
      V' s ≤ (2 * min c₁ c₂ * (-decelV c₀ n (ρ s) * Real.cos (γ s)) / ρ s) * V s := by
    intro s hs
    have hv_pos := decelV_pos hc₀ n (hsol.rho_pos hs)
    have hfactor : 0 ≤ 2 * (decelV c₀ n (ρ s) * Real.cos (γ s) / ρ s) :=
      mul_nonneg zero_le_two (div_nonneg (mul_nonneg hv_pos.le (hcos_pos s hs).le)
        (hsol.rho_pos hs).le)
    have hquad : min c₁ c₂ * V s ≤ c₁ * δ s ^ 2 + c₂ * ζ s ^ 2 := by
      dsimp only [V]
      nlinarith [min_le_left c₁ c₂, min_le_right c₁ c₂, sq_nonneg (δ s), sq_nonneg (ζ s)]
    have hmul := mul_le_mul_of_nonneg_left hquad hfactor
    dsimp only [V']
    linarith [show (2 * min c₁ c₂ * (-decelV c₀ n (ρ s) * Real.cos (γ s)) / ρ s) * V s =
      -(2 * (decelV c₀ n (ρ s) * Real.cos (γ s) / ρ s) * (min c₁ c₂ * V s)) by ring]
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

private lemma decelOmega_le_ratio_bound {c₀ c₁ c₂ ρ₀ δ₀ γ₀ ρ δ γ : ℝ} {n : ℕ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ)
    (hcos : 0 < Real.cos γ)
    (hB : dubinsB δ γ ≤ backstepBoundM c₁ * (ρ / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀) :
    |decelOmega c₀ c₁ c₂ n ρ δ γ| ≤
      c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / ρ₀ ^ (1 / ((n : ℝ) + 1)) *
        (ρ / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1)) := by
  have hq_pos : 0 < ρ / ρ₀ := div_pos hρ hρ₀
  have hr_pos : 0 < ρ ^ (1 / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hρ _
  have hr0_pos : 0 < ρ₀ ^ (1 / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hρ₀ _
  have hsplit : (decelV c₀ n ρ / ρ) * (ρ / ρ₀) ^ min c₁ c₂ =
      (c₀ / ρ₀ ^ (1 / ((n : ℝ) + 1))) * (ρ / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1)) := by
    rw [decelV_div_self n hρ]
    have hexp : (ρ / ρ₀) ^ min c₁ c₂ =
        (ρ / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1)) * (ρ / ρ₀) ^ (1 / ((n : ℝ) + 1)) := by
      conv_lhs =>
        rw [show min c₁ c₂ = (min c₁ c₂ - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) by ring]
      rw [Real.rpow_add hq_pos]
    rw [hexp, Real.div_rpow hρ.le hρ₀.le (1 / ((n : ℝ) + 1))]
    field_simp [hr_pos.ne', hr0_pos.ne']
  have hv_nonneg := decelV_nonneg hc₀.le n hρ.le
  have h1 : |decelOmega c₀ c₁ c₂ n ρ δ γ| ≤
      (decelV c₀ n ρ / ρ) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) * dubinsB δ γ := by
    rw [decelOmega_def]
    exact abs_dubinsOmega1_le hv_nonneg hc₁ hc₂ hρ δ hcos
  have hmax_nonneg : 0 ≤ max (c₁ * c₂) (c₁ + c₂) := (add_nonneg hc₁ hc₂).trans (le_max_right _ _)
  have h2 : 0 ≤ (decelV c₀ n ρ / ρ) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) := by
    positivity
  calc
    |decelOmega c₀ c₁ c₂ n ρ δ γ|
      ≤ (decelV c₀ n ρ / ρ) * Real.sqrt 2 * (1 + max (c₁ * c₂) (c₁ + c₂)) *
          (backstepBoundM c₁ * (ρ / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀) :=
        h1.trans (mul_le_mul_of_nonneg_left hB h2)
    _ = ((decelV c₀ n ρ / ρ) * (ρ / ρ₀) ^ min c₁ c₂) * (decelConstA c₁ c₂ * dubinsB δ₀ γ₀) := by
        rw [decelConstA_def]; ring
    _ = c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / ρ₀ ^ (1 / ((n : ℝ) + 1)) *
          (ρ / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1)) := by
        rw [hsplit]; ring

/-- **A-priori estimates for the decelerating unicycle controller**: along any closed-loop polar
trajectory `(ρ, δ, γ)` on `[0, T)` under `Papers.arxiv_2509_25571.decelV` and
`Papers.arxiv_2509_25571.decelOmega` starting from
`ρ₀ > 0`, `δ₀ ∈ ℝ`, and `γ₀ ∈ (-π / 2, π / 2)` with `0 < c₀` and `1 / (n + 1) < min c₁ c₂`,
the horizon satisfies `T ≤ decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n`, the line-of-sight angle remains
strictly inside `(-π / 2, π / 2)` via bootstrap invariance, distance-ratio bounds hold on `[0, T)`,
and all four polynomial-decay estimates hold on `[0, min t₁ T)`. -/
theorem decel_ft_stabilize_apriori {c₀ c₁ c₂ : ℝ} {n : ℕ} {ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hc : 1 / ((n : ℝ) + 1) < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hsol : IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)
      ρ₀ δ₀ γ₀ T ρ δ γ) :
    T ≤ decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n ∧
      (∀ t ∈ Ico 0 T,
        |γ t| ≤ Real.arctan (backstepBoundM c₁ * dubinsB δ₀ γ₀) ∧
          γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t)) ∧
      (∀ t ∈ Ico 0 T, |δ t| ≤ backstepBoundM c₁ * dubinsB δ₀ γ₀) ∧
      (∀ t ∈ Ico 0 T,
        dubinsB (δ t) (γ t) ≤
          backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ ∧
        |decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)| ≤
          c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / ρ₀ ^ (1 / ((n : ℝ) + 1)) *
            (ρ t / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1))) ∧
      ∀ t ∈ Ico 0 (min (decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) T),
        ρ t ≤ ρ₀ * (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (n + 1) ∧
        dubinsB (δ t) (γ t) ≤
          backstepBoundM c₁ * dubinsB δ₀ γ₀ *
            (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (((n : ℝ) + 1) * min c₁ c₂) ∧
        decelV c₀ n (ρ t) ≤
          c₀ * ρ₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) *
            (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ n ∧
        |decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)| ≤
          c₀ * decelConstA c₁ c₂ * backstepBoundM c₁ * dubinsB δ₀ γ₀ /
            ρ₀ ^ (1 / ((n : ℝ) + 1)) *
            (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (((n : ℝ) + 1) * min c₁ c₂ - 1) := by
  have hm_pos : 0 < (n : ℝ) + 1 := by positivity
  have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hc_pos : 0 < min c₁ c₂ := hinv_pos.trans hc
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  have hM_one : 1 ≤ backstepBoundM c₁ := one_le_backstepBoundM hc₁
  have hM_nonneg : 0 ≤ backstepBoundM c₁ := (backstepBoundM_pos hc₁).le
  have hB0_nonneg : 0 ≤ dubinsB δ₀ γ₀ := dubinsB_nonneg δ₀ γ₀
  have hMB_nonneg : 0 ≤ backstepBoundM c₁ * dubinsB δ₀ γ₀ := mul_nonneg hM_nonneg hB0_nonneg
  let K : ℝ := (backstepBoundM c₁ * dubinsB δ₀ γ₀) ^ 2
  have hboot := abs_gamma_le_arctan_of_bootstrap (K := K) hsol.continuousOn_gamma
    (hsol.gamma_zero.symm ▸ hγ₀) (sq_nonneg _) fun t' ht' hγ_sub s hs ↦ by
      obtain ⟨hB_sub, hρ_sub⟩ :=
        decel_lyapunov_bound hc₀ hc (hsol.restrict ht'.1 ht'.2) hγ_sub s hs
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
  have hlyap := decel_lyapunov_bound hc₀ hc hsol fun t ht ↦ (hγ_all t ht).2.1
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
      (Real.rpow_le_rpow hq_nonneg ((div_le_one hρ₀).mpr (hlyap t ht).2) hc_pos.le).trans_eq
        (Real.one_rpow _)
    calc
      |δ t| ≤ backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ :=
        (abs_delta_le_dubinsB (δ t) (γ t)).trans (hB_ratio t ht)
      _ ≤ backstepBoundM c₁ * 1 * dubinsB δ₀ γ₀ := by gcongr
      _ = backstepBoundM c₁ * dubinsB δ₀ γ₀ := by ring
  have hω_ratio : ∀ t ∈ Ico 0 T,
      |decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)| ≤
        c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / ρ₀ ^ (1 / ((n : ℝ) + 1)) *
          (ρ t / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1)) := fun t ht ↦
    decelOmega_le_ratio_bound hc₀ hc₁ hc₂ hρ₀ (hsol.rho_pos ht) (hγ_all t ht).2.2
      (hB_ratio t ht)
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
  let r : ℝ → ℝ := fun u ↦ ρ u ^ (1 / ((n : ℝ) + 1))
  let r₀ : ℝ := ρ₀ ^ (1 / ((n : ℝ) + 1))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hρ₀ _
  have hr_zero : r 0 = r₀ := by dsimp only [r, r₀]; rw [hsol.rho_zero]
  have hrd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt r (-(c₀ / ((n : ℝ) + 1)) * Real.cos (γ t)) (Ico 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_rpow_inv_succ_of_decelV (hsol.rho_pos ht)
      (hsol.hasDerivWithinAt_rho ht)
  have ht₁_eq : (r₀ / (c₀ / ((n : ℝ) + 1))) *
      Real.sqrt (1 + backstepBoundM c₁ ^ 2 * dubinsB δ₀ γ₀ ^ 2) =
      decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n := by
    rw [decelHorizon_def]; dsimp only [r₀]
    field_simp [hc₀.ne', hm_pos.ne']
  have hr_lin : ∀ t ∈ Ico 0 T, r t ≤ r₀ * (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) := by
    intro t ht
    have hraw := rho_le_linear_of_tan_sq_le (div_pos hc₀ hm_pos) hr₀_pos (by positivity) hr_zero
      hrd (fun s hs ↦ (hγ_all s hs).2.2) htan_const t ht
    rwa [ht₁_eq] at hraw
  have ht₁_pos : 0 < decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n :=
    decelHorizon_pos hρ₀ hc₀ δ₀ γ₀ c₁ n
  have hT_le : T ≤ decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n :=
    horizon_ge_of_pos_and_le_linear ht₁_pos
      (fun t ht ↦ Real.rpow_pos_of_pos (hsol.rho_pos ht) _) hr_lin
  refine ⟨hT_le, hγ_all, hδ_all, fun t ht ↦ ⟨hB_ratio t ht, hω_ratio t ht⟩, fun t ht ↦ ?_⟩
  let t₁ : ℝ := decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n
  have ht_T : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have ht_lt_t₁ : t < t₁ := ht.2.trans_le (min_le_left _ _)
  have h1_nonneg : 0 ≤ 1 - t / t₁ := by linarith [(div_le_one ht₁_pos).mpr ht_lt_t₁.le]
  have hρ_pos := hsol.rho_pos ht_T
  have hr_nonneg : 0 ≤ r t := (Real.rpow_pos_of_pos hρ_pos _).le
  have hrt : r t ≤ r₀ * (1 - t / t₁) := hr_lin t ht_T
  have hρ_bound : ρ t ≤ ρ₀ * (1 - t / t₁) ^ (n + 1) := by
    have hpow := pow_le_pow_left₀ hr_nonneg hrt (n + 1)
    rw [mul_pow] at hpow
    dsimp only [r, r₀] at hpow
    rwa [rpow_inv_succ_pow_succ hρ_pos.le n, rpow_inv_succ_pow_succ hρ₀.le n] at hpow
  have hq_nonneg : 0 ≤ ρ t / ρ₀ := div_nonneg hρ_pos.le hρ₀.le
  have hq_le : ρ t / ρ₀ ≤ (1 - t / t₁) ^ (n + 1) := (div_le_iff₀ hρ₀).mpr (by linarith)
  have hB_bound : dubinsB (δ t) (γ t) ≤
      backstepBoundM c₁ * dubinsB δ₀ γ₀ * (1 - t / t₁) ^ (((n : ℝ) + 1) * min c₁ c₂) := by
    have hrpow := Real.rpow_le_rpow hq_nonneg hq_le hc_pos.le
    rw [← Real.rpow_natCast (1 - t / t₁) (n + 1), ← Real.rpow_mul h1_nonneg,
      Nat.cast_add, Nat.cast_one] at hrpow
    calc
      dubinsB (δ t) (γ t)
        ≤ backstepBoundM c₁ * (ρ t / ρ₀) ^ min c₁ c₂ * dubinsB δ₀ γ₀ := hB_ratio t ht_T
      _ ≤ backstepBoundM c₁ * (1 - t / t₁) ^ (((n : ℝ) + 1) * min c₁ c₂) * dubinsB δ₀ γ₀ := by
          gcongr
      _ = backstepBoundM c₁ * dubinsB δ₀ γ₀ * (1 - t / t₁) ^ (((n : ℝ) + 1) * min c₁ c₂) := by
          ring
  have hv_bound : decelV c₀ n (ρ t) ≤
      c₀ * ρ₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) * (1 - t / t₁) ^ n := by
    have hpow := pow_le_pow_left₀ hr_nonneg hrt n
    rw [mul_pow] at hpow
    dsimp only [r, r₀] at hpow
    rw [rpow_inv_succ_pow hρ_pos.le n, rpow_inv_succ_pow hρ₀.le n] at hpow
    rw [decelV_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hc₀.le
  have hω_bound : |decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)| ≤
      c₀ * decelConstA c₁ c₂ * backstepBoundM c₁ * dubinsB δ₀ γ₀ /
        ρ₀ ^ (1 / ((n : ℝ) + 1)) * (1 - t / t₁) ^ (((n : ℝ) + 1) * min c₁ c₂ - 1) := by
    have hrpow := Real.rpow_le_rpow hq_nonneg hq_le (sub_nonneg.mpr hc.le)
    have hexp_eq : ((n + 1 : ℕ) : ℝ) * (min c₁ c₂ - 1 / ((n : ℝ) + 1)) =
        ((n : ℝ) + 1) * min c₁ c₂ - 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      field_simp [hm_pos.ne']
    rw [← Real.rpow_natCast (1 - t / t₁) (n + 1), ← Real.rpow_mul h1_nonneg, hexp_eq] at hrpow
    have ha_nonneg := decelConstA_nonneg hc₁ hc₂
    have hpref_le : c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / r₀ ≤
        c₀ * decelConstA c₁ c₂ * backstepBoundM c₁ * dubinsB δ₀ γ₀ / r₀ := by
      refine div_le_div_of_nonneg_right ?_ hr₀_pos.le
      have hprod_nonneg : 0 ≤ c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ := by positivity
      calc
        c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀
          = (c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀) * 1 := (mul_one _).symm
        _ ≤ (c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀) * backstepBoundM c₁ :=
            mul_le_mul_of_nonneg_left hM_one hprod_nonneg
        _ = c₀ * decelConstA c₁ c₂ * backstepBoundM c₁ * dubinsB δ₀ γ₀ := by ring
    have hpref_nonneg : 0 ≤ c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / r₀ := by positivity
    have hstep1 := (hω_ratio t ht_T).trans
      (mul_le_mul_of_nonneg_left hrpow hpref_nonneg)
    exact hstep1.trans (mul_le_mul_of_nonneg_right hpref_le (Real.rpow_nonneg h1_nonneg _))
  exact ⟨hρ_bound, hB_bound, hv_bound, hω_bound⟩

/-- **Half-global finite-time deadbeat parking with decelerating velocity**: for any forward gain
`0 < c₀`, deceleration exponent `n : ℕ`, steering gains satisfying `1 / (n + 1) < min c₁ c₂`,
initial radial distance `0 < ρ₀`, polar angle `δ₀ ∈ ℝ`, and line-of-sight angle
`γ₀ ∈ (-π / 2, π / 2)`, there exist a unique maximal deadbeat parking horizon
`0 < T ≤ decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n` and a closed-loop polar trajectory `(ρ, δ, γ)` under
`Papers.arxiv_2509_25571.decelV` and `Papers.arxiv_2509_25571.decelOmega` such that `ρ`, `δ`,
`γ`, and `ω` all converge to `0` as
`t → T⁻` (along with the forward velocity `decelV c₀ n (ρ t)` whenever `0 < n`),
`(ρ T, δ T, γ T) = (0, 0, 0)`, and the four polynomial-decay distance, angular-norm, velocity,
and steering bounds hold on `[0, min t₁ T)`. -/
theorem decel_ft_stabilize {c₀ c₁ c₂ : ℝ} {n : ℕ} {ρ₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 1 / ((n : ℝ) + 1) < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (δ₀ : ℝ) {γ₀ : ℝ} (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ T ≤ decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n ∧
      IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)
        ρ₀ δ₀ γ₀ T ρ δ γ ∧
      (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
      (0 < n → Tendsto (fun t ↦ decelV c₀ n (ρ t)) (𝓝[<] T) (𝓝 0)) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
      (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
        IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)
          ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
        (∀ t ∈ Ico 0 T', γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
        T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
      ∀ t ∈ Ico 0 (min (decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) T),
        ρ t ≤ ρ₀ * (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (n + 1) ∧
        dubinsB (δ t) (γ t) ≤
          backstepBoundM c₁ * dubinsB δ₀ γ₀ *
            (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (((n : ℝ) + 1) * min c₁ c₂) ∧
        decelV c₀ n (ρ t) ≤
          c₀ * ρ₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) *
            (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ n ∧
        |decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)| ≤
          c₀ * decelConstA c₁ c₂ * backstepBoundM c₁ * dubinsB δ₀ γ₀ /
            ρ₀ ^ (1 / ((n : ℝ) + 1)) *
            (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (((n : ℝ) + 1) * min c₁ c₂ - 1) := by
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ univ ∧ z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have hz0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) Ω := (contDiffOn_pi.mp contDiffOn_id) 0
  have hz1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) Ω := (contDiffOn_pi.mp contDiffOn_id) 1
  have hz2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) Ω := (contDiffOn_pi.mp contDiffOn_id) 2
  have hv_smooth : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ decelV c₀ n (z 0)) Ω := by
    simp_rw [decelV_def]
    exact contDiffOn_const.mul (hz0.rpow_const_of_ne fun z hz ↦ hz.1.ne')
  have hvec : ContDiffOn ℝ 1
      (polarClosedLoopVec (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)) Ω := by
    refine contDiffOn_polarClosedLoopVec (fun z hz ↦ hz.1.ne') hv_smooth ?_
    have hsin : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.sin (z 2)) Ω :=
      Real.contDiff_sin.contDiffOn.comp hz2 (mapsTo_univ _ _)
    have hcos : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.cos (z 2)) Ω :=
      Real.contDiff_cos.contDiffOn.comp hz2 (mapsTo_univ _ _)
    simp_rw [decelOmega_def, dubinsOmega1_def]
    exact (hv_smooth.div hz0 fun z hz ↦ hz.1.ne').mul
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
      (fun z hz ↦ decelV_pos hc₀ n hz.1) (isCompact_Icc.prod isCompact_Icc) hK_sub
      (decelHorizon_pos hρ₀ hc₀ δ₀ γ₀ c₁ n) fun T' ρ' δ' γ' _ hsol' _ ↦ by
        obtain ⟨hT'_le, hγ', hδ', _, _⟩ := decel_ft_stabilize_apriori hc₀ hc hρ₀ hγ₀ hsol'
        exact ⟨hT'_le, fun t ht ↦ ⟨abs_le.mp (hδ' t ht), abs_le.mp (hγ' t ht).1⟩⟩
  obtain ⟨_, _, _, hratios, hbounds⟩ := decel_ft_stabilize_apriori hc₀ hc hρ₀ hγ₀ hsol
  have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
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
        ((hrpow_tend (hinv_pos.trans hc)).const_mul (backstepBoundM c₁)).mul_const (dubinsB δ₀ γ₀)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ dubinsB_nonneg (δ t) (γ t)) ?_
      hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).1
  obtain ⟨hδ_tend, hγ_tend⟩ :=
    tendsto_delta_gamma_zero_of_tendsto_dubinsB hT_pos (fun t ht ↦ (hmem t ht).2) hB_tend
  have hω_tend : Tendsto (fun t ↦ decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    let Cω : ℝ := c₀ * decelConstA c₁ c₂ * dubinsB δ₀ γ₀ / ρ₀ ^ (1 / ((n : ℝ) + 1))
    have hupper : Tendsto (fun t ↦ Cω * (ρ t / ρ₀) ^ (min c₁ c₂ - 1 / ((n : ℝ) + 1)))
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero] using (hrpow_tend (sub_pos.mpr hc)).const_mul Cω
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).2
  have hv_tend : 0 < n → Tendsto (fun t ↦ decelV c₀ n (ρ t)) (𝓝[<] T) (𝓝 0) := by
    intro hn
    have hexp_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) :=
      div_pos (Nat.cast_pos.mpr hn) (by positivity)
    have hrpow_ρ : Tendsto (fun t ↦ ρ t ^ ((n : ℝ) / ((n : ℝ) + 1))) (𝓝[<] T) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
        ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).comp htend_ρ
    have hmul : Tendsto (fun t ↦ c₀ * ρ t ^ ((n : ℝ) / ((n : ℝ) + 1))) (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero] using hrpow_ρ.const_mul c₀
    exact hmul.congr fun t ↦ (decelV_def c₀ n (ρ t)).symm
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, fun t ht ↦ (hmem t ht).2,
    htend_ρ, hδ_tend, hγ_tend, hω_tend, hv_tend, hρT, hδT, hγT,
    fun T' ρ' δ' γ' hT' hsol' hγ' ↦
      hmax T' ρ' δ' γ' hT' hsol' (fun t ht ↦ ⟨mem_univ _, hγ' t ht⟩),
    hbounds⟩

/-- **Existential steering-constant form of decelerating deadbeat parking**: for any `0 < c₀`,
`n : ℕ`, and `1 / (n + 1) < min c₁ c₂`, there exists `a > 0` (independent of the initial state) such
that for all `ρ₀ > 0`, `δ₀ ∈ ℝ`, and `γ₀ ∈ (-π / 2, π / 2)`, a unique maximal deadbeat parking
trajectory exists under `Papers.arxiv_2509_25571.decelV` and
`Papers.arxiv_2509_25571.decelOmega` and satisfies all four polynomial-decay
bounds on `[0, min t₁ T)`. -/
theorem decel_ft_stabilize_exists_a {c₀ c₁ c₂ : ℝ} {n : ℕ}
    (hc₀ : 0 < c₀) (hc : 1 / ((n : ℝ) + 1) < min c₁ c₂) :
    ∃ a > 0, ∀ ρ₀ > 0, ∀ (δ₀ : ℝ), ∀ γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
        0 < T ∧ T ≤ decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n ∧
        IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)
          ρ₀ δ₀ γ₀ T ρ δ γ ∧
        (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
        Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
        Tendsto (fun t ↦ decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
        (0 < n → Tendsto (fun t ↦ decelV c₀ n (ρ t)) (𝓝[<] T) (𝓝 0)) ∧
        ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
        (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
          IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV c₀ n r) (decelOmega c₀ c₁ c₂ n)
            ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
          (∀ t ∈ Ico 0 T', γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
          T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
        ∀ t ∈ Ico 0 (min (decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) T),
          ρ t ≤ ρ₀ * (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (n + 1) ∧
          dubinsB (δ t) (γ t) ≤
            backstepBoundM c₁ * dubinsB δ₀ γ₀ *
              (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (((n : ℝ) + 1) * min c₁ c₂) ∧
          decelV c₀ n (ρ t) ≤
            c₀ * ρ₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) *
              (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ n ∧
          |decelOmega c₀ c₁ c₂ n (ρ t) (δ t) (γ t)| ≤
            c₀ * a * backstepBoundM c₁ * dubinsB δ₀ γ₀ /
              ρ₀ ^ (1 / ((n : ℝ) + 1)) *
              (1 - t / decelHorizon ρ₀ δ₀ γ₀ c₀ c₁ n) ^ (((n : ℝ) + 1) * min c₁ c₂ - 1) := by
  have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  exact ⟨decelConstA c₁ c₂, decelConstA_pos hc₁ hc₂,
    fun _ hρ₀ δ₀ _ hγ₀ ↦ decel_ft_stabilize hc₀ hc hρ₀ δ₀ hγ₀⟩

/-- Concrete intended-domain witness for `Papers.arxiv_2509_25571.decel_ft_stabilize` at
`(c₀, c₁, c₂, n, ρ₀, δ₀, γ₀) = (1 / 2, 6 / 5, 6 / 5, 2, 1, -π / 2, -π / 3)`. -/
theorem decel_ft_stabilize_witness :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ T ≤ decelHorizon 1 (-(Real.pi / 2)) (-(Real.pi / 3)) (1 / 2) (6 / 5) 2 ∧
      IsClosedLoopPolarSolOn (fun r _ _ ↦ decelV (1 / 2) 2 r)
        (decelOmega (1 / 2) (6 / 5) (6 / 5) 2)
        1 (-(Real.pi / 2)) (-(Real.pi / 3)) T ρ δ γ ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ decelOmega (1 / 2) (6 / 5) (6 / 5) 2 (ρ t) (δ t) (γ t))
        (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ decelV (1 / 2) 2 (ρ t)) (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 := by
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, _, hρ, hδ, hγ, hω, hv, hρT, hδT, hγT, _, _⟩ :=
    decel_ft_stabilize (c₀ := 1 / 2) (c₁ := 6 / 5) (c₂ := 6 / 5) (n := 2) (ρ₀ := 1)
      (γ₀ := -(Real.pi / 3)) (by norm_num) (by norm_num) (by norm_num) (-(Real.pi / 2))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hρ, hδ, hγ, hω, hv Nat.zero_lt_two, hρT, hδT, hγT⟩

end DecelStabilization

end Papers.arxiv_2509_25571
