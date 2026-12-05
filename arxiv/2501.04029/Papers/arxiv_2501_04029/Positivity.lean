module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marlies Pirner, "A consistent non-linear
   Fokker-Planck model for a gas mixture of polyatomic molecules", arXiv:2501.04029 (v1),
   https://arxiv.org/abs/2501.04029v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04029.Conservation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positivity of Internal Energies in the Polyatomic Fokker–Planck Mixture Model

Formalization of Section 4 of Marlies Pirner,
*"A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic molecules"*,
`arXiv:2501.04029v1` (2024), proved under standard Lean axioms.

## Main declarations

* Macroscopic internal-energy positivity from positive kinetic distributions:
  `d_mul_transTemp_add_l_mul_rotTemp_pos`, `speciesInternalEnergy_pos`, and
  `internalEnergy_pos_of_temps`.
* Positivity preservation of the individual partial temperatures `Λ_k(t)` and `Θ_k(t)` along the
  space-homogeneous temperature-relaxation ODEs: `ode_relaxation_pos`,
  `partialTemps_pos_along_ode`, and `partialTemps_pos_of_coupled_balance`.
* Positivity and sharpness of the inter-species internal energies and equal-temperature closures:
  `interEnergy12_pos`, `interTemp12_pos`, `interEnergy21_pos`, `interTemp21_pos`,
  `positivity_internal_energies`, `detpar_total_energy_conservation_of_pos`, and
  `positivity_params_iff_forall_energies_vel`.
* Parameter upper-bound equivalence: `nonneg_gamma_upper_bound_iff`.

## Source correspondence and errata

* Section 4 (`\label{sec4}`, Theorem `\label{gamma}` and Remark `\label{gammapos}`):
  * Individual partial temperatures vs. combined internal energy: at a fixed time, `f_k > 0`
    directly implies positivity of the kinetic moment temperatures `T_k^t` (`transTemp_pos`) and
    `T_k^r` (`rotTemp_pos` when `l_k > 0`), and hence via `\eqref{internal}` positivity of the
    combined species internal energy `d Λ_k + l_k Θ_k` and equilibrium temperature `T_k`
    (`speciesInternalEnergy_pos`). Because `\eqref{internal}` imposes a single linear relation on
    `(Λ_k, Θ_k)`, individual positivity of `Λ_k(t)` and `Θ_k(t)` is propagated in time from
    positive initial values `Λ_k(0), Θ_k(0) > 0` by the space-homogeneous relaxation equations
    induced by `\eqref{kin_Temp}` (`ode_relaxation_pos`, `partialTemps_pos_along_ode`,
    `partialTemps_pos_of_coupled_balance`).
  * Convex-combination parameter range in Theorem `\label{gamma}`: positivity of
    `d Λ₁₂ + l₁ Θ₁₂` (`\eqref{contemp}`) and `d Λ₂₁ + l₂ Θ₂₁` (`\eqref{temp}`) additionally
    requires the convex-combination condition `0 ≤ α ≤ 1` alongside `0 ≤ γ ≤ m₁ (1 - δ)`
    (`interEnergy12_pos`, `interEnergy21_pos`, `positivity_internal_energies`, and necessity in
    `positivity_params_iff_forall_energies_vel`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Macroscopic internal-energy positivity from strictly positive distributions -/

section SpeciesInternalEnergy

/-- For a strictly positive regular distribution `f_k` on `PhaseSpace d l_k` with `0 < d` and
`0 < m_k`, the combined moment internal energy `d T_k^t + l_k T_k^r` is strictly positive. -/
theorem d_mul_transTemp_add_l_mul_rotTemp_pos {d l_k : ℕ} {m_k : ℝ} {f_k : PhaseSpace d l_k → ℝ}
    (hd : 0 < d) (hm_k : 0 < m_k) (hf_pos : ∀ z, 0 < f_k z)
    (hf_vel : IsVelFPRegular f_k) (hf_eta : IsEtaFPRegular f_k) :
    0 < (d : ℝ) * transTemp m_k f_k + (l_k : ℝ) * rotTemp m_k f_k := by
  have hTt : 0 < transTemp m_k f_k := transTemp_pos hd hm_k hf_pos hf_vel
  have hlTr : 0 ≤ (l_k : ℝ) * rotTemp m_k f_k := by
    rcases eq_or_ne l_k 0 with rfl | hl
    · simp
    · exact mul_nonneg (Nat.cast_nonneg l_k)
        (rotTemp_pos (Nat.pos_of_ne_zero hl) hm_k hf_pos hf_eta).le
  exact add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hd) hTt) hlTr

/-- If `f_k > 0` satisfies the Fokker–Planck regularity conditions and the internal-energy balance
relation `(d / 2) n_k Λ_k = (d / 2) n_k T_k^t + (l_k / 2) n_k T_k^r - (l_k / 2) n_k Θ_k`, then
both the combined internal energy `d Λ_k + l_k Θ_k` and the equilibrium temperature
`totalTemp d l_k Λ_k Θ_k` are strictly positive. -/
theorem speciesInternalEnergy_pos {d l_k : ℕ} {m_k Λ_k Θ_k : ℝ} {f_k : PhaseSpace d l_k → ℝ}
    (hd : 0 < d) (hm_k : 0 < m_k) (hf_pos : ∀ z, 0 < f_k z)
    (hf_vel : IsVelFPRegular f_k) (hf_eta : IsEtaFPRegular f_k)
    (hbal : ((d : ℝ) / 2) * numberDensity f_k * Λ_k =
      ((d : ℝ) / 2) * numberDensity f_k * transTemp m_k f_k +
        ((l_k : ℝ) / 2) * numberDensity f_k * rotTemp m_k f_k -
        ((l_k : ℝ) / 2) * numberDensity f_k * Θ_k) :
    0 < (d : ℝ) * Λ_k + (l_k : ℝ) * Θ_k ∧ 0 < totalTemp d l_k Λ_k Θ_k := by
  have hf_int : Integrable f_k := by simpa using hf_vel.integrable_mul 0 0 (by decide) (by decide)
  have hn_pos : 0 < numberDensity f_k := numberDensity_pos hf_pos hf_int
  have hE_eq : (d : ℝ) * Λ_k + (l_k : ℝ) * Θ_k =
      (d : ℝ) * transTemp m_k f_k + (l_k : ℝ) * rotTemp m_k f_k :=
    (internalEnergyBalance_iff hn_pos.ne').mp hbal
  have hE_pos : 0 < (d : ℝ) * Λ_k + (l_k : ℝ) * Θ_k := by
    rw [hE_eq]
    exact d_mul_transTemp_add_l_mul_rotTemp_pos hd hm_k hf_pos hf_vel hf_eta
  have hT_pos : 0 < totalTemp d l_k Λ_k Θ_k := by
    rw [totalTemp_apply]
    exact div_pos hE_pos (by exact_mod_cast (by omega : 0 < d + l_k))
  exact ⟨hE_pos, hT_pos⟩

/-- Combined internal energy `d Λ_k + l_k Θ_k` is strictly positive whenever `0 < d`, `0 < Λ_k`,
and either `l_k = 0` or `0 < Θ_k`. -/
theorem internalEnergy_pos_of_temps {d l_k : ℕ} {Λ_k Θ_k : ℝ} (hd : 0 < d) (hΛ_k : 0 < Λ_k)
    (hΘ_k : l_k = 0 ∨ 0 < Θ_k) :
    0 < (d : ℝ) * Λ_k + (l_k : ℝ) * Θ_k := by
  have hdl : 0 < d + l_k := by omega
  rw [← d_add_l_mul_totalTemp hdl Λ_k Θ_k]
  exact mul_pos (by exact_mod_cast hdl) (totalTemp_pos_of_vel hd hΛ_k hΘ_k)

end SpeciesInternalEnergy

/-! ### 2. ODE positivity preservation for individual partial temperatures -/

section RelaxationODE

/-- General linear-relaxation positivity preservation: if `y` satisfies
`y'(s) = a (T_self(s) - y(s)) + b (T_inter(s) - y(s))` on `[0, t]` with nonnegative relaxation
rates `a, b ≥ 0`, nonnegative target temperatures `T_self(s), T_inter(s) ≥ 0`, and strictly
positive initial datum `y(0) > 0`, then `y(t) > 0`. -/
theorem ode_relaxation_pos {y T_self T_inter : ℝ → ℝ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hy0 : 0 < y 0)
    (hode : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt y (a * (T_self s - y s) + b * (T_inter s - y s)) s)
    (hT : ∀ s ∈ Set.Icc 0 t, 0 ≤ T_self s ∧ 0 ≤ T_inter s) :
    0 < y t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp ((a + b) * s) * y s
  have hg_deriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt g (Real.exp ((a + b) * s) * (a * T_self s + b * T_inter s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp ((a + b) * r))
        (Real.exp ((a + b) * s) * (a + b)) s :=
      (((hasDerivAt_id s).const_mul (a + b)).congr_deriv (mul_one _)).exp
    exact (hexp.mul (hode s hs)).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) :=
    fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ s ∈ interior (Set.Icc 0 t), 0 ≤ deriv g s := by
    intro s hs
    have hs' : s ∈ Set.Icc 0 t := interior_subset hs
    rw [(hg_deriv s hs').deriv]
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (mul_nonneg ha (hT s hs').1) (mul_nonneg hb (hT s hs').2))
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont hg_diff hg_nonneg
  have hle : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = y 0 := by simp [g]
  rw [hg0] at hle
  exact (mul_pos_iff_of_pos_left (Real.exp_pos ((a + b) * t))).mp (hy0.trans_le hle)

/-- Strict positivity preservation of both partial temperatures `Θ_k(t)` and `Λ_k(t)` along the
space-homogeneous temperature-relaxation ODEs with rates `2 (c_kk n_k / Z_r) ((d + l_k) / d)` and
`2 c_kj n_j`, driven by nonnegative equilibrium temperatures `T_k(s), T_kj(s) ≥ 0` from positive
initial temperatures `Θ_k(0), Λ_k(0) > 0`. -/
theorem partialTemps_pos_along_ode {d l_k : ℕ} (hd : 0 < d)
    {c_kk c_kj Z_r n_k n_j t : ℝ} (hc_kk : 0 ≤ c_kk) (hc_kj : 0 ≤ c_kj)
    (hZ_r : 0 < Z_r) (hn_k : 0 ≤ n_k) (hn_j : 0 ≤ n_j) (ht : 0 ≤ t)
    {Θ_k Λ_k T_k T_kj : ℝ → ℝ} (hΘ0 : 0 < Θ_k 0) (hΛ0 : 0 < Λ_k 0)
    (hΘ_ode : ∀ s ∈ Set.Icc 0 t, HasDerivAt Θ_k
      (2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l_k : ℝ)) / (d : ℝ))) * (T_k s - Θ_k s) +
        2 * (c_kj * n_j) * (T_kj s - Θ_k s)) s)
    (hΛ_ode : ∀ s ∈ Set.Icc 0 t, HasDerivAt Λ_k
      (2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l_k : ℝ)) / (d : ℝ))) * (T_k s - Λ_k s) +
        2 * (c_kj * n_j) * (T_kj s - Λ_k s)) s)
    (hT : ∀ s ∈ Set.Icc 0 t, 0 ≤ T_k s ∧ 0 ≤ T_kj s) :
    0 < Θ_k t ∧ 0 < Λ_k t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdl_pos : (0 : ℝ) < (d : ℝ) + (l_k : ℝ) :=
    add_pos_of_pos_of_nonneg hd_pos (Nat.cast_nonneg l_k)
  have ha : 0 ≤ 2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l_k : ℝ)) / (d : ℝ))) :=
    mul_nonneg zero_le_two
      (mul_nonneg (div_nonneg (mul_nonneg hc_kk hn_k) hZ_r.le) (div_pos hdl_pos hd_pos).le)
  have hb : 0 ≤ 2 * (c_kj * n_j) := mul_nonneg zero_le_two (mul_nonneg hc_kj hn_j)
  exact ⟨ode_relaxation_pos ha hb ht hΘ0 hΘ_ode hT, ode_relaxation_pos ha hb ht hΛ0 hΛ_ode hT⟩

/-- Coupled internal-energy and rotational-relaxation positivity: if `Θ_k` satisfies the
space-homogeneous rotational relaxation ODE
`Θ_k'(s) = 2 (c_kk n_k / Z_r) (Λ_k(s) - Θ_k(s)) + 2 c_kj n_j (T_kj(s) - Θ_k(s))` and the combined
internal energy `E_k(s) = d Λ_k(s) + l_k Θ_k(s)` satisfies the inter-species thermal exchange ODE
`E_k'(s) = 2 c_kj n_j ((d + l_k) T_kj(s) - E_k(s))`, then both `Θ_k` and `Λ_k` satisfy the linear
relaxation system toward `totalTemp d l_k (Λ_k(s)) (Θ_k(s))` and `T_kj(s)`, remaining strictly
positive for all `t ≥ 0` whenever `Θ_k(0), Λ_k(0) > 0` and the target temperatures are
nonnegative. -/
theorem partialTemps_pos_of_coupled_balance {d l_k : ℕ} (hd : 0 < d)
    {c_kk c_kj Z_r n_k n_j t : ℝ} (hc_kk : 0 ≤ c_kk) (hc_kj : 0 ≤ c_kj)
    (hZ_r : 0 < Z_r) (hn_k : 0 ≤ n_k) (hn_j : 0 ≤ n_j) (ht : 0 ≤ t)
    {Θ_k Λ_k T_kj : ℝ → ℝ} (hΘ0 : 0 < Θ_k 0) (hΛ0 : 0 < Λ_k 0)
    (hΘ_relax : ∀ s ∈ Set.Icc 0 t, HasDerivAt Θ_k
      (2 * (c_kk * n_k / Z_r) * (Λ_k s - Θ_k s) + 2 * (c_kj * n_j) * (T_kj s - Θ_k s)) s)
    (hE_ode : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (fun r ↦ (d : ℝ) * Λ_k r + (l_k : ℝ) * Θ_k r)
        (2 * (c_kj * n_j) * (((d : ℝ) + (l_k : ℝ)) * T_kj s -
          ((d : ℝ) * Λ_k s + (l_k : ℝ) * Θ_k s))) s)
    (hT : ∀ s ∈ Set.Icc 0 t, 0 ≤ totalTemp d l_k (Λ_k s) (Θ_k s) ∧ 0 ≤ T_kj s) :
    0 < Θ_k t ∧ 0 < Λ_k t := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hden0 : (d : ℝ) + (l_k : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l_k).ne'
  refine partialTemps_pos_along_ode (l_k := l_k) hd hc_kk hc_kj hZ_r hn_k hn_j ht hΘ0 hΛ0
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) hT
  · refine (hΘ_relax s hs).congr_deriv ?_
    rw [← d_add_l_div_d_mul_totalTemp_sub (l := l_k) hd (Λ_k s) (Θ_k s)]
    ring
  · have hsub : HasDerivAt (fun r ↦ (d : ℝ) * Λ_k r)
        (2 * (c_kj * n_j) * (((d : ℝ) + (l_k : ℝ)) * T_kj s -
          ((d : ℝ) * Λ_k s + (l_k : ℝ) * Θ_k s)) -
          (l_k : ℝ) * (2 * (c_kk * n_k / Z_r) * (Λ_k s - Θ_k s) +
            2 * (c_kj * n_j) * (T_kj s - Θ_k s))) s := by
      have h1 := (hE_ode s hs).sub ((hΘ_relax s hs).const_mul (l_k : ℝ))
      have hfun : ((fun r ↦ (d : ℝ) * Λ_k r + (l_k : ℝ) * Θ_k r) -
          fun r ↦ (l_k : ℝ) * Θ_k r) = fun r ↦ (d : ℝ) * Λ_k r :=
        funext fun r ↦ add_sub_cancel_right ((d : ℝ) * Λ_k r) ((l_k : ℝ) * Θ_k r)
      rwa [hfun] at h1
    have hmul : HasDerivAt Λ_k
        ((d : ℝ)⁻¹ * (2 * (c_kj * n_j) * (((d : ℝ) + (l_k : ℝ)) * T_kj s -
          ((d : ℝ) * Λ_k s + (l_k : ℝ) * Θ_k s)) -
          (l_k : ℝ) * (2 * (c_kk * n_k / Z_r) * (Λ_k s - Θ_k s) +
            2 * (c_kj * n_j) * (T_kj s - Θ_k s)))) s := by
      have h1 := hsub.const_mul (d : ℝ)⁻¹
      have hfun : (fun r ↦ (d : ℝ)⁻¹ * ((d : ℝ) * Λ_k r)) = Λ_k :=
        funext fun r ↦ inv_mul_cancel_left₀ hd0 (Λ_k r)
      rwa [hfun] at h1
    refine hmul.congr_deriv ?_
    rw [totalTemp_apply]
    field_simp [hd0, hden0]
    ring

end RelaxationODE

/-! ### 3. Positivity and sharpness of inter-species internal energies and temperatures -/

section InterSpeciesPositivity

private lemma convex_comb_pos {w E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    0 < w * E₁ + (1 - w) * E₂ := by
  rcases eq_or_lt_of_le hw₀ with rfl | hw_pos
  · simpa using hE₂
  · exact add_pos_of_pos_of_nonneg (mul_pos hw_pos hE₁)
      (mul_nonneg (sub_nonneg.mpr hw₁) hE₂.le)

/-- Strict positivity of `interEnergy12 α γ E₁ E₂ u₁ u₂` when `0 < E₁`, `0 < E₂`, `0 ≤ α ≤ 1`,
and `0 ≤ γ`. -/
theorem interEnergy12_pos {d : ℕ} {α γ E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    0 < interEnergy12 α γ E₁ E₂ u₁ u₂ := by
  rw [interEnergy12_apply]
  exact add_pos_of_pos_of_nonneg (convex_comb_pos hE₁ hE₂ hα₀ hα₁)
    (mul_nonneg hγ₀ (sq_nonneg _))

/-- Strict positivity of the equal-temperature parameter `interTemp12 d l₁ α γ E₁ E₂ u₁ u₂` when
`0 < d + l₁`, `0 < E₁`, `0 < E₂`, `0 ≤ α ≤ 1`, and `0 ≤ γ`. -/
theorem interTemp12_pos {d l₁ : ℕ} (hdl₁ : 0 < d + l₁) {α γ E₁ E₂ : ℝ} (hE₁ : 0 < E₁)
    (hE₂ : 0 < E₂) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    0 < interTemp12 d l₁ α γ E₁ E₂ u₁ u₂ := by
  rw [interTemp12_apply]
  exact div_pos (interEnergy12_pos hE₁ hE₂ hα₀ hα₁ hγ₀ u₁ u₂) (by exact_mod_cast hdl₁)

/-- Strict positivity of `interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂` when `0 < E₁`, `0 < E₂`,
`0 < ε ≤ 1`, `0 ≤ α ≤ 1`, and `γ ≤ m₁ * (1 - δ)`. -/
theorem interEnergy21_pos {d : ℕ} {m₁ ε δ α γ E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ : γ ≤ m₁ * (1 - δ))
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    0 < interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂ := by
  have hw₀ : 0 ≤ ε * (1 - α) := mul_nonneg hε₀.le (sub_nonneg.mpr hα₁)
  have hw₁ : ε * (1 - α) ≤ 1 := by nlinarith
  have hconv : 0 < (1 - ε * (1 - α)) * E₂ + ε * (1 - α) * E₁ := by
    rw [add_comm]
    exact convex_comb_pos hE₁ hE₂ hw₀ hw₁
  have hvel : 0 ≤ (ε * m₁ * (1 - δ) - ε * γ) * ‖u₁ - u₂‖ ^ 2 := by
    rw [show ε * m₁ * (1 - δ) - ε * γ = ε * (m₁ * (1 - δ) - γ) by ring]
    exact mul_nonneg (mul_nonneg hε₀.le (sub_nonneg.mpr hγ)) (sq_nonneg _)
  rw [interEnergy21_apply, add_assoc]
  exact add_pos_of_nonneg_of_pos hvel hconv

/-- Strict positivity of the equal-temperature parameter `interTemp21 d l₂ m₁ ε δ α γ E₁ E₂ u₁ u₂`
when `0 < d + l₂`, `0 < E₁`, `0 < E₂`, `0 < ε ≤ 1`, `0 ≤ α ≤ 1`, and `γ ≤ m₁ * (1 - δ)`. -/
theorem interTemp21_pos {d l₂ : ℕ} (hdl₂ : 0 < d + l₂) {m₁ ε δ α γ E₁ E₂ : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hγ : γ ≤ m₁ * (1 - δ)) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    0 < interTemp21 d l₂ m₁ ε δ α γ E₁ E₂ u₁ u₂ := by
  rw [interTemp21_apply]
  exact div_pos (interEnergy21_pos hE₁ hE₂ hε₀ hε₁ hα₀ hα₁ hγ u₁ u₂) (by exact_mod_cast hdl₂)

/-- Simultaneous strict positivity of the species moment temperatures, combined species internal
energies `d Λ₁ + l₁ Θ₁` and `d Λ₂ + l₂ Θ₂`, inter-species internal energies `interEnergy12` and
`interEnergy21`, and equal-temperature mixture parameters `interTemp12` and `interTemp21` for
strictly positive regular distributions `f₁, f₂ > 0` satisfying internal-energy balance with
`0 < ε ≤ 1`, `0 ≤ α ≤ 1`, and `0 ≤ γ ≤ m₁ * (1 - δ)`. -/
theorem positivity_internal_energies {d l₁ l₂ : ℕ} (hd : 0 < d)
    {m₁ m₂ ε δ α γ Λ₁ Θ₁ Λ₂ Θ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁_pos : ∀ z, 0 < f₁ z) (hf₂_pos : ∀ z, 0 < f₂ z)
    (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂)
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂) :
    0 < transTemp m₁ f₁ ∧
      0 < transTemp m₂ f₂ ∧
      (l₁ = 0 ∨ 0 < rotTemp m₁ f₁) ∧
      (l₂ = 0 ∨ 0 < rotTemp m₂ f₂) ∧
      0 < (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ ∧
      0 < (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂ ∧
      0 < interEnergy12 α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂) ∧
      0 < interEnergy21 m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
        ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂) ∧
      0 < interTemp12 d l₁ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂) ∧
      0 < interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
        ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂) := by
  have hE₁ := (speciesInternalEnergy_pos hd hm₁ hf₁_pos hf₁v hf₁η hbal₁).1
  have hE₂ := (speciesInternalEnergy_pos hd hm₂ hf₂_pos hf₂v hf₂η hbal₂).1
  have hrot₁ : l₁ = 0 ∨ 0 < rotTemp m₁ f₁ := by
    rcases eq_or_ne l₁ 0 with rfl | hl₁
    · exact Or.inl rfl
    · exact Or.inr (rotTemp_pos (Nat.pos_of_ne_zero hl₁) hm₁ hf₁_pos hf₁η)
  have hrot₂ : l₂ = 0 ∨ 0 < rotTemp m₂ f₂ := by
    rcases eq_or_ne l₂ 0 with rfl | hl₂
    · exact Or.inl rfl
    · exact Or.inr (rotTemp_pos (Nat.pos_of_ne_zero hl₂) hm₂ hf₂_pos hf₂η)
  refine ⟨transTemp_pos hd hm₁ hf₁_pos hf₁v, transTemp_pos hd hm₂ hf₂_pos hf₂v,
    hrot₁, hrot₂, hE₁, hE₂,
    interEnergy12_pos hE₁ hE₂ hα₀ hα₁ hγ₀ (meanVelocity f₁) (meanVelocity f₂),
    interEnergy21_pos hE₁ hE₂ hε₀ hε₁ hα₀ hα₁ hγ₁ (meanVelocity f₁) (meanVelocity f₂),
    interTemp12_pos (by omega) hE₁ hE₂ hα₀ hα₁ hγ₀ (meanVelocity f₁) (meanVelocity f₂),
    interTemp21_pos (by omega) hE₁ hE₂ hε₀ hε₁ hα₀ hα₁ hγ₁ (meanVelocity f₁) (meanVelocity f₂)⟩

/-- Equal-temperature total energy conservation for strictly positive distributions `f₁, f₂ > 0`,
discharging the mixture-temperature positivity hypotheses via `positivity_internal_energies`. -/
theorem detpar_total_energy_conservation_of_pos {d l₁ l₂ : ℕ} (hd : 0 < d)
    {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ} (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ m₁ * (1 - δ))
    {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)} {Λ₁ Θ₁ Λ₂ Θ₂ n₁₂ n₂₁ : ℝ}
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁_pos : ∀ z, 0 < f₁ z) (hf₂_pos : ∀ z, 0 < f₂ z)
    (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂)
    (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂) :
    energyFlux12 c₁₂ m₁ u₁₂
        (interTemp12 d l₁ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
          (meanVelocity f₁) (meanVelocity f₂))
        (interTemp12 d l₁ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
          (meanVelocity f₁) (meanVelocity f₂)) n₁₂ f₁ f₂ +
      energyFlux21 c₂₁ m₂ u₂₁
        (interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
          ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂))
        (interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
          ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂)) n₂₁ f₁ f₂ = 0 := by
  have hpos := positivity_internal_energies hd hm₁ hm₂ hε₀ hε₁ hα₀ hα₁ hγ₀ hγ₁
    hf₁_pos hf₂_pos hf₁v hf₁η hf₂v hf₂η hbal₁ hbal₂
  have hn₁ : numberDensity f₁ ≠ 0 :=
    (numberDensity_pos hf₁_pos
      (by simpa using hf₁v.integrable_mul 0 0 (by decide) (by decide))).ne'
  have hn₂ : numberDensity f₂ ≠ 0 :=
    (numberDensity_pos hf₂_pos
      (by simpa using hf₂v.integrable_mul 0 0 (by decide) (by decide))).ne'
  exact detpar_total_energy_conservation (by omega) (by omega) hc hm₁ hm₂
    hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hη₁ hη₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁ hbal₁ hbal₂
    hpos.2.2.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.2.2

private lemma nonneg_of_forall_one_add_mul_norm_sq_pos {d : ℕ} (hd : 0 < d) {c : ℝ}
    (h : ∀ u₁ : EuclideanSpace ℝ (Fin d), 0 < 1 + c * ‖u₁ - 0‖ ^ 2) : 0 ≤ c := by
  by_contra! hc
  let R : ℝ := 1 - c⁻¹
  have ht_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc
  have hR_gt_one : 1 < R := by dsimp [R]; linarith
  have hR_sq : R ≤ R ^ 2 := by nlinarith
  let u₁ : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hu₁ : ‖u₁ - 0‖ ^ 2 = R ^ 2 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hR_gt_one)]; simp
  have hpos := h u₁
  rw [hu₁] at hpos
  have hmul : c * R ^ 2 ≤ c * R := mul_le_mul_of_nonpos_left hR_sq hc.le
  have hcR : c * R = c - 1 := by dsimp [R]; rw [mul_sub, mul_one, mul_inv_cancel₀ hc.ne]
  linarith

/-- Exact sharpness of the parameter bounds `0 ≤ α ≤ 1` and `0 ≤ γ ≤ m₁ * (1 - δ)`: for `0 < d`
and `0 < ε ≤ 1`, both inter-species internal energies `interEnergy12` and `interEnergy21` are
strictly positive across all positive species internal energies `E₁, E₂ > 0` and mean velocities
`u₁, u₂ ∈ ℝ^d` if and only if `0 ≤ α`, `α ≤ 1`, `0 ≤ γ`, and `γ ≤ m₁ * (1 - δ)`. -/
theorem positivity_params_iff_forall_energies_vel {d : ℕ} (hd : 0 < d)
    {m₁ ε δ α γ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (∀ (E₁ E₂ : ℝ), 0 < E₁ → 0 < E₂ → ∀ u₁ u₂ : EuclideanSpace ℝ (Fin d),
        0 < interEnergy12 α γ E₁ E₂ u₁ u₂ ∧ 0 < interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂) ↔
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ m₁ * (1 - δ) := by
  constructor
  · intro H
    have hα₀ : 0 ≤ α := by
      by_contra! hα
      have h1mα : 0 < 1 - α := by linarith
      have hE₂ : 0 < (-α) / (2 * (1 - α)) :=
        div_pos (neg_pos.mpr hα) (mul_pos zero_lt_two h1mα)
      have h12 := (H 1 ((-α) / (2 * (1 - α))) zero_lt_one hE₂ 0 0).1
      rw [interEnergy12_apply, sub_self, norm_zero] at h12
      have hval : α * 1 + (1 - α) * ((-α) / (2 * (1 - α))) + γ * 0 ^ 2 = α / 2 := by
        field_simp [h1mα.ne']; ring
      linarith
    have hα₁ : α ≤ 1 := by
      by_contra! hα
      have hα_pos : 0 < α := by linarith
      have hE₁ : 0 < (α - 1) / (2 * α) :=
        div_pos (sub_pos.mpr hα) (mul_pos zero_lt_two hα_pos)
      have h12 := (H ((α - 1) / (2 * α)) 1 hE₁ zero_lt_one 0 0).1
      rw [interEnergy12_apply, sub_self, norm_zero] at h12
      have hval : α * ((α - 1) / (2 * α)) + (1 - α) * 1 + γ * 0 ^ 2 = (1 - α) / 2 := by
        field_simp [hα_pos.ne']; ring
      linarith
    have hγ₀ : 0 ≤ γ := nonneg_of_forall_one_add_mul_norm_sq_pos hd fun u₁ ↦ by
      have h12 := (H 1 1 zero_lt_one zero_lt_one u₁ 0).1
      rw [interEnergy12_apply] at h12; linarith
    have hγ₁ : γ ≤ m₁ * (1 - δ) := by
      have hc : 0 ≤ ε * (m₁ * (1 - δ) - γ) :=
        nonneg_of_forall_one_add_mul_norm_sq_pos hd fun u₁ ↦ by
          have h21 := (H 1 1 zero_lt_one zero_lt_one u₁ 0).2
          rw [interEnergy21_apply] at h21; linarith
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hε₀).mp hc)
    exact ⟨hα₀, hα₁, hγ₀, hγ₁⟩
  · rintro ⟨hα₀, hα₁, hγ₀, hγ₁⟩ E₁ E₂ hE₁ hE₂ u₁ u₂
    exact ⟨interEnergy12_pos hE₁ hE₂ hα₀ hα₁ hγ₀ u₁ u₂,
      interEnergy21_pos hE₁ hE₂ hε₀ hε₁ hα₀ hα₁ hγ₁ u₁ u₂⟩

end InterSpeciesPositivity

/-! ### 4. Nonnegativity of the upper bound on `γ` (`δ ≤ 1`) -/

section GammaUpperBound

/-- For `0 < m₁`, nonnegativity of the upper bound `m₁ * (1 - δ)` on `γ` (and existence of a
parameter `γ` satisfying `0 ≤ γ ≤ m₁ * (1 - δ)`) is equivalent to `δ ≤ 1`. -/
theorem nonneg_gamma_upper_bound_iff {m₁ δ : ℝ} (hm₁ : 0 < m₁) :
    (0 ≤ m₁ * (1 - δ) ↔ δ ≤ 1) ∧
      ((∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ m₁ * (1 - δ)) ↔ δ ≤ 1) := by
  have h1 : 0 ≤ m₁ * (1 - δ) ↔ δ ≤ 1 := by
    rw [mul_nonneg_iff_of_pos_left hm₁, sub_nonneg]
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨γ, hγ₀, hγ₁⟩
    exact h1.mp (hγ₀.trans hγ₁)
  · intro hδ
    exact ⟨0, le_rfl, h1.mpr hδ⟩

end GammaUpperBound

end Papers.arxiv_2501_04029

end
