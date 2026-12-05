module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nikitin, "On planar harmonic functions
   with identical Jacobians", arXiv:2509.08922, https://arxiv.org/abs/2509.08922. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08922.Defs
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Schwarzian Uniqueness, Möbius Disk Automorphisms, and Entire Harmonic Dilatations

This module establishes three analytic rigidity results used in the formalization of Ivan Nikitin,
*On planar harmonic functions with identical Jacobians* (`arXiv:2509.08922`):

* `Papers.arxiv_2509_08922.schwarzian_eqOn_iff_exists_mobius`: two holomorphic functions with
  nonvanishing derivatives on a connected open subset of `ℂ` have equal Schwarzian derivatives if
  and only if one is a Möbius transformation of the other.
* `Papers.arxiv_2509_08922.mobius_poincare_isometry_eq_discMobiusAut`: a Möbius transformation
  preserving the Poincaré metric of the open unit disk on a nonempty open subball is necessarily
  a disk automorphism `discMobiusAut γ z₀`.
* `Papers.arxiv_2509_08922.entire_sensePreserving_harmonic_const_dilatation`: every entire
  sense-preserving harmonic function on `ℂ` has constant dilatation of modulus strictly less than
  one.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_08922

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Private helpers for Schwarzian derivative uniqueness -/

/-- First derivative of a Möbius post-composition `z ↦ (a * f z + b) / (c * f z + d)`. -/
private lemma hasDerivAt_mobius_comp {f : ℂ → ℂ} {a b c d z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hden : c * f z + d ≠ 0) :
    HasDerivAt (fun w ↦ (a * f w + b) / (c * f w + d))
      ((a * d - b * c) * deriv f z / (c * f z + d) ^ 2) z := by
  have hnum : HasDerivAt (fun w ↦ a * f w + b) (a * deriv f z) z :=
    (hf.hasDerivAt.const_mul a).add_const b
  have hden' : HasDerivAt (fun w ↦ c * f w + d) (c * deriv f z) z :=
    (hf.hasDerivAt.const_mul c).add_const d
  convert hnum.div hden' hden using 1
  ring

/-- Second derivative of a Möbius post-composition at a point where `c * f z₀ + d = 1`. -/
private lemma iteratedDeriv_two_mobius_comp_of_den_eq_one {f : ℂ → ℂ} {a b c d z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hden : c * f z₀ + d = 1) :
    iteratedDeriv 2 (fun w ↦ (a * f w + b) / (c * f w + d)) z₀ =
      (a * d - b * c) * (iteratedDeriv 2 f z₀ - 2 * c * deriv f z₀ ^ 2) := by
  set u : ℂ → ℂ := fun w ↦ (a * f w + b) / (c * f w + d)
  have hcont : ContinuousAt (fun w ↦ c * f w + d) z₀ :=
    (continuousAt_const.mul hf.continuousAt).add continuousAt_const
  have hden_ev : ∀ᶠ w in 𝓝 z₀, c * f w + d ≠ 0 := by
    have h1 : (fun w ↦ c * f w + d) z₀ ≠ 0 := by simp [hden]
    exact hcont.eventually_ne h1
  have hf_ev : ∀ᶠ w in 𝓝 z₀, AnalyticAt ℂ f w := hf.eventually_analyticAt
  have hdu_ev : deriv u =ᶠ[𝓝 z₀]
      fun w ↦ (a * d - b * c) * (deriv f w / (c * f w + d) ^ 2) := by
    filter_upwards [hf_ev, hden_ev] with w hfw hdw
    rw [(hasDerivAt_mobius_comp hfw.differentiableAt hdw).deriv]
    ring
  have hdf : DifferentiableAt ℂ (deriv f) z₀ := hf.deriv.differentiableAt
  have hsq : HasDerivAt (fun w ↦ (c * f w + d) ^ 2)
      (2 * (c * f z₀ + d) * (c * deriv f z₀)) z₀ := by
    have hlin : HasDerivAt (fun w ↦ c * f w + d) (c * deriv f z₀) z₀ :=
      (hf.differentiableAt.hasDerivAt.const_mul c).add_const d
    simpa [mul_assoc, mul_left_comm, mul_comm] using hlin.fun_pow 2
  have hden_sq : (c * f z₀ + d) ^ 2 ≠ 0 := by simp [hden]
  have hquot : HasDerivAt (fun w ↦ deriv f w / (c * f w + d) ^ 2)
      ((deriv (deriv f) z₀ * (c * f z₀ + d) ^ 2 -
        deriv f z₀ * (2 * (c * f z₀ + d) * (c * deriv f z₀))) /
          ((c * f z₀ + d) ^ 2) ^ 2) z₀ :=
    hdf.hasDerivAt.div hsq hden_sq
  have hmul : HasDerivAt (fun w ↦ (a * d - b * c) * (deriv f w / (c * f w + d) ^ 2))
      ((a * d - b * c) * ((deriv (deriv f) z₀ * (c * f z₀ + d) ^ 2 -
        deriv f z₀ * (2 * (c * f z₀ + d) * (c * deriv f z₀))) /
          ((c * f z₀ + d) ^ 2) ^ 2)) z₀ :=
    hquot.const_mul (a * d - b * c)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdu_ev.deriv_eq, hmul.deriv, hden]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- If an analytic function `h` satisfies `h z₀ = 0` and the first-order ODE
`deriv h =ᶠ[𝓝 z₀] fun w ↦ (2 : ℂ)⁻¹ * (h w * s w)` with `s` analytic at `z₀`, then every
iterated derivative of `h` at `z₀` vanishes. -/
private lemma iteratedDeriv_eq_zero_of_riccati_diff {h s : ℂ → ℂ} {z₀ : ℂ}
    (hh : AnalyticAt ℂ h z₀) (hs : AnalyticAt ℂ s z₀)
    (hh0 : h z₀ = 0)
    (hode : deriv h =ᶠ[𝓝 z₀] fun w ↦ (2 : ℂ)⁻¹ * (h w * s w)) :
    ∀ n : ℕ, iteratedDeriv n h z₀ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa [iteratedDeriv_zero] using hh0
    | succ m =>
      have h1 : iteratedDeriv (m + 1) h z₀ = iteratedDeriv m (deriv h) z₀ := by
        rw [iteratedDeriv_succ']
      rw [h1, hode.iteratedDeriv_eq m]
      have hconst : iteratedDeriv m (fun w ↦ (2 : ℂ)⁻¹ * (h w * s w)) z₀ =
          (2 : ℂ)⁻¹ * iteratedDeriv m (h * s) z₀ :=
        iteratedDeriv_const_mul_field (2 : ℂ)⁻¹ (h * s)
      rw [hconst, iteratedDeriv_mul (hh.contDiffAt.of_le le_top) (hs.contDiffAt.of_le le_top)]
      have hsum : ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℂ) * iteratedDeriv i h z₀ * iteratedDeriv (m - i) s z₀ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him : i < m + 1 := Finset.mem_range.mp hi
        rw [ih i him, mul_zero, zero_mul]
      rw [hsum, mul_zero]

/-- An analytic function whose iterated derivatives all vanish at `z₀` is eventually zero
near `z₀`. -/
private lemma eventuallyEq_zero_of_forall_iteratedDeriv_eq_zero {h : ℂ → ℂ} {z₀ : ℂ}
    (hh : AnalyticAt ℂ h z₀) (hzero : ∀ n : ℕ, iteratedDeriv n h z₀ = 0) :
    h =ᶠ[𝓝 z₀] 0 := by
  have htop : analyticOrderAt h z₀ = ⊤ := by
    by_contra hne
    lift analyticOrderAt h z₀ to ℕ using hne with m hm
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt h z₀ :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh).mpr (fun i _ ↦ hzero i)
    rw [← hm] at hle
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)
  exact analyticOrderAt_eq_top.mp htop

/-- If two analytic functions `u, g` agree up to second order at `z₀`, have nonzero first
derivative at `z₀`, and have equal Schwarzian derivatives near `z₀`, then `u =ᶠ[𝓝 z₀] g`. -/
private lemma eventuallyEq_of_schwarzian_eventuallyEq {u g : ℂ → ℂ} {z₀ : ℂ}
    (hu : AnalyticAt ℂ u z₀) (hg : AnalyticAt ℂ g z₀)
    (hu0 : u z₀ = g z₀) (hu1 : deriv u z₀ = deriv g z₀)
    (hu2 : iteratedDeriv 2 u z₀ = iteratedDeriv 2 g z₀)
    (hdg0 : deriv g z₀ ≠ 0)
    (hS : ∀ᶠ w in 𝓝 z₀, TauCeti.schwarzian u w = TauCeti.schwarzian g w) :
    u =ᶠ[𝓝 z₀] g := by
  have hdu0 : deriv u z₀ ≠ 0 := by rw [hu1]; exact hdg0
  set p : ℂ → ℂ := logDeriv (deriv u)
  set q : ℂ → ℂ := logDeriv (deriv g)
  have hp : AnalyticAt ℂ p z₀ := by
    have : p = fun w ↦ deriv (deriv u) w / deriv u w := by
      ext w; exact logDeriv_apply (deriv u) w
    rw [this]
    exact hu.deriv.deriv.div hu.deriv hdu0
  have hq : AnalyticAt ℂ q z₀ := by
    have : q = fun w ↦ deriv (deriv g) w / deriv g w := by
      ext w; exact logDeriv_apply (deriv g) w
    rw [this]
    exact hg.deriv.deriv.div hg.deriv hdg0
  have hpq0 : (p - q) z₀ = 0 := by
    simp only [Pi.sub_apply, p, q, logDeriv_apply]
    have h2u : deriv (deriv u) z₀ = iteratedDeriv 2 u z₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h2g : deriv (deriv g) z₀ = iteratedDeriv 2 g z₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2u, h2g, hu1, hu2, sub_self]
  have hdu_ne : ∀ᶠ w in 𝓝 z₀, deriv u w ≠ 0 := hu.deriv.continuousAt.eventually_ne hdu0
  have hdg_ne : ∀ᶠ w in 𝓝 z₀, deriv g w ≠ 0 := hg.deriv.continuousAt.eventually_ne hdg0
  have hode : deriv (p - q) =ᶠ[𝓝 z₀] fun w ↦ (2 : ℂ)⁻¹ * ((p - q) w * (p + q) w) := by
    filter_upwards [hu.eventually_analyticAt, hg.eventually_analyticAt,
      hp.eventually_analyticAt, hq.eventually_analyticAt, hdu_ne, hdg_ne, hS] with
      w huw hgw hpw hqw hduw hdgw hSw
    have hSu := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub huw hduw
    have hSg := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hgw hdgw
    have heq : deriv p w - p w ^ 2 / 2 = deriv q w - q w ^ 2 / 2 := by
      rw [← hSu, ← hSg, hSw]
    have hsub : deriv (p - q) w = deriv p w - deriv q w :=
      deriv_sub hpw.differentiableAt hqw.differentiableAt
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hsub]
    linear_combination heq
  have hpq_zero : p - q =ᶠ[𝓝 z₀] 0 :=
    eventuallyEq_zero_of_forall_iteratedDeriv_eq_zero (hp.sub hq)
      (iteratedDeriv_eq_zero_of_riccati_diff (hp.sub hq) (hp.add hq) hpq0 hode)
  have hp_eq_q : p =ᶠ[𝓝 z₀] q := by
    filter_upwards [hpq_zero] with w hw
    exact sub_eq_zero.mp hw
  -- On a small ball around `z₀`, `deriv u / deriv g` has zero derivative, hence equals `1`.
  have hall : ∀ᶠ w in 𝓝 z₀,
      AnalyticAt ℂ u w ∧ AnalyticAt ℂ g w ∧ deriv u w ≠ 0 ∧ deriv g w ≠ 0 ∧ p w = q w :=
    hu.eventually_analyticAt.and <| hg.eventually_analyticAt.and <|
      hdu_ne.and <| hdg_ne.and hp_eq_q
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hquot_diff : DifferentiableOn ℂ (fun w ↦ deriv u w / deriv g w) (ball z₀ ε) := by
    intro w hw
    obtain ⟨huw, hgw, _, hdgw, _⟩ := hball w hw
    exact (huw.deriv.differentiableAt.div hgw.deriv.differentiableAt hdgw).differentiableWithinAt
  have hquot_deriv : EqOn (deriv (fun w ↦ deriv u w / deriv g w)) 0 (ball z₀ ε) := by
    intro w hw
    obtain ⟨huw, hgw, hduw, hdgw, hpqw⟩ := hball w hw
    rw [deriv_fun_div huw.deriv.differentiableAt hgw.deriv.differentiableAt hdgw, Pi.zero_apply]
    have hrel : deriv (deriv u) w * deriv g w = deriv u w * deriv (deriv g) w := by
      have hpqw' : deriv (deriv u) w / deriv u w = deriv (deriv g) w / deriv g w := by
        simpa [p, q, logDeriv_apply] using hpqw
      calc deriv (deriv u) w * deriv g w
          = (deriv (deriv u) w / deriv u w) * deriv u w * deriv g w := by
            rw [div_mul_cancel₀ _ hduw]
        _ = (deriv (deriv g) w / deriv g w) * deriv u w * deriv g w := by rw [hpqw']
        _ = deriv u w * ((deriv (deriv g) w / deriv g w) * deriv g w) := by ring
        _ = deriv u w * deriv (deriv g) w := by rw [div_mul_cancel₀ _ hdgw]
    rw [hrel, sub_self, zero_div]
  have hz₀_ball : z₀ ∈ ball z₀ ε := Metric.mem_ball_self hε
  have hdu_eq_dg : ∀ w ∈ ball z₀ ε, deriv u w = deriv g w := by
    intro w hw
    obtain ⟨_, _, _, hdgw, _⟩ := hball w hw
    have hc : deriv u w / deriv g w = deriv u z₀ / deriv g z₀ :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ε).isPreconnected
        hquot_diff hquot_deriv hw hz₀_ball
    rw [hu1, div_self hdg0] at hc
    exact (div_eq_one_iff_eq hdgw).mp hc
  have hdiff_sub : DifferentiableOn ℂ (fun w ↦ u w - g w) (ball z₀ ε) := by
    intro w hw
    obtain ⟨huw, hgw, _, _, _⟩ := hball w hw
    exact (huw.differentiableAt.sub hgw.differentiableAt).differentiableWithinAt
  have hderiv_sub : EqOn (deriv (fun w ↦ u w - g w)) 0 (ball z₀ ε) := by
    intro w hw
    obtain ⟨huw, hgw, _, _, _⟩ := hball w hw
    rw [Pi.zero_apply, deriv_fun_sub huw.differentiableAt hgw.differentiableAt, hdu_eq_dg w hw,
      sub_self]
  have hu_eq_g : ∀ w ∈ ball z₀ ε, u w = g w := by
    intro w hw
    have hc : u w - g w = u z₀ - g z₀ :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ε).isPreconnected
        hdiff_sub hderiv_sub hw hz₀_ball
    rw [hu0, sub_self] at hc
    exact sub_eq_zero.mp hc
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hε) hu_eq_g

/-! ### Theorem 1: Schwarzian derivative uniqueness -/

/-- Two holomorphic functions with nonvanishing derivatives on a connected open set `D ⊆ ℂ` have
identical Schwarzian derivatives on `D` if and only if they are related by a nondegenerate
Möbius transformation on `D`. -/
theorem schwarzian_eqOn_iff_exists_mobius {f g : ℂ → ℂ} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (hdf : ∀ z ∈ D, deriv f z ≠ 0) (hdg : ∀ z ∈ D, deriv g z ≠ 0) :
    (∀ z ∈ D, TauCeti.schwarzian f z = TauCeti.schwarzian g z) ↔
      ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        ∀ z ∈ D, c * f z + d ≠ 0 ∧ g z = (a * f z + b) / (c * f z + d) := by
  constructor
  · intro hS
    obtain ⟨z₀, hz₀⟩ := hD_conn.nonempty
    set f₀ : ℂ := f z₀
    set f₁ : ℂ := deriv f z₀
    set f₂ : ℂ := iteratedDeriv 2 f z₀
    set g₀ : ℂ := g z₀
    set g₁ : ℂ := deriv g z₀
    set g₂ : ℂ := iteratedDeriv 2 g z₀
    have hf₁ : f₁ ≠ 0 := hdf z₀ hz₀
    have hg₁ : g₁ ≠ 0 := hdg z₀ hz₀
    set lam : ℂ := (g₂ / g₁ - f₂ / f₁) / (2 * f₁)
    set a : ℂ := g₁ / f₁ - g₀ * lam
    set b : ℂ := g₀ * (1 + lam * f₀) - (g₁ / f₁) * f₀
    set c : ℂ := -lam
    set d : ℂ := 1 + lam * f₀
    have hdet_eq : a * d - b * c = g₁ / f₁ := by
      simp only [a, b, c, d]
      ring
    have hdet : a * d - b * c ≠ 0 := by
      rw [hdet_eq]
      exact div_ne_zero hg₁ hf₁
    have hden0 : c * f z₀ + d = 1 := by
      simp only [c, d, f₀]
      ring
    set u : ℂ → ℂ := fun w ↦ (a * f w + b) / (c * f w + d)
    have hf0_an : AnalyticAt ℂ f z₀ := hf z₀ hz₀
    have hg0_an : AnalyticAt ℂ g z₀ := hg z₀ hz₀
    have hden0_ne : c * f z₀ + d ≠ 0 := by simp [hden0]
    have hu_an : AnalyticAt ℂ u z₀ :=
      ((analyticAt_const.mul hf0_an).add analyticAt_const).div
        ((analyticAt_const.mul hf0_an).add analyticAt_const) hden0_ne
    have hu0 : u z₀ = g z₀ := by
      simp only [u, hden0, div_one, a, b, f₀, g₀]
      ring
    have hu1 : deriv u z₀ = deriv g z₀ := by
      rw [(hasDerivAt_mobius_comp hf0_an.differentiableAt hden0_ne).deriv, hdet_eq, hden0]
      simp only [one_pow, div_one, f₁, g₁]
      exact div_mul_cancel₀ _ hf₁
    have hu2 : iteratedDeriv 2 u z₀ = iteratedDeriv 2 g z₀ := by
      rw [iteratedDeriv_two_mobius_comp_of_den_eq_one hf0_an hden0, hdet_eq]
      change (g₁ / f₁) * (f₂ - 2 * (-lam) * f₁ ^ 2) = g₂
      have hlam_mul : 2 * (-lam) * f₁ ^ 2 = -(g₂ / g₁ - f₂ / f₁) * f₁ := by
        simp only [lam]
        field_simp [hf₁]
      rw [hlam_mul]
      field_simp [hf₁, hg₁]
      ring
    have hden_ev : ∀ᶠ w in 𝓝 z₀, c * f w + d ≠ 0 :=
      ((continuousAt_const.mul hf0_an.continuousAt).add continuousAt_const).eventually_ne hden0_ne
    have hD_ev : ∀ᶠ w in 𝓝 z₀, w ∈ D := hD_open.mem_nhds hz₀
    have hS_ev : ∀ᶠ w in 𝓝 z₀, TauCeti.schwarzian u w = TauCeti.schwarzian g w := by
      filter_upwards [hD_ev, hden_ev] with w hwD hdw
      rw [TauCeti.schwarzian_moebius hdet (hf w hwD) hdw, hS w hwD]
    have hu_eq_g : u =ᶠ[𝓝 z₀] g :=
      eventuallyEq_of_schwarzian_eventuallyEq hu_an hg0_an hu0 hu1 hu2 hg₁ hS_ev
    have hlin_ev : (fun w ↦ (c * f w + d) * g w) =ᶠ[𝓝 z₀] (fun w ↦ a * f w + b) := by
      filter_upwards [hu_eq_g, hden_ev] with w hwg hdw
      rw [← hwg]
      exact mul_div_cancel₀ (a * f w + b) hdw
    have hlhs_an : AnalyticOnNhd ℂ (fun w ↦ (c * f w + d) * g w) D :=
      ((analyticOnNhd_const.mul hf).add analyticOnNhd_const).mul hg
    have hrhs_an : AnalyticOnNhd ℂ (fun w ↦ a * f w + b) D :=
      (analyticOnNhd_const.mul hf).add analyticOnNhd_const
    have hlin_eqOn : EqOn (fun w ↦ (c * f w + d) * g w) (fun w ↦ a * f w + b) D :=
      hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hD_conn.isPreconnected hz₀ hlin_ev
    refine ⟨a, b, c, d, hdet, ?_⟩
    intro z hz
    have hlin : (c * f z + d) * g z = a * f z + b := hlin_eqOn hz
    have hdenz : c * f z + d ≠ 0 := by
      intro hzero
      have hnum : a * f z + b = 0 := by
        rw [← hlin, hzero, zero_mul]
      apply hdet
      calc a * d - b * c
          = a * (c * f z + d) - c * (a * f z + b) := by ring
        _ = 0 := by rw [hzero, hnum]; ring
    refine ⟨hdenz, ?_⟩
    exact (eq_div_iff hdenz).mpr (by rw [mul_comm]; exact hlin)
  · rintro ⟨a, b, c, d, hdet, hmob⟩ z hz
    have hev : g =ᶠ[𝓝 z] fun w ↦ (a * f w + b) / (c * f w + d) :=
      Filter.eventually_of_mem (hD_open.mem_nhds hz) (fun w hw ↦ (hmob w hw).2)
    rw [hev.schwarzian_eq, TauCeti.schwarzian_moebius hdet (hf z hz) (hmob z hz).1]

/-! ### Private helpers for Möbius Poincaré-metric isometry classification -/

/-- Expanding `‖u * w + v‖ ^ 2` into quadratic, linear, and constant terms in `w`. -/
private lemma norm_sq_mul_add (u v w : ℂ) :
    ‖u * w + v‖ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 + 2 * (u * conj v * w).re + ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm]
  have hre : (u * w * conj v).re = (u * conj v * w).re := by
    congr 1; ring
  rw [hre]
  ring

/-- A real quadratic polynomial `A * ‖w‖ ^ 2 + 2 * (B.re * w.re - B.im * w.im) + C` vanishing on
an open ball `ball w₀ r` (with `0 < r`) has all coefficients `A = 0`, `B = 0`, `C = 0`. -/
private lemma eq_zero_of_quadratic_eq_zero_on_ball {A C : ℝ} {B w₀ : ℂ} {r : ℝ}
    (hr : 0 < r)
    (hP : ∀ w ∈ ball w₀ r, A * ‖w‖ ^ 2 + 2 * (B.re * w.re - B.im * w.im) + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  set t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr
  have ht_lt : t < r := half_lt_self hr
  have h0_mem : w₀ ∈ ball w₀ r := Metric.mem_ball_self hr
  have hpx_mem : w₀ + (t : ℂ) ∈ ball w₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [abs_of_pos ht_pos] using ht_lt
  have hmx_mem : w₀ - (t : ℂ) ∈ ball w₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [abs_of_pos ht_pos] using ht_lt
  have hpy_mem : w₀ + (t : ℂ) * I ∈ ball w₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [abs_of_pos ht_pos] using ht_lt
  have hmy_mem : w₀ - (t : ℂ) * I ∈ ball w₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [abs_of_pos ht_pos] using ht_lt
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h0 := hP w₀ h0_mem
  have hpx := hP (w₀ + (t : ℂ)) hpx_mem
  have hmx := hP (w₀ - (t : ℂ)) hmx_mem
  have hpy := hP (w₀ + (t : ℂ) * I) hpy_mem
  have hmy := hP (w₀ - (t : ℂ) * I) hmy_mem
  simp only [hnorm_sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    at h0 hpx hmx hpy hmy
  have hA : A = 0 := by
    have h2 : 2 * A * t ^ 2 = 0 := by linarith
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_pos.ne'
    have : A * t ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht2
  subst hA
  have hBre : B.re = 0 := by
    have h4 : 4 * B.re * t = 0 := by linarith
    have : B.re * t = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht_pos.ne'
  have hBim : B.im = 0 := by
    have h4 : 4 * B.im * t = 0 := by linarith
    have : B.im * t = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht_pos.ne'
  have hB : B = 0 := Complex.ext hBre hBim
  have hC : C = 0 := by
    rw [hBre, hBim] at h0
    linarith
  exact ⟨rfl, hB, hC⟩

/-! ### Theorem 2: Möbius Poincaré-metric isometry classification -/

/-- Any nondegenerate Möbius transformation that maps an open subball `ball w₀ r ⊆ ball 0 1`
into `ball 0 1` and preserves the Poincaré metric density on `ball w₀ r` is a unit-disk Möbius
automorphism `discMobiusAut γ z₀` for some `γ : ℝ` and `z₀ ∈ ball 0 1`. -/
theorem mobius_poincare_isometry_eq_discMobiusAut {a b c d : ℂ} {w₀ : ℂ} {r : ℝ}
    (hdet : a * d - b * c ≠ 0) (hr : 0 < r)
    (hsub : Metric.ball w₀ r ⊆ Metric.ball (0 : ℂ) 1)
    (hden : ∀ w ∈ Metric.ball w₀ r, c * w + d ≠ 0)
    (hmaps : ∀ w ∈ Metric.ball w₀ r, ‖(a * w + b) / (c * w + d)‖ < 1)
    (hisom : ∀ w ∈ Metric.ball w₀ r,
      ‖(a * d - b * c) / (c * w + d) ^ 2‖ / (1 - ‖(a * w + b) / (c * w + d)‖ ^ 2) =
        1 / (1 - ‖w‖ ^ 2)) :
    ∃ (γ : ℝ) (z₀ : ℂ), z₀ ∈ Metric.ball (0 : ℂ) 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        c * w + d ≠ 0 ∧ (a * w + b) / (c * w + d) = discMobiusAut γ z₀ w := by
  set A : ℝ := ‖c‖ ^ 2 - ‖a‖ ^ 2 + ‖a * d - b * c‖
  set B : ℂ := c * conj d - a * conj b
  set C : ℝ := ‖d‖ ^ 2 - ‖b‖ ^ 2 - ‖a * d - b * c‖
  have hP : ∀ w ∈ ball w₀ r, A * ‖w‖ ^ 2 + 2 * (B.re * w.re - B.im * w.im) + C = 0 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by
      have := hsub hw
      rwa [Metric.mem_ball, dist_zero_right] at this
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hdw : c * w + d ≠ 0 := hden w hw
    have hdw_pos : 0 < ‖c * w + d‖ := norm_pos_iff.mpr hdw
    have hmapw : ‖(a * w + b) / (c * w + d)‖ < 1 := hmaps w hw
    have h1m : 0 < 1 - ‖(a * w + b) / (c * w + d)‖ ^ 2 := by
      nlinarith [norm_nonneg ((a * w + b) / (c * w + d))]
    have his := hisom w hw
    rw [norm_div, norm_pow, norm_div] at his
    have h1m' : 1 - (‖a * w + b‖ / ‖c * w + d‖) ^ 2 ≠ 0 := by
      rw [← norm_div]; exact h1m.ne'
    have hcross : ‖a * d - b * c‖ / ‖c * w + d‖ ^ 2 * (1 - ‖w‖ ^ 2) =
        1 - (‖a * w + b‖ / ‖c * w + d‖) ^ 2 := by
      have htmp := (div_eq_div_iff h1m' h1w.ne').mp his
      linarith
    have hmul : ‖a * d - b * c‖ * (1 - ‖w‖ ^ 2) = ‖c * w + d‖ ^ 2 - ‖a * w + b‖ ^ 2 := by
      have hsq_ne : ‖c * w + d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hdw_pos.ne'
      have := congrArg (· * ‖c * w + d‖ ^ 2) hcross
      field_simp [hsq_ne] at this ⊢
      linarith
    have hc_exp := norm_sq_mul_add c d w
    have ha_exp := norm_sq_mul_add a b w
    have hBre : (c * conj d * w).re - (a * conj b * w).re = B.re * w.re - B.im * w.im := by
      have : (c * conj d * w).re - (a * conj b * w).re = (B * w).re := by
        rw [← Complex.sub_re]
        congr 1
        simp only [B]
        ring
      rw [this, Complex.mul_re]
    simp only [A, C]
    linarith
  obtain ⟨hA, hB, hC⟩ := eq_zero_of_quadratic_eq_zero_on_ball hr hP
  have hdet_pos : 0 < ‖a * d - b * c‖ := norm_pos_iff.mpr hdet
  have hd_sq_gt : ‖b‖ ^ 2 < ‖d‖ ^ 2 := by linarith
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, norm_zero, zero_pow two_ne_zero] at hd_sq_gt
    nlinarith [norm_nonneg b]
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  set a' : ℂ := a / d
  set b' : ℂ := b / d
  set c' : ℂ := c / d
  have hb'_lt : ‖b'‖ < 1 := by
    rw [norm_div, div_lt_one hd_pos]
    nlinarith [norm_nonneg b, norm_nonneg d]
  have h1b'_pos : 0 < 1 - ‖b'‖ ^ 2 := by nlinarith [norm_nonneg b']
  have hc'_eq : c' = a' * conj b' := by
    have hB' : c * conj d = a * conj b := sub_eq_zero.mp hB
    simp only [a', b', c', map_div₀]
    field_simp [hd_ne, (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hd_ne]
    exact hB'
  have ha'_norm_sq : ‖a'‖ ^ 2 = 1 := by
    have hAC : ‖a‖ ^ 2 - ‖c‖ ^ 2 = ‖d‖ ^ 2 - ‖b‖ ^ 2 := by linarith
    have hdiv : ‖a'‖ ^ 2 - ‖c'‖ ^ 2 = 1 - ‖b'‖ ^ 2 := by
      simp only [a', b', c', norm_div, div_pow]
      field_simp [hd_pos.ne']
      linarith
    have hc'_norm : ‖c'‖ ^ 2 = ‖a'‖ ^ 2 * ‖b'‖ ^ 2 := by
      rw [hc'_eq, norm_mul, RCLike.norm_conj, mul_pow]
    have hfact : (‖a'‖ ^ 2 - 1) * (1 - ‖b'‖ ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right h1b'_pos.ne')
  have ha'_norm : ‖a'‖ = 1 := by nlinarith [norm_nonneg a']
  set γ : ℝ := Complex.arg a'
  set z₀ : ℂ := Complex.exp (-(I * (γ : ℂ))) * b'
  have hexp_eq : Complex.exp (I * (γ : ℂ)) = a' := by
    have h := Complex.norm_mul_exp_arg_mul_I a'
    rw [ha'_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hexp_neg_norm : ‖Complex.exp (-(I * (γ : ℂ)))‖ = 1 := by
    have : -(I * (γ : ℂ)) = ((-γ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I (-γ)
  have hz₀_lt : ‖z₀‖ < 1 := by
    simp only [z₀, norm_mul, hexp_neg_norm, one_mul]
    exact hb'_lt
  have hconj_z₀ : conj z₀ = c' := by
    have hconj_exp : conj (Complex.exp (-(I * (γ : ℂ)))) = Complex.exp (I * (γ : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [mul_comm]
    simp only [z₀, map_mul, hconj_exp, hexp_eq, hc'_eq]
  have hexp_mul_z₀ : Complex.exp (I * (γ : ℂ)) * z₀ = b' := by
    simp only [z₀, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  refine ⟨γ, z₀, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    exact hz₀_lt
  · intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1w_ne : 1 + conj z₀ * w ≠ 0 := one_add_conj_mul_ne_zero hz₀_lt hw
    have hden_eq : c * w + d = d * (1 + conj z₀ * w) := by
      rw [hconj_z₀]
      simp only [c']
      field_simp [hd_ne]
      ring
    have hden_ne : c * w + d ≠ 0 := by
      rw [hden_eq]
      exact mul_ne_zero hd_ne h1w_ne
    refine ⟨hden_ne, ?_⟩
    have hnum_eq : a * w + b = d * (Complex.exp (I * (γ : ℂ)) * (w + z₀)) := by
      rw [mul_add, hexp_mul_z₀, hexp_eq]
      simp only [a', b']
      field_simp [hd_ne]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hd_ne, discMobiusAut_apply]
    ring

/-! ### Theorem 3: Entire sense-preserving harmonic functions have constant dilatation -/

/-- Every entire sense-preserving harmonic function on `ℂ` has constant harmonic dilatation
`c` with `‖c‖ < 1`. -/
theorem entire_sensePreserving_harmonic_const_dilatation {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f Set.univ)
    (hsp : Complex.IsSensePreservingOn f Set.univ) :
    ∃ c : ℂ, ‖c‖ < 1 ∧ ∀ z : ℂ, Complex.harmonicDilatation f z = c := by
  have hdiff : Differentiable ℂ (Complex.harmonicDilatation f) :=
    differentiableOn_univ.mp (Complex.differentiableOn_harmonicDilatation isOpen_univ hf hsp)
  have hbdd : Bornology.IsBounded (Set.range (Complex.harmonicDilatation f)) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hsp.norm_harmonicDilatation_lt_one (Set.mem_univ z)).le
  refine ⟨Complex.harmonicDilatation f 0, hsp.norm_harmonicDilatation_lt_one (Set.mem_univ 0), ?_⟩
  intro z
  exact hdiff.apply_eq_apply_of_bounded hbdd z 0

end Papers.arxiv_2509_08922
