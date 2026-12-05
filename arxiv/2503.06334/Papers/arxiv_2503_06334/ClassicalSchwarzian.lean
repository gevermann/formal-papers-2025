module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classical Schwarzian Derivative: Pre-Schwarzian Formula, Chain Rule, and Möbius Converse

Formalization of the classical Schwarzian derivative identities reviewed in Section 2 of
Kenneth Stephenson's "A discrete Schwarzian derivative via circle packing" (`arXiv:2503.06334`),
built on `TauCeti.schwarzian` and the pre-Schwarzian derivative `logDeriv (deriv f)`:

* `schwarzian_eq_div_sub_sq` and `schwarzian_eq_preSchwarzian_deriv` -- classical formulas in
  terms of iterated derivatives and the pre-Schwarzian `logDeriv (deriv f)`.
* `schwarzian_mobius_map_eq_zero` -- vanishing of the Schwarzian derivative of any nondegenerate
  Möbius transformation.
* `schwarzian_postcomp_mobius` -- invariance under post-composition with Möbius transformations.
* `schwarzian_precomp_mobius` and `schwarzian_precomp_mobius_explicit` -- pre-composition chain
  rule `S_{φ ∘ m}(z) = S_φ(m(z)) * (m'(z))^2`.
* `exists_mobius_eqOn_of_schwarzian_eq_zero` and `schwarzian_eq_zero_iff_exists_mobius` -- global
  converse on any connected open domain `Ω ⊆ ℂ`: a holomorphic function with nonvanishing
  derivative has identically zero Schwarzian derivative on `Ω` if and only if it agrees on `Ω`
  with a nondegenerate Möbius transformation whose pole lies outside `Ω`.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_06334

open Filter Set Topology

/-! ### Part 1: Pre-Schwarzian Formula and Möbius Maps -/

/-- The classical Schwarzian derivative formula
`S_f(z) = f'''(z) / f'(z) - (3 / 2) * (f''(z) / f'(z))^2`. -/
theorem schwarzian_eq_div_sub_sq (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.schwarzian f z =
      iteratedDeriv 3 f z / deriv f z - 3 / 2 * (iteratedDeriv 2 f z / deriv f z) ^ 2 :=
  TauCeti.schwarzian_eq_div_sub_sq f z

/-- Relation between the Schwarzian derivative `S_f` and the pre-Schwarzian derivative
`s_f = logDeriv (deriv f) = f'' / f'`: for `f` analytic at `z` with `f'(z) ≠ 0`,
`S_f(z) = s_f'(z) - (1 / 2) * (s_f(z))^2`. -/
theorem schwarzian_eq_preSchwarzian_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hf' : deriv f z ≠ 0) :
    TauCeti.schwarzian f z =
      deriv (logDeriv (deriv f)) z - 1 / 2 * (logDeriv (deriv f) z) ^ 2 := by
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hf hf']
  ring

/-- A Möbius map `w ↦ (a * w + b) / (c * w + d)` is analytic wherever its denominator is
nonzero. -/
theorem analyticAt_mobius_map {a b c d z : ℂ} (hz : c * z + d ≠ 0) :
    AnalyticAt ℂ (fun w ↦ (a * w + b) / (c * w + d)) z :=
  ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hz

/-- The derivative of a Möbius map `w ↦ (a * w + b) / (c * w + d)` at any point where
`c * z + d ≠ 0` is `(a * d - b * c) / (c * z + d)^2`. -/
theorem hasDerivAt_mobius_map {a b c d z : ℂ} (hz : c * z + d ≠ 0) :
    HasDerivAt (fun w ↦ (a * w + b) / (c * w + d))
      ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have hnum : HasDerivAt (fun w ↦ a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  have hden : HasDerivAt (fun w ↦ c * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  convert hnum.div hden hz using 1
  ring

/-- Formula for `deriv` of a Möbius map `w ↦ (a * w + b) / (c * w + d)`. -/
theorem deriv_mobius_map {a b c d z : ℂ} (hz : c * z + d ≠ 0) :
    deriv (fun w ↦ (a * w + b) / (c * w + d)) z = (a * d - b * c) / (c * z + d) ^ 2 :=
  (hasDerivAt_mobius_map hz).deriv

/-- A nondegenerate Möbius map has nonvanishing derivative away from its pole. -/
theorem deriv_mobius_map_ne_zero {a b c d z : ℂ} (hD : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    deriv (fun w ↦ (a * w + b) / (c * w + d)) z ≠ 0 := by
  rw [deriv_mobius_map hz]
  exact div_ne_zero hD (pow_ne_zero 2 hz)

/-- The Schwarzian derivative of any nondegenerate Möbius transformation vanishes away from its
pole. -/
theorem schwarzian_mobius_map_eq_zero {a b c d z : ℂ} (hD : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    TauCeti.schwarzian (fun w ↦ (a * w + b) / (c * w + d)) z = 0 := by
  have h := TauCeti.schwarzian_moebius (f := id) hD analyticAt_id hz
  have hid : TauCeti.schwarzian (id : ℂ → ℂ) z = 0 := by
    simpa [Function.id_def] using TauCeti.schwarzian_affine 1 0 z
  simpa using h.trans hid

/-! ### Part 2: Post-Composition Invariance and Pre-Composition Chain Rule -/

/-- Post-composition invariance of the Schwarzian derivative under nondegenerate Möbius
transformations: `S_{m ∘ f}(z) = S_f(z)`. -/
theorem schwarzian_postcomp_mobius {f : ℂ → ℂ} {a b c d z : ℂ} (hD : a * d - b * c ≠ 0)
    (hf : AnalyticAt ℂ f z) (hz : c * f z + d ≠ 0) :
    TauCeti.schwarzian (fun w ↦ (a * f w + b) / (c * f w + d)) z = TauCeti.schwarzian f z :=
  TauCeti.schwarzian_moebius hD hf hz

/-- Pre-composition chain rule for the Schwarzian derivative with a Möbius transformation:
`S_{φ ∘ m}(z) = S_φ(m(z)) * (m'(z))^2`. -/
theorem schwarzian_precomp_mobius {φ : ℂ → ℂ} {a b c d z : ℂ} (hD : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) (hφ : AnalyticAt ℂ φ ((a * z + b) / (c * z + d)))
    (hφ' : deriv φ ((a * z + b) / (c * z + d)) ≠ 0) :
    TauCeti.schwarzian (φ ∘ fun w ↦ (a * w + b) / (c * w + d)) z =
      TauCeti.schwarzian φ ((a * z + b) / (c * z + d)) *
        deriv (fun w ↦ (a * w + b) / (c * w + d)) z ^ 2 := by
  rw [TauCeti.schwarzian_comp (g := fun w ↦ (a * w + b) / (c * w + d)) hφ
      (analyticAt_mobius_map hz) hφ',
    schwarzian_mobius_map_eq_zero hD hz, add_zero]

/-- Explicit coordinate form of the pre-composition chain rule for a Möbius transformation:
`S_{φ ∘ m}(z) = S_φ(m(z)) * ((a * d - b * c) / (c * z + d)^2)^2`. -/
theorem schwarzian_precomp_mobius_explicit {φ : ℂ → ℂ} {a b c d z : ℂ}
    (hD : a * d - b * c ≠ 0) (hz : c * z + d ≠ 0)
    (hφ : AnalyticAt ℂ φ ((a * z + b) / (c * z + d)))
    (hφ' : deriv φ ((a * z + b) / (c * z + d)) ≠ 0) :
    TauCeti.schwarzian (φ ∘ fun w ↦ (a * w + b) / (c * w + d)) z =
      TauCeti.schwarzian φ ((a * z + b) / (c * z + d)) *
        ((a * d - b * c) / (c * z + d) ^ 2) ^ 2 := by
  rw [schwarzian_precomp_mobius hD hz hφ hφ', deriv_mobius_map hz]

/-! ### Part 3: Global Möbius Converse on Connected Open Domains -/

private theorem hasDerivAt_inv_sub {w₀ z : ℂ} (hz : z - w₀ ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (w - w₀)⁻¹) (-((z - w₀) ^ 2)⁻¹) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ w - w₀) 1 z := by
    simpa using (hasDerivAt_id' z).sub_const w₀
  convert hsub.fun_inv hz using 1
  ring

private theorem deriv_inv_sub_ne_zero {w₀ z : ℂ} (hz : z - w₀ ≠ 0) :
    deriv (fun w : ℂ ↦ (w - w₀)⁻¹) z ≠ 0 := by
  rw [(hasDerivAt_inv_sub hz).deriv]
  exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz))

private theorem logDeriv_deriv_inv_sub {w₀ z : ℂ} (hz : z - w₀ ≠ 0) :
    logDeriv (deriv (fun w : ℂ ↦ (w - w₀)⁻¹)) z = -2 / (z - w₀) := by
  have hev : deriv (fun w : ℂ ↦ (w - w₀)⁻¹) =ᶠ[𝓝 z] fun w ↦ -((w - w₀) ^ 2)⁻¹ := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).eventually_ne hz] with w hw
    exact (hasDerivAt_inv_sub hw).deriv
  have hd2 : HasDerivAt (fun w : ℂ ↦ -((w - w₀) ^ 2)⁻¹) (2 / (z - w₀) ^ 3) z := by
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - w₀) ^ 2) (2 * (z - w₀)) z := by
      simpa using ((hasDerivAt_id z).sub_const w₀).fun_pow 2
    convert (hpow.fun_inv (pow_ne_zero 2 hz)).neg using 1
    field_simp
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_apply, hd2.deriv]
  field_simp

private theorem riccati_ball_solution {B : Set ℂ} (hBopen : IsOpen B)
    (hBconn : IsPreconnected B) {z₀ : ℂ} (hz₀ : z₀ ∈ B) {P : ℂ → ℂ}
    (hPdiff : ∀ z ∈ B, DifferentiableAt ℂ P z) (hPne : ∀ z ∈ B, P z ≠ 0)
    (hPric : ∀ z ∈ B, deriv P z = P z ^ 2 / 2) :
    ∀ z ∈ B, z - 2 * ((P z₀)⁻¹ + z₀ / 2) ≠ 0 ∧
      P z = -2 / (z - 2 * ((P z₀)⁻¹ + z₀ / 2)) := by
  let Q : ℂ → ℂ := fun z ↦ (P z)⁻¹ + z / 2
  have hQderiv : ∀ z ∈ B, HasDerivAt Q 0 z := by
    intro z hz
    have hinv : HasDerivAt (fun w ↦ (P w)⁻¹) (-(deriv P z) / P z ^ 2) z :=
      (hPdiff z hz).hasDerivAt.fun_inv (hPne z hz)
    have hlin : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) z :=
      (hasDerivAt_id z).div_const 2
    convert hinv.add hlin using 1
    rw [hPric z hz]
    have hPz : P z ≠ 0 := hPne z hz
    field_simp
    ring
  have hQdiff : DifferentiableOn ℂ Q B :=
    fun z hz ↦ (hQderiv z hz).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc⟩ := hBopen.exists_eq_add_of_deriv_eq hBconn hQdiff (differentiableOn_const 0)
    fun w hw ↦ by rw [(hQderiv w hw).deriv, deriv_const]
  have hQconst : ∀ z ∈ B, Q z = Q z₀ := by
    intro z hz
    rw [hc hz, hc hz₀]
  intro z hz
  have hQz : (P z)⁻¹ + z / 2 = (P z₀)⁻¹ + z₀ / 2 := hQconst z hz
  have hinv_eq : (P z)⁻¹ = -(z - 2 * ((P z₀)⁻¹ + z₀ / 2)) / 2 := by
    linear_combination hQz
  have hne : z - 2 * ((P z₀)⁻¹ + z₀ / 2) ≠ 0 := by
    intro h0
    have hinv0 : (P z)⁻¹ = 0 := by rw [hinv_eq, h0]; simp
    exact hPne z hz (inv_eq_zero.mp hinv0)
  refine ⟨hne, ?_⟩
  have hPz_inv : P z = ((P z)⁻¹)⁻¹ := (inv_inv (P z)).symm
  rw [hPz_inv, hinv_eq]
  field_simp

/-- **Global Möbius converse for the classical Schwarzian derivative.**
If `f` is holomorphic with nonvanishing derivative on a connected open domain `Ω ⊆ ℂ` and its
Schwarzian derivative vanishes identically on `Ω`, then `f` coincides on `Ω` with a nondegenerate
Möbius transformation whose denominator does not vanish on `Ω`. -/
theorem exists_mobius_eqOn_of_schwarzian_eq_zero {Ω : Set ℂ} (hΩopen : IsOpen Ω)
    (hΩconn : IsPreconnected Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hf' : ∀ z ∈ Ω, deriv f z ≠ 0) (hS : ∀ z ∈ Ω, TauCeti.schwarzian f z = 0) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ z ∈ Ω, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d) := by
  have hf_an : AnalyticOnNhd ℂ f Ω := hf.analyticOnNhd hΩopen
  set P : ℂ → ℂ := logDeriv (deriv f)
  by_cases hPzero : ∀ z ∈ Ω, P z = 0
  · -- Degenerate Riccati branch: `P ≡ 0`, so `f` is a nonconstant affine map.
    have hPeq : EqOn P (logDeriv (deriv (id : ℂ → ℂ))) Ω := by
      intro z hz
      have hid0 : logDeriv (deriv (id : ℂ → ℂ)) z = 0 := by
        have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := deriv_id''
        simp [logDeriv_apply, hd]
      rw [hPzero z hz, hid0]
    have hid' : ∀ z ∈ Ω, deriv (id : ℂ → ℂ) z ≠ 0 := fun z _ ↦ by simp
    obtain ⟨a, ha, b, hfab⟩ :=
      (TauCeti.exists_eqOn_const_mul_add_iff_logDeriv_deriv_eqOn
        hΩopen hΩconn hf' hid').mpr hPeq
    refine ⟨a, b, 0, 1, by simpa using ha, fun z hz ↦ ?_⟩
    refine ⟨by norm_num, ?_⟩
    simpa using hfab hz
  · -- Nonvanishing Riccati branch: integrate `P' = P^2 / 2` near `z₀` where `P z₀ ≠ 0`.
    push Not at hPzero
    obtain ⟨z₀, hz₀Ω, hPz₀⟩ := hPzero
    have hP_an : ∀ z ∈ Ω, AnalyticAt ℂ P z := by
      intro z hz
      have hPfun : P = fun w ↦ deriv (deriv f) w / deriv f w :=
        funext fun w ↦ logDeriv_apply (deriv f) w
      rw [hPfun]
      exact (hf_an z hz).deriv.deriv.div (hf_an z hz).deriv (hf' z hz)
    have hPric : ∀ z ∈ Ω, deriv P z = P z ^ 2 / 2 := by
      intro z hz
      have h := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hf_an z hz) (hf' z hz)
      rw [hS z hz] at h
      linear_combination -h
    have hmem : Ω ∩ {z | P z ≠ 0} ∈ 𝓝 z₀ :=
      Filter.inter_mem (hΩopen.mem_nhds hz₀Ω) ((hP_an z₀ hz₀Ω).continuousAt.eventually_ne hPz₀)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
    set B : Set ℂ := Metric.ball z₀ r
    have hBΩ : B ⊆ Ω := hball.trans inter_subset_left
    have hBne : ∀ z ∈ B, P z ≠ 0 := fun z hz ↦ (hball hz).2
    have hBopen : IsOpen B := Metric.isOpen_ball
    have hBconn : IsPreconnected B := (convex_ball z₀ r).isPreconnected
    have hz₀B : z₀ ∈ B := Metric.mem_ball_self hr
    set w₀ : ℂ := 2 * ((P z₀)⁻¹ + z₀ / 2)
    have hBsol := riccati_ball_solution hBopen hBconn hz₀B
      (fun z hz ↦ (hP_an z (hBΩ hz)).differentiableAt) hBne (fun z hz ↦ hPric z (hBΩ hz))
    have hPeqB : EqOn P (logDeriv (deriv (fun w : ℂ ↦ (w - w₀)⁻¹))) B := by
      intro z hz
      rw [(hBsol z hz).2, logDeriv_deriv_inv_sub (hBsol z hz).1]
    obtain ⟨a, ha, b, hfab⟩ :=
      (TauCeti.exists_eqOn_const_mul_add_iff_logDeriv_deriv_eqOn
        hBopen hBconn (fun z hz ↦ hf' z (hBΩ hz))
        (fun z hz ↦ deriv_inv_sub_ne_zero (hBsol z hz).1)).mpr hPeqB
    -- Clear `(z - w₀)` and extend from `B` to all of `Ω` by analytic continuation.
    let h : ℂ → ℂ := fun z ↦ (z - w₀) * f z - (b * z + (a - b * w₀))
    have hh_an : AnalyticOnNhd ℂ h Ω :=
      ((analyticOnNhd_id.sub analyticOnNhd_const).mul hf_an).sub
        ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const)
    have hh_ev : h =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hBopen.mem_nhds hz₀B] with z hz
      have hne : z - w₀ ≠ 0 := (hBsol z hz).1
      have hfz : f z = a * (z - w₀)⁻¹ + b := hfab hz
      simp only [h, Pi.zero_apply, hfz]
      field_simp
      ring
    have hh_zero : EqOn h 0 Ω :=
      hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩconn hz₀Ω hh_ev
    have hpoly : ∀ z ∈ Ω, (z - w₀) * f z = b * z + (a - b * w₀) := by
      intro z hz
      have h0 : h z = 0 := hh_zero hz
      exact sub_eq_zero.mp h0
    refine ⟨b, a - b * w₀, 1, -w₀, ?_, fun z hz ↦ ?_⟩
    · intro hD
      exact ha (by linear_combination -hD)
    · have hzw : z - w₀ ≠ 0 := by
        intro h0
        have hEq := hpoly z hz
        rw [h0, zero_mul] at hEq
        have hzw' : z = w₀ := sub_eq_zero.mp h0
        rw [hzw'] at hEq
        exact ha (by linear_combination -hEq)
      have hden : 1 * z + -w₀ ≠ 0 := by simpa [sub_eq_add_neg] using hzw
      refine ⟨hden, ?_⟩
      have hEq := hpoly z hz
      rw [eq_div_iff hden]
      linear_combination hEq

/-- If `f` agrees on an open set `Ω` with a nondegenerate Möbius transformation whose pole lies
outside `Ω`, then the Schwarzian derivative of `f` vanishes identically on `Ω`. -/
theorem schwarzian_eq_zero_on_of_eqOn_mobius {Ω : Set ℂ} (hΩopen : IsOpen Ω)
    {f : ℂ → ℂ} {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    (hfm : ∀ z ∈ Ω, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d)) :
    ∀ z ∈ Ω, TauCeti.schwarzian f z = 0 := by
  intro z hz
  have hev : f =ᶠ[𝓝 z] fun w ↦ (a * w + b) / (c * w + d) := by
    filter_upwards [hΩopen.mem_nhds hz] with w hw
    exact (hfm w hw).2
  rw [hev.schwarzian_eq, schwarzian_mobius_map_eq_zero hD (hfm z hz).1]

/-- **Characterization of vanishing Schwarzian derivative on a connected open domain.**
A holomorphic function with nonvanishing derivative on a connected open domain `Ω ⊆ ℂ` has
identically zero Schwarzian derivative if and only if it agrees on `Ω` with a nondegenerate
Möbius transformation whose denominator does not vanish on `Ω`. -/
theorem schwarzian_eq_zero_iff_exists_mobius {Ω : Set ℂ} (hΩopen : IsOpen Ω)
    (hΩconn : IsPreconnected Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hf' : ∀ z ∈ Ω, deriv f z ≠ 0) :
    (∀ z ∈ Ω, TauCeti.schwarzian f z = 0) ↔
      ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        ∀ z ∈ Ω, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d) :=
  ⟨exists_mobius_eqOn_of_schwarzian_eq_zero hΩopen hΩconn hf hf',
    fun ⟨_, _, _, _, hD, hfm⟩ ↦ schwarzian_eq_zero_on_of_eqOn_mobius hΩopen hD hfm⟩

end Papers.arxiv_2503_06334
