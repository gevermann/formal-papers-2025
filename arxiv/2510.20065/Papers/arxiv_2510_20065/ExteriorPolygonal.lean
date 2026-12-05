module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20065.ExteriorBoundary

import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.LocalFrontier
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
import TauCeti.Analysis.Complex.Conformal.Reflection.LogDeriv
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.JordanPolygon
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Prevertex
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

/-!
# Exterior Polygonal Schwarz–Christoffel Pre-Schwarzian Representation

This module derives equation (17) in Section 4 of `arXiv:2510.20065v1` for any conformal
bijection `f` of `Metric.ball 0 1 \ {0}` onto the exterior `(closure U)ᶜ` of a bounded polygonal
Jordan domain `U` with `f(0) = ∞`:

* `Papers.«arxiv-2510.20065».exists_exterior_polygonal_preSchwarzian`: constructs distinct
  prevertices `w : Fin N → Circle` such that `∑ i, -e i = 2`, `∑ i, (-e i) / w i = 0`, and
  `preSchwarzian f ζ = -2 / ζ + ∑ i, (-e i) / (ζ - w i)` on `Metric.ball 0 1 \ {0}`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Real

section ExteriorPolygon

private lemma localCayley_symm {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (conj (localCayley ζ₀ (conj z)))⁻¹ = localCayley ζ₀ z := by
  obtain ⟨_, hne, _, _, _, _, _, _, _⟩ := localCayley_props hζ₀
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)
  have hconj_ζ₀ : conj ζ₀ = ζ₀⁻¹ := by
    apply mul_left_cancel₀ hζ₀_ne
    rw [mul_inv_cancel₀ hζ₀_ne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ₀]
    norm_num
  have h1 := (hne z hz).1
  have h2 := (hne z hz).2.1
  have h1n : -I + z ≠ 0 := fun h0 ↦ h2 (by linear_combination -h0)
  have h2n : -I - z ≠ 0 := fun h0 ↦ h1 (by linear_combination -h0)
  rw [localCayley_apply, localCayley_apply]
  simp only [map_div₀, map_mul, map_sub, map_add, conj_I, conj_conj, hconj_ζ₀]
  field_simp [h1, h2, h1n, h2n, hζ₀_ne]
  ring

private lemma localCayley_inv_prop {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let γ_inv := fun ζ : ℂ ↦ I * (ζ₀ - ζ) / (ζ₀ + ζ)
    ζ₀ + localCayley ζ₀ z ≠ 0 ∧ γ_inv (localCayley ζ₀ z) = z ∧
    ∀ᶠ ζ in 𝓝 (localCayley ζ₀ z), ζ ∈ Metric.ball (0 : ℂ) 1 →
      γ_inv ζ ∈ Metric.ball (0 : ℂ) 1 ∧ 0 < (γ_inv ζ).im ∧ localCayley ζ₀ (γ_inv ζ) = ζ := by
  intro γ_inv
  obtain ⟨_, hne_c, _, _, _, _, _, _, hnorm_iff⟩ := localCayley_props hζ₀
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)
  have h1 := (hne_c z hz).1
  have hden_z : ζ₀ + localCayley ζ₀ z ≠ 0 := by
    rw [localCayley_apply, add_div' _ _ _ h1,
      show ζ₀ * (I + z) + ζ₀ * (I - z) = 2 * I * ζ₀ by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hζ₀_ne) h1
  have hleft : γ_inv (localCayley ζ₀ z) = z := by
    dsimp [γ_inv]; rw [localCayley_apply]; field_simp [h1, hden_z, hζ₀_ne]; ring
  have hcont : ContinuousAt γ_inv (localCayley ζ₀ z) :=
    ((by fun_prop : ContinuousAt (fun ζ : ℂ ↦ I * (ζ₀ - ζ)) _).div (by fun_prop) hden_z)
  refine ⟨hden_z, hleft, ?_⟩
  have hlim_ball : ∀ᶠ ζ in 𝓝 (localCayley ζ₀ z), γ_inv ζ ∈ Metric.ball (0 : ℂ) 1 :=
    hcont.eventually (by rw [hleft]; exact isOpen_ball.mem_nhds hz)
  have hden_ev : ∀ᶠ ζ in 𝓝 (localCayley ζ₀ z), ζ₀ + ζ ≠ 0 :=
    (isOpen_ne.preimage (by fun_prop)).mem_nhds hden_z
  filter_upwards [hlim_ball, hden_ev] with ζ hγb hdenζ hζ_ball
  have hI_den : I + γ_inv ζ ≠ 0 := by
    dsimp [γ_inv]
    rw [add_div' _ _ _ hdenζ, show I * (ζ₀ + ζ) + I * (ζ₀ - ζ) = 2 * I * ζ₀ by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hζ₀_ne) hdenζ
  have hright : localCayley ζ₀ (γ_inv ζ) = ζ := by
    rw [localCayley_apply]; dsimp [γ_inv]; field_simp [hdenζ, hI_den, hζ₀_ne]; ring
  have him_pos : 0 < (γ_inv ζ).im := by
    rw [← (hnorm_iff (γ_inv ζ) hγb).1, hright]
    exact mem_ball_zero_iff.mp hζ_ball
  exact ⟨hγb, him_pos, hright⟩

private lemma localCayley_right_inv {ζ₀ ζ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) (hden : ζ₀ + ζ ≠ 0) :
    localCayley ζ₀ (I * (ζ₀ - ζ) / (ζ₀ + ζ)) = ζ := by
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)
  have hnum : I - I * (ζ₀ - ζ) / (ζ₀ + ζ) = 2 * I * ζ / (ζ₀ + ζ) := by
    field_simp [hden]; ring
  have hden' : I + I * (ζ₀ - ζ) / (ζ₀ + ζ) = 2 * I * ζ₀ / (ζ₀ + ζ) := by
    field_simp [hden]; ring
  rw [localCayley_apply, hnum, hden']
  field_simp [hden, hζ₀_ne, I_ne_zero]

/-- **Exterior polygonal Schwarz–Christoffel pre-Schwarzian representation (equation (17))**:
Let `U` be a bounded polygonal Jordan domain with distinct vertices `v : Fin N → ℂ` and interior
turning exponents `e : Fin N → ℝ` (`e i ∈ (-1, 1)`), so the interior angle at `v i` is
`(e i + 1) * π` and the exterior turning exponent is `-e i`. For any conformal bijection `f` of
`Metric.ball 0 1 \ {0}` onto `(closure U)ᶜ` with `Tendsto f (𝓝[≠] 0) (cobounded ℂ)` (`f(0) = ∞`),
there exist distinct prevertices `w : Fin N → Circle` on the unit circle such that
`∑ i, (-e i) = 2`, `∑ i, ((-e i : ℝ) : ℂ) / (w i : ℂ) = 0`, and
`preSchwarzian f ζ = -2 / ζ + ∑ i, ((-e i : ℝ) : ℂ) / (ζ - w i)`
for all `ζ ∈ Metric.ball 0 1 \ {0}`. -/
theorem exists_exterior_polygonal_preSchwarzian {N : ℕ} {U : Set ℂ}
    (hUJ : TauCeti.IsJordanDomain U) {v : Fin N → ℂ} (hv : Injective v)
    {e : Fin N → ℝ} (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1)
    (hside : ∀ y ∈ frontier U, (∀ i, y ≠ v i) → ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball y ρ, (z ∈ U ↔ 0 < ((z - q) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1 \ {0}))
    (hfbij : BijOn f (Metric.ball 0 1 \ {0}) (closure U)ᶜ)
    (hfpole : Tendsto f (𝓝[≠] 0) (cobounded ℂ)) :
    ∃ w : Fin N → Circle, Injective w ∧
      (∑ i, -e i = 2) ∧
      (∑ i, ((-e i : ℝ) : ℂ) / (w i : ℂ) = 0) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
        preSchwarzian f ζ = -2 / ζ + ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (ζ - (w i : ℂ)) := by
  have hsum_int : ∑ i, e i = -2 :=
    TauCeti.exponent_sum_eq_neg_two_of_isJordanCurve_frontier e he
      hUJ.isOpen hUJ.isConnected hUJ.isBounded hUJ.isJordanCurve_frontier hv hside hcorner
  have hsum_ext : ∑ i, -e i = 2 := by rw [Finset.sum_neg_distrib, hsum_int]; ring
  obtain ⟨H, f_cl, hH_an, hH_ne, hdH0, hH_pre, hfcl_cont, hfcl_inj, hfcl_eq, hfcl_sph⟩ :=
    exists_regularized_and_boundary_exterior hUJ hfd hfbij hfpole
  have hv_mem : ∀ i, v i ∈ frontier U := fun i ↦ by
    obtain ⟨ρ, hρ, b, hb, hUc⟩ := hcorner i
    exact TauCeti.mem_frontier_of_forall_mem_iff_abs_arg_lt hρ hb
      (by nlinarith [Real.pi_pos, (he i).1]) (by nlinarith [Real.pi_pos, (he i).2]) hUc
  have hw_ex : ∀ i, ∃ u : Circle, f_cl (u : ℂ) = v i := fun i ↦ by
    obtain ⟨ζ, hζ, hfζ⟩ := hfcl_sph.surjOn (hv_mem i); exact ⟨⟨ζ, hζ⟩, hfζ⟩
  let w : Fin N → Circle := fun i ↦ Classical.choose (hw_ex i)
  have hfw : ∀ i, f_cl (w i : ℂ) = v i := fun i ↦ Classical.choose_spec (hw_ex i)
  have hw_inj : Injective w := fun i j hij ↦ hv (by rw [← hfw i, ← hfw j, hij])
  let Φ : ℂ → ℂ := logDeriv H
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball 0 1) := fun ζ hζ ↦
    (hH_an.deriv ζ hζ).div (hH_an ζ hζ) (hH_ne ζ hζ)
  let Q_in : ℂ → ℂ := fun ζ ↦ 1 - ζ * Φ ζ
  have hQin_an : AnalyticOnNhd ℂ Q_in (Metric.ball 0 1) := fun ζ hζ ↦
    analyticAt_const.sub (analyticAt_id.mul (hΦ_an ζ hζ))
  have hQin_eq_pre : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
      Q_in ζ = -(1 + ζ * preSchwarzian f ζ) := fun ζ hζ ↦ by
    have hp := (hH_pre ζ hζ).2
    have hlog : Φ ζ = preSchwarzian f ζ + 2 / ζ := by
      change logDeriv H ζ = preSchwarzian f ζ + 2 / ζ
      rw [hp]; ring
    have hζ0 : ζ ≠ 0 := hζ.2
    change 1 - ζ * Φ ζ = -(1 + ζ * preSchwarzian f ζ)
    rw [hlog, mul_add, mul_div_cancel₀ _ hζ0]
    ring
  have hchart_rel : ∀ (ζ₀ : ℂ), ‖ζ₀‖ = 1 → ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im →
      logDeriv (deriv (f ∘ localCayley ζ₀)) z =
        -(2 * I / (1 + z ^ 2)) * Q_in (localCayley ζ₀ z) - 2 * z / (1 + z ^ 2) := by
    intro ζ₀ hζ₀ z hz hzim
    obtain ⟨_, hne, hupper, _, _, _, hderiv, hlog, _⟩ := localCayley_props hζ₀
    have hγz := hupper z hz hzim
    have hf_an_z : AnalyticAt ℂ f (localCayley ζ₀ z) :=
      hfd.analyticOnNhd (isOpen_ball.sdiff isClosed_singleton) _ hγz
    have hdf_ne : deriv f (localCayley ζ₀ z) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hfd (isOpen_ball.sdiff isClosed_singleton) hfbij.injOn hγz
    have hγ_an : AnalyticAt ℂ (localCayley ζ₀) z :=
      (by fun_prop : AnalyticAt ℂ (fun u ↦ ζ₀ * (I - u)) z).div (by fun_prop) (hne z hz).1
    rw [TauCeti.logDeriv_deriv_comp hf_an_z hγ_an hdf_ne, (hderiv z hz).deriv, hlog z hz]
    have hpre_eq : logDeriv (deriv f) (localCayley ζ₀ z) = preSchwarzian f (localCayley ζ₀ z) := by
      rw [logDeriv_apply, preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hpre_eq]
    have hQ_val := hQin_eq_pre (localCayley ζ₀ z) hγz
    have hprod : (I + z) * (I - z) = -(1 + z ^ 2) := by
      calc
        (I + z) * (I - z) = I ^ 2 - z ^ 2 := by ring
        _ = -(1 + z ^ 2) := by rw [I_sq]; ring
    have h1z2 : 1 + z ^ 2 ≠ 0 := fun h0 ↦
      mul_ne_zero (hne z hz).1 (hne z hz).2.1 (by rw [hprod, h0, neg_zero])
    have hp_expr : localCayley ζ₀ z * preSchwarzian f (localCayley ζ₀ z) =
        -Q_in (localCayley ζ₀ z) - 1 := by
      rw [hQ_val]; ring
    have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)
    have h1 := (hne z hz).1; have h2 := (hne z hz).2.1
    have hmul_eq : preSchwarzian f (localCayley ζ₀ z) * (-2 * I * ζ₀ / (I + z) ^ 2) =
        (-Q_in (localCayley ζ₀ z) - 1) * (-2 * I / ((I + z) * (I - z))) := by
      calc
        preSchwarzian f (localCayley ζ₀ z) * (-2 * I * ζ₀ / (I + z) ^ 2) =
          (localCayley ζ₀ z * preSchwarzian f (localCayley ζ₀ z)) *
            (-2 * I / ((I + z) * (I - z))) := by
          nth_rw 2 [localCayley_apply]; field_simp [h1, h2, hζ₀_ne]
        _ = (-Q_in (localCayley ζ₀ z) - 1) * (-2 * I / ((I + z) * (I - z))) := by rw [hp_expr]
    have hterm2 : -2 / (I + z) = 2 * (I - z) / (1 + z ^ 2) := by
      calc
        -2 / (I + z) = -2 * (I - z) / ((I + z) * (I - z)) := by field_simp [h1, h2]
        _ = -2 * (I - z) / (-(1 + z ^ 2)) := by rw [hprod]
        _ = 2 * (I - z) / (1 + z ^ 2) := by field_simp [h1z2]
    rw [hmul_eq, hprod, hterm2]
    field_simp [h1z2]; ring
  let Q : ℂ → ℂ := fun ζ ↦
    if ‖ζ‖ < 1 then Q_in ζ
    else if 1 < ‖ζ‖ then -conj (Q_in (conj ζ)⁻¹)
    else limUnder (𝓝[Metric.ball 0 1] ζ) Q_in
  have hQ_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ Q ζ := fun ζ hζ ↦
    ((hQin_an ζ hζ).differentiableAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) fun u hu ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp hu) h)
  have hQ_ext : ∀ ζ : ℂ, 1 < ‖ζ‖ → DifferentiableAt ℂ Q ζ := fun ζ hζ ↦ by
    have hopen_ext : IsOpen {u : ℂ | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hinv_ball : (conj ζ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ hζ
    have hcongr : Q =ᶠ[𝓝 ζ] fun u ↦ -conj (Q_in (conj u)⁻¹) := by
      filter_upwards [hopen_ext.mem_nhds hζ] with u (hu : 1 < ‖u‖)
      dsimp [Q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hd_inner : DifferentiableAt ℂ (fun u : ℂ ↦ Q_in u⁻¹) (conj ζ) :=
      (hQin_an _ hinv_ball).differentiableAt.comp _ (differentiableAt_id.inv (by
        rw [map_ne_zero]; exact norm_ne_zero_iff.mp (by linarith)))
    have hd_conj : DifferentiableAt ℂ (fun u : ℂ ↦ -conj (Q_in (conj u)⁻¹)) ζ := by
      have hc := hd_inner.conj_conj
      rw [conj_conj] at hc
      exact hc.neg.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
    exact hd_conj.congr_of_eventuallyEq hcongr
  have hQ_sphere_of_chart : ∀ {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {r : ℝ} (hr1 : r < 1)
      {R_loc : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) (hzim : z.im = 0)
      (hR_cont : ContinuousAt R_loc z)
      (hR_upper : ∀ u ∈ Metric.ball (0 : ℂ) r, 0 < u.im → Q_in (localCayley ζ₀ u) = R_loc u),
      Q (localCayley ζ₀ z) = R_loc z := by
    intro ζ₀ hζ₀ r hr1 R_loc z hz hzim hR_cont hR_upper
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
    obtain ⟨_, _, _, _, hreal_c, _, _, _, _⟩ := localCayley_props hζ₀
    have hnorm1 : ‖localCayley ζ₀ z‖ = 1 := mem_sphere_zero_iff_norm.mp (hreal_c z hz1 hzim)
    simp only [Q, hnorm1, lt_self_iff_false, ↓reduceIte]
    have hneBot : (𝓝[Metric.ball 0 1] (localCayley ζ₀ z)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact sphere_subset_closedBall (hreal_c z hz1 hzim)
    let γ_inv := fun ζ : ℂ ↦ I * (ζ₀ - ζ) / (ζ₀ + ζ)
    obtain ⟨hden_z, hleft_z, hev_inv⟩ := localCayley_inv_prop hζ₀ hz1
    have hγ_inv_cont : ContinuousAt γ_inv (localCayley ζ₀ z) :=
      ((by fun_prop : ContinuousAt (fun ζ : ℂ ↦ I * (ζ₀ - ζ)) _).div (by fun_prop) hden_z)
    have hlim_inv : Tendsto γ_inv (𝓝[Metric.ball 0 1] (localCayley ζ₀ z)) (𝓝 z) := by
      have h1 := hγ_inv_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Metric.ball (0 : ℂ) 1))
      change γ_inv (localCayley ζ₀ z) = z at hleft_z
      rwa [hleft_z] at h1
    have hlim_Q : Tendsto Q_in (𝓝[Metric.ball 0 1] (localCayley ζ₀ z)) (𝓝 (R_loc z)) := by
      refine (hR_cont.tendsto.comp hlim_inv).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev_inv,
        hlim_inv.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin]
        with ζ hinv hγr (hζb : ζ ∈ Metric.ball (0 : ℂ) 1)
      obtain ⟨_, him, hrt⟩ := hinv hζb
      dsimp only [Function.comp_apply]
      rw [← hR_upper (γ_inv ζ) hγr him, hrt]
    exact hlim_Q.limUnder_eq
  have hchart_bridge : ∀ {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {r : ℝ} (hr1 : r < 1)
      (φ_loc : ℂ → ℂ) (hφ_diff : DifferentiableOn ℂ φ_loc (Metric.ball 0 r \ {0}))
      (hφ_conj : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, φ_loc (conj z) = conj (φ_loc z))
      (hφ_eq : EqOn φ_loc (logDeriv (deriv (f ∘ localCayley ζ₀)))
        (Metric.ball 0 r ∩ {z : ℂ | 0 < z.im})),
      let R_loc : ℂ → ℂ := fun z ↦ -((1 + z ^ 2) * φ_loc z + 2 * z) / (2 * I)
      ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, Q (localCayley ζ₀ z) = R_loc z := by
    intro ζ₀ hζ₀ r hr1 φ_loc hφ_diff hφ_conj hφ_eq R_loc z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz.1
    obtain ⟨_, hne_c, hupper_c, _, _, _, _, _, hnorm_iff⟩ := localCayley_props hζ₀
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have hR_upper : ∀ u ∈ Metric.ball (0 : ℂ) r, 0 < u.im → Q_in (localCayley ζ₀ u) = R_loc u :=
      fun u hu huim ↦ by
        have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr1.le hu
        have hrel := hchart_rel ζ₀ hζ₀ u hu1 huim
        rw [← hφ_eq ⟨hu, huim⟩] at hrel
        have h1u2 : 1 + u ^ 2 ≠ 0 := fun h0 ↦ by
          have hnorm1 : ‖u ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
          rw [norm_pow] at hnorm1; nlinarith [mem_ball_zero_iff.mp hu1, norm_nonneg u]
        dsimp [R_loc]; field_simp [h2I, h1u2] at hrel ⊢; linear_combination hrel
    rcases lt_trichotomy z.im 0 with hzim | hzim | hzim
    · have hcz_im : 0 < (conj z).im := by simpa using hzim
      have hcz_r : conj z ∈ Metric.ball (0 : ℂ) r := by simpa using hz.1
      have hinv_eq := localCayley_symm hζ₀ (ball_subset_ball hr1.le hcz_r)
      rw [conj_conj] at hinv_eq
      have hgt1 : 1 < ‖localCayley ζ₀ z‖ := (hnorm_iff z hz1).2.1.mpr hzim
      dsimp [Q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt1.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hgt1 h, hinv_eq, hR_upper (conj z) hcz_r hcz_im]
      dsimp [R_loc]; rw [hφ_conj z hz]
      simp only [map_div₀, map_neg, map_add, map_mul, map_one, map_pow, map_ofNat, conj_I,
        conj_conj]
      field_simp [h2I]
    · have hR_cont : ContinuousAt R_loc z :=
        ((((by fun_prop : ContinuousAt (fun u : ℂ ↦ 1 + u ^ 2) z).mul
          ((hφ_diff z hz).differentiableAt
            ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)).continuousAt).add
          (by fun_prop)).neg.div_const _)
      exact hQ_sphere_of_chart hζ₀ hr1 hz.1 hzim hR_cont hR_upper
    · dsimp [Q]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp (hupper_c z hz1 hzim).1) h]
      exact hR_upper z hz.1 hzim
  -- Step A: For every non-vertex `ζ₀ ∈ sphere 0 1 \ range w`, `Q` is differentiable at `ζ₀`.
  have hQ_sphere_diff : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) 1, ζ₀ ∉ Set.range (fun i ↦ (w i : ℂ)) →
      DifferentiableAt ℂ Q ζ₀ := by
    intro ζ₀ hζ₀_s hζ₀_nw
    have hζ₀ : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_s
    obtain ⟨h0_c, hne_c, hupper_c, hclosed_c, hreal_c, hinj_c, _, _, _⟩ := localCayley_props hζ₀
    have hnv : ∀ i, f_cl ζ₀ ≠ v i := fun i heq ↦
      hζ₀_nw ⟨i, (hfcl_inj ⟨sphere_subset_closedBall hζ₀_s,
        norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)⟩
        ⟨sphere_subset_closedBall (w i).2, Circle.coe_ne_zero (w i)⟩
        (heq.trans (hfw i).symm)).symm⟩
    obtain ⟨ρ_s, hρ_s, q_s, b_s, hb_s, hU_side⟩ := hside (f_cl ζ₀) (hfcl_sph.mapsTo hζ₀_s) hnv
    have hext_side := exterior_side_of_interior_side hb_s hU_side
    let F_loc : ℂ → ℂ := f_cl ∘ localCayley ζ₀
    have hFloc_cont : ContinuousOn F_loc (Metric.ball 0 1 ∩ {z : ℂ | 0 ≤ z.im}) :=
      hfcl_cont.comp ((by fun_prop : ContinuousOn (fun z ↦ ζ₀ * (I - z)) (Metric.ball 0 1)).div
        (by fun_prop) (fun z hz ↦ (hne_c z hz).1) |>.mono inter_subset_left)
        fun z hz ↦ hclosed_c z hz.1 hz.2
    obtain ⟨r₁, hr₁_pos, hball_r₁⟩ := Metric.continuousWithinAt_iff.mp
      (hFloc_cont 0 ⟨mem_ball_self zero_lt_one, by simp⟩) ρ_s hρ_s
    set r := min r₁ (1 / 2)
    have hr_pos : 0 < r := lt_min hr₁_pos (by norm_num)
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hball_symm : MapsTo (starRingEnd ℂ) (Metric.ball (0 : ℂ) r) (Metric.ball (0 : ℂ) r) :=
      fun z hz ↦ by simpa using hz
    have hFloc_eq_f : EqOn F_loc (f ∘ localCayley ζ₀) (Metric.ball 0 r ∩ {z : ℂ | 0 < z.im}) :=
      fun z hz ↦ hfcl_eq (hupper_c z (ball_subset_ball hr_lt1.le hz.1) hz.2)
    have hFloc_holo : DifferentiableOn ℂ F_loc (Metric.ball 0 r ∩ {z : ℂ | 0 < z.im}) :=
      ((hfd.comp (((by fun_prop : DifferentiableOn ℂ (fun u ↦ ζ₀ * (I - u))
        (Metric.ball 0 1)).div (by fun_prop) fun u hu ↦ (hne_c u hu).1).mono
          (inter_subset_left.trans (ball_subset_ball hr_lt1.le)))
        fun u hu ↦ hupper_c u (ball_subset_ball hr_lt1.le hu.1) hu.2)).congr hFloc_eq_f
    have hFloc_inj : InjOn F_loc (Metric.ball 0 1 ∩ {z : ℂ | 0 ≤ z.im}) :=
      hfcl_inj.comp (hinj_c.mono inter_subset_left) fun z hz ↦ hclosed_c z hz.1 hz.2
    have hline_loc : ∀ z ∈ Metric.ball (0 : ℂ) r, z.im = 0 →
        ((F_loc z - q_s) / (-b_s)).im = 0 := fun z hz hzim ↦ by
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr_lt1.le hz
      have hmem_ρ : F_loc z ∈ Metric.ball (f_cl ζ₀) ρ_s := by
        simpa [F_loc, h0_c] using
          hball_r₁ ⟨hz1, hzim.symm.le⟩ (ball_subset_ball (min_le_left _ _) hz)
      have him0 := TauCeti.im_div_eq_zero_of_mem_frontier hU_side hmem_ρ
        (hfcl_sph.mapsTo (hreal_c z hz1 hzim))
      rw [div_neg, neg_im, him0, neg_zero]
    have hside_loc : ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.im →
        0 < ((F_loc z - q_s) / (-b_s)).im := fun z hz hzim ↦ by
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr_lt1.le hz
      have hmem_ρ : F_loc z ∈ Metric.ball (f_cl ζ₀) ρ_s := by
        simpa [F_loc, h0_c] using hball_r₁ ⟨hz1, hzim.le⟩ (ball_subset_ball (min_le_left _ _) hz)
      exact (hext_side _ hmem_ρ).mp (by
        rw [hFloc_eq_f ⟨hz, hzim⟩]; exact hfbij.mapsTo (hupper_c z hz1 hzim))
    let φ_loc := logDeriv (deriv (TauCeti.lineSchwarzReflection 0 1 q_s (-b_s) F_loc))
    have hφ_diff : DifferentiableOn ℂ φ_loc (Metric.ball 0 r) :=
      TauCeti.differentiableOn_logDeriv_deriv_lineSchwarzReflection
        isOpen_ball hball_symm
        (hFloc_cont.mono (inter_subset_inter_left _ (ball_subset_ball hr_lt1.le)))
        hFloc_holo hline_loc hside_loc
        (hFloc_inj.mono (inter_subset_inter_left _ (ball_subset_ball hr_lt1.le)))
    have hφ_eq : EqOn φ_loc (logDeriv (deriv (f ∘ localCayley ζ₀)))
        (Metric.ball 0 r ∩ {z : ℂ | 0 < z.im}) := fun z hz ↦ by
      have h1 : φ_loc z = logDeriv (deriv F_loc) z :=
        TauCeti.eqOn_logDeriv_deriv_lineSchwarzReflection (neg_ne_zero.mpr hb_s) hz.2
      rw [h1]
      refine (logDeriv_congr_nhds ?_).eq_of_nhds
      exact (eventuallyEq_of_mem ((isOpen_ball.inter (isOpen_lt continuous_const
        Complex.continuous_im)).mem_nhds hz) hFloc_eq_f).deriv
    have hφ_conj : ∀ z ∈ Metric.ball (0 : ℂ) r, φ_loc (conj z) = conj (φ_loc z) := fun z hz ↦
      TauCeti.logDeriv_deriv_lineSchwarzReflection_conj z
    let R_loc : ℂ → ℂ := fun z ↦ -((1 + z ^ 2) * φ_loc z + 2 * z) / (2 * I)
    have hR_diff : DifferentiableAt ℂ R_loc 0 :=
      ((((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + z ^ 2) 0).mul
        ((hφ_diff 0 (mem_ball_self hr_pos)).differentiableAt (ball_mem_nhds 0 hr_pos))).add
        (by fun_prop)).neg.div_const _)
    have hR_upper : ∀ u ∈ Metric.ball (0 : ℂ) r, 0 < u.im → Q_in (localCayley ζ₀ u) = R_loc u :=
      fun u hu huim ↦ by
        have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr_lt1.le hu
        have hrel := hchart_rel ζ₀ hζ₀ u hu1 huim
        rw [← hφ_eq ⟨hu, huim⟩] at hrel
        have h1u2 : 1 + u ^ 2 ≠ 0 := fun h0 ↦ by
          have hnorm1 : ‖u ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
          rw [norm_pow] at hnorm1; nlinarith [mem_ball_zero_iff.mp hu1, norm_nonneg u]
        have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        dsimp [R_loc]; field_simp [h2I, h1u2] at hrel ⊢; linear_combination hrel
    have hR_punc := hchart_bridge hζ₀ hr_lt1 φ_loc (hφ_diff.mono sdiff_subset)
      (fun z hz ↦ hφ_conj z hz.1) hφ_eq
    have hR_zero : Q ζ₀ = R_loc 0 := by
      rw [← h0_c]
      exact hQ_sphere_of_chart hζ₀ hr_lt1 (mem_ball_self hr_pos) rfl
        hR_diff.continuousAt hR_upper
    let γ_inv := fun ζ : ℂ ↦ I * (ζ₀ - ζ) / (ζ₀ + ζ)
    obtain ⟨hden_0, hleft_0, _⟩ := localCayley_inv_prop hζ₀ (mem_ball_self zero_lt_one)
    have hden_ζ₀ : ζ₀ + ζ₀ ≠ 0 := by simpa [h0_c] using hden_0
    have hγ_inv_0 : γ_inv ζ₀ = 0 := by
      change γ_inv (localCayley ζ₀ 0) = 0 at hleft_0; rwa [h0_c] at hleft_0
    have hγ_inv_diff : DifferentiableAt ℂ γ_inv ζ₀ :=
      ((by fun_prop : DifferentiableAt ℂ (fun ζ : ℂ ↦ I * (ζ₀ - ζ)) ζ₀).div (by fun_prop) hden_ζ₀)
    have hQ_eq_ev : Q =ᶠ[𝓝 ζ₀] (R_loc ∘ γ_inv) := by
      filter_upwards [(isOpen_ne.preimage (by fun_prop : Continuous fun ζ ↦ ζ₀ + ζ)).mem_nhds
        hden_ζ₀, hγ_inv_diff.continuousAt.eventually (isOpen_ball.mem_nhds (by
        rw [hγ_inv_0]; exact mem_ball_self hr_pos))] with ζ hdenζ hγr
      have hrt : localCayley ζ₀ (γ_inv ζ) = ζ := localCayley_right_inv hζ₀ hdenζ
      dsimp only [Function.comp_apply]
      by_cases hγ0 : γ_inv ζ = 0
      · have hζ_eq : ζ = ζ₀ := by rw [← hrt, hγ0, h0_c]
        subst hζ_eq; rw [hR_zero, hγ_inv_0]
      · have hbr := hR_punc (γ_inv ζ) ⟨hγr, hγ0⟩
        rw [hrt] at hbr
        exact hbr
    have hR0_diff : DifferentiableAt ℂ R_loc (γ_inv ζ₀) := by rwa [hγ_inv_0]
    exact (hR0_diff.comp ζ₀ hγ_inv_diff).congr_of_eventuallyEq hQ_eq_ev
  -- Step B: At each vertex `w i`, compute the simple pole residue of `Q + 1`
  have hQ_res : ∀ i : Fin N,
      Tendsto (fun ζ ↦ (ζ - (w i : ℂ)) * (Q ζ + 1)) (𝓝[≠] (w i : ℂ))
        (𝓝 (-((w i : ℂ) * ((-e i : ℝ) : ℂ)))) := by
    intro i
    let ζ₀ := (w i : ℂ)
    have hζ₀ : ‖ζ₀‖ = 1 := Circle.norm_coe (w i)
    obtain ⟨h0_c, hne_c, hupper_c, hclosed_c, hreal_c, hinj_c, _, _, hnorm_iff⟩ :=
      localCayley_props hζ₀
    obtain ⟨ρ_c, hρ_c, b_c, hb_c, hU_c⟩ := hcorner i
    have hext_c := exterior_sector_of_interior_sector hb_c
      (by nlinarith [Real.pi_pos, (he i).1]) (by nlinarith [Real.pi_pos, (he i).2]) hU_c
    let F_loc : ℂ → ℂ := f_cl ∘ localCayley ζ₀
    have hFloc_cont : ContinuousOn F_loc (Metric.ball 0 1 ∩ {z : ℂ | 0 ≤ z.im}) :=
      hfcl_cont.comp ((by fun_prop : ContinuousOn (fun z ↦ ζ₀ * (I - z)) (Metric.ball 0 1)).div
        (by fun_prop) (fun z hz ↦ (hne_c z hz).1) |>.mono inter_subset_left)
        fun z hz ↦ hclosed_c z hz.1 hz.2
    have hFloc_inj : InjOn F_loc (Metric.ball 0 1 ∩ {z : ℂ | 0 ≤ z.im}) :=
      hfcl_inj.comp (hinj_c.mono inter_subset_left) fun z hz ↦ hclosed_c z hz.1 hz.2
    obtain ⟨r₁, hr₁_pos, hball_r₁⟩ := Metric.continuousWithinAt_iff.mp
      (hFloc_cont 0 ⟨mem_ball_self zero_lt_one, by simp⟩) ρ_c hρ_c
    let S_other : Set ℂ := Set.range (fun j : {j : Fin N // j ≠ i} ↦ (w j.1 : ℂ))
    have hS_closed : IsClosed S_other := (Set.finite_range _).isClosed
    have hζ₀_nmem : ζ₀ ∉ S_other := fun ⟨⟨j, hj⟩, hEq⟩ ↦
      hj (hw_inj (Circle.coe_injective hEq))
    obtain ⟨δ_w, hδ_w, hball_w⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl ζ₀ hζ₀_nmem
    obtain ⟨r₃, hr₃_pos, hball_r₃⟩ := Metric.continuousAt_iff.mp
      ((by fun_prop : ContinuousAt (fun z ↦ ζ₀ * (I - z)) 0).div
        (by fun_prop) (hne_c 0 (mem_ball_self zero_lt_one)).1) δ_w hδ_w
    set r := min (min r₁ r₃) (1 / 2)
    have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₃_pos) (by norm_num)
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hball_symm : MapsTo (starRingEnd ℂ) (Metric.ball (0 : ℂ) r) (Metric.ball (0 : ℂ) r) :=
      fun z hz ↦ by simpa using hz
    have hFloc_eq_f : EqOn F_loc (f ∘ localCayley ζ₀) (Metric.ball 0 r ∩ {z : ℂ | 0 < z.im}) :=
      fun z hz ↦ hfcl_eq (hupper_c z (ball_subset_ball hr_lt1.le hz.1) hz.2)
    have hFloc_holo : DifferentiableOn ℂ F_loc (Metric.ball 0 r ∩ {z : ℂ | 0 < z.im}) :=
      ((hfd.comp (((by fun_prop : DifferentiableOn ℂ (fun u ↦ ζ₀ * (I - u))
        (Metric.ball 0 1)).div (by fun_prop) fun u hu ↦ (hne_c u hu).1).mono
          (inter_subset_left.trans (ball_subset_ball hr_lt1.le)))
        fun u hu ↦ hupper_c u (ball_subset_ball hr_lt1.le hu.1) hu.2)).congr hFloc_eq_f
    have hγ_r_avoid : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ∀ j : Fin N,
        localCayley ζ₀ z ≠ (w j : ℂ) := fun z hz j heq ↦ by
      by_cases hij : j = i
      · subst hij
        exact hz.2 (hinj_c (ball_subset_ball hr_lt1.le hz.1) (mem_ball_self zero_lt_one)
          (heq.trans h0_c.symm))
      · have hmem_d : localCayley ζ₀ z ∈ Metric.ball ζ₀ δ_w := by
          simpa [localCayley_apply, h0_c] using hball_r₃
            (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz.1)
        exact hball_w hmem_d ⟨⟨j, hij⟩, heq.symm⟩
    have hQ_diff_loc : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0},
        DifferentiableAt ℂ Q (localCayley ζ₀ z) := fun z hz ↦ by
      have hz1 := ball_subset_ball hr_lt1.le hz.1
      rcases lt_trichotomy z.im 0 with hzim | hzim | hzim
      · exact hQ_ext _ ((hnorm_iff z hz1).2.1.mpr hzim)
      · exact hQ_sphere_diff _ (hreal_c z hz1 hzim) fun ⟨j, hj⟩ ↦ hγ_r_avoid z hz j hj.symm
      · exact hQ_ball _ (hupper_c z hz1 hzim).1
    let φ_loc : ℂ → ℂ := fun z ↦ -(2 * I * Q (localCayley ζ₀ z) + 2 * z) / (1 + z ^ 2)
    have h1z2_ne : ∀ z ∈ Metric.ball (0 : ℂ) r, 1 + z ^ 2 ≠ 0 := fun z hz h0 ↦ by
      have hz1 := ball_subset_ball hr_lt1.le hz
      have hnorm1 : ‖z ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      rw [norm_pow] at hnorm1; nlinarith [mem_ball_zero_iff.mp hz1, norm_nonneg z]
    have hφ_diff : DifferentiableOn ℂ φ_loc (Metric.ball 0 r \ {0}) := fun z hz ↦ by
      have hz1 := ball_subset_ball hr_lt1.le hz.1
      have hγ_diff : DifferentiableAt ℂ (localCayley ζ₀) z :=
        ((by fun_prop : DifferentiableAt ℂ (fun u ↦ ζ₀ * (I - u)) z).div (by fun_prop)
          (hne_c z hz1).1)
      have hQγ := (hQ_diff_loc z hz).comp z hγ_diff
      exact ((((hQγ.const_mul (2 * I)).add
        (by fun_prop : DifferentiableAt ℂ (fun u ↦ 2 * u) z)).neg.div
        (by fun_prop : DifferentiableAt ℂ (fun u ↦ 1 + u ^ 2) z)
        (h1z2_ne z hz.1)).differentiableWithinAt)
    have hQ_conj_im : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, z.im ≠ 0 →
        Q (localCayley ζ₀ (conj z)) = -conj (Q (localCayley ζ₀ z)) := fun z hz hzim ↦ by
      have hz1 := ball_subset_ball hr_lt1.le hz.1
      have hcz1 : conj z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz1
      rcases lt_or_gt_of_ne hzim with hneg | hpos
      · have hcz_pos : 0 < (conj z).im := by simpa using hneg
        have hlt : ‖localCayley ζ₀ (conj z)‖ < 1 := (hnorm_iff (conj z) hcz1).1.mpr hcz_pos
        have hgt : 1 < ‖localCayley ζ₀ z‖ := (hnorm_iff z hz1).2.1.mpr hneg
        have hsym := localCayley_symm hζ₀ hcz1
        rw [conj_conj] at hsym
        dsimp [Q]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h, hsym, map_neg, conj_conj, neg_neg]
      · have hcz_neg : (conj z).im < 0 := by simpa using hpos
        have hgt : 1 < ‖localCayley ζ₀ (conj z)‖ := (hnorm_iff (conj z) hcz1).2.1.mpr hcz_neg
        have hlt : ‖localCayley ζ₀ z‖ < 1 := (hnorm_iff z hz1).1.mpr hpos
        have hsym := localCayley_symm hζ₀ hz1
        dsimp [Q]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hsym]
    have hφ_conj_im : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, z.im ≠ 0 →
        φ_loc (conj z) = conj (φ_loc z) := fun z hz hzim ↦ by
      dsimp [φ_loc]
      rw [hQ_conj_im z hz hzim]
      simp only [map_div₀, map_neg, map_add, map_mul, map_one, map_pow, map_ofNat, conj_I]
      have hc := h1z2_ne (conj z) (hball_symm hz.1)
      field_simp [hc]
    have hφ_conj : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, φ_loc (conj z) = conj (φ_loc z) :=
      fun z hz ↦ by
        by_cases hzim : z.im = 0
        · have hpunc_open : IsOpen (Metric.ball (0 : ℂ) r \ {0}) :=
            isOpen_ball.sdiff isClosed_singleton
          have hlim_z : Tendsto (fun t : ℝ ↦ z + (t : ℂ) * I) (𝓝[>] 0) (𝓝 z) := by
            have hc : Continuous fun t : ℝ ↦ z + (t : ℂ) * I := by fun_prop
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          have hz_ne : z ≠ 0 := hz.2
          have hcz : conj z ∈ Metric.ball (0 : ℂ) r \ {0} :=
            ⟨hball_symm hz.1, by simp [hz_ne]⟩
          have hcont_l : ContinuousAt (fun u ↦ φ_loc (conj u)) z :=
            ((hφ_diff _ hcz).differentiableAt (hpunc_open.mem_nhds hcz)).continuousAt.comp
              continuous_conj.continuousAt
          have hcont_r : ContinuousAt (fun u ↦ conj (φ_loc u)) z :=
            continuous_conj.continuousAt.comp
              ((hφ_diff _ hz).differentiableAt (hpunc_open.mem_nhds hz)).continuousAt
          refine tendsto_nhds_unique (hcont_l.tendsto.comp hlim_z)
            ((hcont_r.tendsto.comp hlim_z).congr' ?_)
          filter_upwards [hlim_z.eventually (hpunc_open.mem_nhds hz), self_mem_nhdsWithin]
            with t htb (ht0 : 0 < t)
          exact (hφ_conj_im _ htb (by simp [hzim, ht0.ne'])).symm
        · exact hφ_conj_im z hz hzim
    have hφ_eq : EqOn φ_loc (logDeriv (deriv F_loc))
        (UpperHalfPlane.upperHalfPlaneSet ∩ Metric.ball 0 r) := fun z ⟨hzim, hzb⟩ ↦ by
      have hz_im : 0 < z.im := hzim
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr_lt1.le hzb
      have hlog_eq : logDeriv (deriv F_loc) z = logDeriv (deriv (f ∘ localCayley ζ₀)) z := by
        refine (logDeriv_congr_nhds ?_).eq_of_nhds
        exact (eventuallyEq_of_mem ((isOpen_ball.inter (isOpen_lt continuous_const
          Complex.continuous_im)).mem_nhds ⟨hzb, hz_im⟩) hFloc_eq_f).deriv
      rw [hlog_eq, hchart_rel ζ₀ hζ₀ z hz1 hz_im]
      dsimp [φ_loc, Q]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp (hupper_c z hz1 hz_im).1) h]
      have h1z2 := h1z2_ne z hzb
      field_simp [h1z2]; ring
    have hfcl_ζ₀ : f_cl ζ₀ = v i := hfw i
    have hFloc_0 : F_loc ((0 : ℝ) : ℂ) = v i := by simp [F_loc, h0_c, hfcl_ζ₀]
    have hsector : ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.im →
        |((F_loc z - F_loc ((0 : ℝ) : ℂ)) / (-b_c)).arg| < (1 - e i) * Real.pi / 2 :=
      fun z hz hzim ↦ by
        have hz1 := ball_subset_ball hr_lt1.le hz
        have hmem_ρ : F_loc z ∈ Metric.ball (v i) ρ_c := by
          have hb1 := hball_r₁ ⟨hz1, hzim.le⟩
            (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
          simpa [F_loc, h0_c, hfcl_ζ₀] using hb1
        have hne_v : F_loc z ≠ v i := fun heq ↦
          (not_lt.mpr (le_of_eq rfl))
            (show 0 < (0 : ℂ).im from
              (congrArg Complex.im (hFloc_inj ⟨hz1, hzim.le⟩
                ⟨mem_ball_self zero_lt_one, by simp⟩
                (heq.trans (by simp [F_loc, h0_c, hfcl_ζ₀])))) ▸ hzim)
        rw [hFloc_0, show (1 - e i) * Real.pi / 2 = Real.pi - (e i + 1) * Real.pi / 2 by ring]
        exact (hext_c _ hmem_ρ hne_v).mp (by
          rw [hFloc_eq_f ⟨hz, hzim⟩]; exact hfbij.mapsTo (hupper_c z hz1 hzim))
    have hrays : ∀ z ∈ Metric.ball (0 : ℂ) r, z.im = 0 → F_loc z ≠ F_loc ((0 : ℝ) : ℂ) →
        |((F_loc z - F_loc ((0 : ℝ) : ℂ)) / (-b_c)).arg| = (1 - e i) * Real.pi / 2 :=
      fun z hz hzim hne_v ↦ by
        rw [hFloc_0] at hne_v ⊢
        have hz1 := ball_subset_ball hr_lt1.le hz
        have hmem_ρ : F_loc z ∈ Metric.ball (v i) ρ_c := by
          have hb1 := hball_r₁ ⟨hz1, hzim.symm.le⟩
            (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
          simpa [F_loc, h0_c, hfcl_ζ₀] using hb1
        have hint_arg := TauCeti.abs_arg_div_eq_of_mem_frontier isOpen_ball hU_c hmem_ρ hne_v
          (hfcl_sph.mapsTo (hreal_c z hz1 hzim))
        have hu_ne : (F_loc z - v i) / b_c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne_v) hb_c
        have hsum_arg : |((F_loc z - v i) / (-b_c)).arg| + |((F_loc z - v i) / b_c).arg| =
            Real.pi := by
          simpa [div_neg] using abs_arg_neg_add_abs_arg hu_ne
        linarith
    have hres_z : Tendsto (fun z : ℂ ↦ z * φ_loc z) (𝓝[≠] (0 : ℂ)) (𝓝 ((-e i : ℝ) : ℂ)) := by
      have h0_mem : (((0 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) r := by
        rw [Complex.ofReal_zero]; exact mem_ball_self (x := (0 : ℂ)) hr_pos
      have hsec := TauCeti.tendsto_sub_mul_nhdsNE_of_sector (x := (0 : ℝ)) (r := r)
        (β := 1 - e i) (Ω := Metric.ball (0 : ℂ) r) (b := -b_c)
        hr_pos (by simpa [Complex.ofReal_zero] using hφ_diff)
        (by simpa [Complex.ofReal_zero] using hφ_conj) hφ_eq
        ⟨by linarith [(he i).2], by linarith [(he i).1]⟩ isOpen_ball hball_symm h0_mem
        (hFloc_cont.mono (inter_subset_inter_left _ (ball_subset_ball hr_lt1.le)))
        hFloc_holo (hFloc_inj.mono (inter_subset_inter_left _ (ball_subset_ball hr_lt1.le)))
        hsector hrays
      simpa [sub_zero, show ((1 - e i : ℝ) : ℂ) - 1 = ((-e i : ℝ) : ℂ) by push_cast; ring]
        using hsec
    let γ_inv := fun ζ : ℂ ↦ I * (ζ₀ - ζ) / (ζ₀ + ζ)
    obtain ⟨hden_0, hleft_0, _⟩ := localCayley_inv_prop hζ₀ (mem_ball_self zero_lt_one)
    have hden_ζ₀ : ζ₀ + ζ₀ ≠ 0 := by simpa [h0_c] using hden_0
    have hγ_inv_0 : γ_inv ζ₀ = 0 := by
      change γ_inv (localCayley ζ₀ 0) = 0 at hleft_0; rwa [h0_c] at hleft_0
    have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)
    have hγ_inv_cont : ContinuousAt γ_inv ζ₀ :=
      ((by fun_prop : ContinuousAt (fun ζ : ℂ ↦ I * (ζ₀ - ζ)) ζ₀).div (by fun_prop) hden_ζ₀)
    have hγ_tendsto_ne : Tendsto γ_inv (𝓝[≠] ζ₀) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0_t := hγ_inv_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {ζ₀}ᶜ))
        rwa [hγ_inv_0] at h0_t
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage (by fun_prop :
          Continuous fun ζ ↦ ζ₀ + ζ)).mem_nhds hden_ζ₀), self_mem_nhdsWithin] with ζ hdenζ hζne
        exact div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr (Ne.symm hζne))) hdenζ
    have hlim_zφ := hres_z.comp hγ_tendsto_ne
    have hlim_γ0 : Tendsto γ_inv (𝓝[≠] ζ₀) (𝓝 0) :=
      hγ_tendsto_ne.mono_right nhdsWithin_le_nhds
    have hlim_den : Tendsto (fun ζ : ℂ ↦ ζ₀ + ζ) (𝓝[≠] ζ₀) (𝓝 (2 * ζ₀)) := by
      have hc : ContinuousAt (fun ζ : ℂ ↦ ζ₀ + ζ) ζ₀ := by fun_prop
      simpa [two_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have hcomb := (((((tendsto_const_nhds (x := (1 : ℂ)).add (hlim_γ0.pow 2)).mul hlim_zφ).add
      (hlim_γ0.pow 2 |>.const_mul 2)).neg.div_const (2 * I)).add
      hlim_γ0).mul (hlim_den.div_const (-I))
    have hval : (-(((1 : ℂ) + 0 ^ 2) * ((-e i : ℝ) : ℂ) + 2 * 0 ^ 2) / (2 * I) + 0) *
        (2 * ζ₀ / (-I)) = -(ζ₀ * ((-e i : ℝ) : ℂ)) := by
      field_simp [h2I, I_ne_zero]
      rw [I_sq]; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hlim_γ0.eventually (isOpen_ball.mem_nhds (mem_ball_self hr_pos)),
      nhdsWithin_le_nhds ((isOpen_ne.preimage (by fun_prop :
        Continuous fun ζ ↦ ζ₀ + ζ)).mem_nhds hden_ζ₀), self_mem_nhdsWithin]
      with ζ hγr hdenζ hζne
    have hγne : γ_inv ζ ≠ 0 :=
      div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr (Ne.symm hζne))) hdenζ
    have hrt : localCayley ζ₀ (γ_inv ζ) = ζ := localCayley_right_inv hζ₀ hdenζ
    have hQ_expr : Q ζ = -((1 + (γ_inv ζ) ^ 2) * φ_loc (γ_inv ζ) + 2 * γ_inv ζ) / (2 * I) := by
      have h1z2 := h1z2_ne (γ_inv ζ) hγr
      dsimp [φ_loc]; rw [hrt]; field_simp [h1z2, h2I]; ring
    have hdiff_ζ : ζ - ζ₀ = γ_inv ζ * ((ζ₀ + ζ) / (-I)) := by
      have hden0 : ζ₀ + ζ ≠ 0 := hdenζ
      calc
        ζ - ζ₀ = I * ((ζ₀ - ζ) / (-I)) := by field_simp [I_ne_zero]; ring
        _ = I * (((ζ₀ - ζ) / (ζ₀ + ζ)) * ((ζ₀ + ζ) / (-I))) := by
          rw [div_mul_div_comm, mul_comm (ζ₀ + ζ) (-I), mul_div_mul_right _ _ hden0]
        _ = γ_inv ζ * ((ζ₀ + ζ) / (-I)) := by dsimp [γ_inv]; ring
    dsimp only [Function.comp_apply]
    rw [hQ_expr, hdiff_ζ]
    field_simp [hγne, h2I, I_ne_zero]
  -- Step C: Partial fractions on `(S_fin : Set ℂ)ᶜ` via `eqOn_sum_div_sub_of_tendsto`
  let S : Set ℂ := Set.range (fun i : Fin N ↦ (w i : ℂ))
  have hS_fin : S.Finite := Set.finite_range _
  let S_fin : Finset ℂ := hS_fin.toFinset
  have hS_coe : (S_fin : Set ℂ) = S := hS_fin.coe_toFinset
  have hQ1_diff : DifferentiableOn ℂ (fun ζ ↦ Q ζ + 1) (S_fin : Set ℂ)ᶜ := fun ζ hζS ↦ by
    rw [hS_coe] at hζS
    refine ((?_ : DifferentiableAt ℂ Q ζ).add (differentiableAt_const 1)).differentiableWithinAt
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · exact hQ_ball ζ (mem_ball_zero_iff.mpr hlt)
    · exact hQ_sphere_diff ζ (mem_sphere_zero_iff_norm.mpr heq) hζS
    · exact hQ_ext ζ hgt
  have hQin_0 : Q_in 0 = 1 := by simp [Q_in]
  have hQ1_cobounded : Tendsto (fun ζ ↦ Q ζ + 1) (cobounded ℂ) (𝓝 0) := by
    have hinv_tendsto : Tendsto (fun ζ : ℂ ↦ (conj ζ)⁻¹) (cobounded ℂ) (𝓝 0) := by
      refine tendsto_inv₀_cobounded.comp ?_
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [Complex.norm_conj] using tendsto_norm_cobounded_atTop (E := ℂ)
    have hcont0 : ContinuousAt (fun u : ℂ ↦ -conj (Q_in u) + 1) 0 :=
      (continuous_conj.continuousAt.comp (hQin_an 0 (mem_ball_self zero_lt_one)).continuousAt
        |>.neg).add continuousAt_const
    have hlim0 : Tendsto (fun ζ : ℂ ↦ -conj (Q_in (conj ζ)⁻¹) + 1) (cobounded ℂ) (𝓝 0) := by
      have h0 := hcont0.tendsto.comp hinv_tendsto
      change Tendsto (fun ζ : ℂ ↦ -conj (Q_in (conj ζ)⁻¹) + 1) (cobounded ℂ)
        (𝓝 (-conj (Q_in 0) + 1)) at h0
      rwa [hQin_0, map_one, neg_add_cancel] at h0
    refine hlim0.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (Filter.eventually_gt_atTop 1)]
      with ζ (hgt : 1 < ‖ζ‖)
    dsimp [Q]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
  let resMap : ℂ → ℂ := fun s ↦
    if h : s ∈ S then -(s * ((-e (Classical.choose h) : ℝ) : ℂ)) else 0
  have hresMap_w : ∀ i : Fin N, resMap (w i : ℂ) = -((w i : ℂ) * ((-e i : ℝ) : ℂ)) := fun i ↦ by
    have hmem : (w i : ℂ) ∈ S := ⟨i, rfl⟩
    dsimp [resMap]
    rw [dite_eq_left hmem]
    have hij : Classical.choose hmem = i :=
      hw_inj (Circle.coe_injective (Classical.choose_spec hmem))
    rw [hij]
  have hpf := TauCeti.Contour.eqOn_sum_div_sub_of_tendsto (c := resMap) hQ1_diff
    (fun s hs ↦ by
      have hsS : s ∈ S := hS_fin.mem_toFinset.mp hs
      obtain ⟨i, rfl⟩ := hsS
      rw [hresMap_w i]
      exact hQ_res i)
    hQ1_cobounded
  have hsum_reindex : ∀ ζ : ℂ,
      (∑ s ∈ S_fin, resMap s / (ζ - s)) =
        ∑ i : Fin N, (-((w i : ℂ) * ((-e i : ℝ) : ℂ))) / (ζ - (w i : ℂ)) := fun ζ ↦ by
    symm
    refine Finset.sum_bij (fun i _ ↦ (w i : ℂ))
      (fun i _ ↦ hS_fin.mem_toFinset.mpr ⟨i, rfl⟩)
      (fun i _ j _ hij ↦ hw_inj (Circle.coe_injective hij))
      (fun s hs ↦ by
        obtain ⟨i, rfl⟩ := hS_fin.mem_toFinset.mp hs
        exact ⟨i, Finset.mem_univ i, rfl⟩)
      (fun i _ ↦ by rw [hresMap_w i])
  have hΦ_eq_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      Φ ζ = ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (ζ - (w i : ℂ)) := by
    have hΦ_punc : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
        Φ ζ = ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (ζ - (w i : ℂ)) := fun ζ ⟨hζb, hζ0⟩ ↦ by
      have hζS : ζ ∉ S := fun ⟨i, hi⟩ ↦ by
        have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζb
        rw [← hi, Circle.norm_coe] at h1; exact lt_irrefl 1 h1
      have hQ_eq := hpf (by rwa [hS_coe])
      dsimp only at hQ_eq
      rw [hsum_reindex ζ, show Q ζ = Q_in ζ from
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp hζb) h] at hQ_eq
      have hζΦ : ζ * Φ ζ = 2 + ∑ i : Fin N, ((w i : ℂ) * ((-e i : ℝ) : ℂ)) / (ζ - (w i : ℂ)) := by
        have hsub : Q_in ζ + 1 = 2 - ζ * Φ ζ := by dsimp [Q_in]; ring
        rw [hsub] at hQ_eq
        have hneg_sum : (∑ i : Fin N, (-((w i : ℂ) * ((-e i : ℝ) : ℂ))) / (ζ - (w i : ℂ))) =
            -(∑ i : Fin N, ((w i : ℂ) * ((-e i : ℝ) : ℂ)) / (ζ - (w i : ℂ))) := by
          simp_rw [neg_div, Finset.sum_neg_distrib]
        rw [hneg_sum] at hQ_eq
        linear_combination -hQ_eq
      have hsum_cast : (2 : ℂ) = ∑ i : Fin N, ((-e i : ℝ) : ℂ) := by
        exact_mod_cast hsum_ext.symm
      have halg : (2 : ℂ) + ∑ i : Fin N, ((w i : ℂ) * ((-e i : ℝ) : ℂ)) / (ζ - (w i : ℂ)) =
          ζ * ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (ζ - (w i : ℂ)) := by
        rw [hsum_cast, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne_i : ζ - (w i : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ hζS ⟨i, heq.symm⟩
        field_simp [hne_i]; ring
      exact mul_left_cancel₀ hζ0 (hζΦ.trans halg)
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · have hcont_l : ContinuousAt Φ 0 := (hΦ_an 0 (mem_ball_self zero_lt_one)).continuousAt
      have hcont_r : ContinuousAt (fun u : ℂ ↦ ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (u - (w i : ℂ)))
          0 := by
        have hne0 : ∀ i : Fin N, (0 : ℂ) - (w i : ℂ) ≠ 0 := fun i ↦ by
          simp [Circle.coe_ne_zero (w i)]
        fun_prop (disch := exact hne0 _)
      have hlim_l : Tendsto Φ (𝓝[≠] 0) (𝓝 (Φ 0)) := hcont_l.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_r : Tendsto (fun u : ℂ ↦ ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (u - (w i : ℂ)))
          (𝓝[≠] 0) (𝓝 (∑ i : Fin N, ((-e i : ℝ) : ℂ) / ((0 : ℂ) - (w i : ℂ)))) :=
        hcont_r.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique hlim_l (hlim_r.congr' ?_)
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one), self_mem_nhdsWithin]
        with u hub hu0
      exact (hΦ_punc u ⟨hub, hu0⟩).symm
    · exact hΦ_punc ζ ⟨hζ, hζ0⟩
  have hΦ0 : Φ 0 = 0 := by dsimp [Φ]; rw [logDeriv_apply, hdH0, zero_div]
  have hsum_div_w : ∑ i : Fin N, ((-e i : ℝ) : ℂ) / (w i : ℂ) = 0 := by
    have h0 := (hΦ_eq_sum 0 (mem_ball_self zero_lt_one)).symm.trans hΦ0
    have hneg : (∑ i : Fin N, ((-e i : ℝ) : ℂ) / ((0 : ℂ) - (w i : ℂ))) =
        -(∑ i : Fin N, ((-e i : ℝ) : ℂ) / (w i : ℂ)) := by
      simp_rw [zero_sub, div_neg, Finset.sum_neg_distrib]
    rw [hneg, neg_eq_zero] at h0
    exact h0
  refine ⟨w, hw_inj, hsum_ext, hsum_div_w, fun ζ hζ ↦ ?_⟩
  rw [(hH_pre ζ hζ).2]
  exact congrArg ((-2 / ζ) + ·) (hΦ_eq_sum ζ hζ.1)

end ExteriorPolygon

end Papers.arxiv_2510_20065
