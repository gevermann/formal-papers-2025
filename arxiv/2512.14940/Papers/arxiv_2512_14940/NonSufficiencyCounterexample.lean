module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Korman, Yi Li, "Nonlinear
   oscillators at resonance with periodic forcing", arXiv:2512.14940,
   https://arxiv.org/abs/2512.14940v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14940.KormanLiExistence
public import Papers.arxiv_2512_14940.LazerLeachExistence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Sufficiency of the Combined Resonance Condition (`\lbl{prop:20}`)

This module formalizes Proposition 2 (`\lbl{prop:20}`) from Philip Korman and Yi Li,
*"Nonlinear oscillators at resonance with periodic forcing"* (`arXiv:2512.14940v1`,
*Quarterly of Applied Mathematics* 2025, Vol. 83, No. 3, 573–579): under the standing asymptotic
assumptions (`\lbl{2}`) and (`\lbl{2.1}`), the combined necessary condition
`√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))` (`\lbl{3}`) is **not** sufficient for
the existence of a `2π`-periodic classical solution of `x'' + f(x)x' + g(x) + n^2 x = e(t)`
(`\lbl{1}`).

Following Korman and Li's proof (`\lbl{n1}`–`\lbl{n5}`), we test pure harmonic forcings
`e_n(t) = E_n cos(nt)` with `E_n π = 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞)) - ε`
(`0 < ε < g(+∞) - g(-∞)`).
If `2π`-periodic solutions `x_n` existed for all large `n`, the resonant integral identity forces
`∫_0^{2π} F(x_n(t)) sin(nt) dt → 2(F(+∞) - F(-∞))`, which drives `g(x_n(t))` to the sign-step
profile `g(+∞) 1_{sin(nt) > 0} + g(-∞) 1_{sin(nt) < 0}` in `L^1(0, 2π)` and forces
`∫_0^{2π} g(x_n(t)) cos(nt) dt → 0`, contradicting Theorem 1.2 (`\lbl{thm:2}`) for
`x_n'' + f(x_n) x_n' + n^2 x_n = e_n(t) - g(x_n(t))`.

## Main declarations

- `Papers.arxiv_2512_14940.prop_condition_not_sufficient`: for any continuous `f, g` satisfying
  (`\lbl{2}`) and (`\lbl{2.1}`), there exist `n ≥ 1` and continuous `2π`-periodic `e(t) = E cos(nt)`
  with `√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))` such that (`\lbl{1}`) admits no
  `2π`-periodic classical solution (Proposition 2, `\lbl{prop:20}`).

## Source correspondence

- Source file: `harmonic-new9.tex` (`arXiv:2512.14940v1`).
- Section 1, Proposition 2 (`\lbl{prop:20}`) and Section 2, Eqs. `(2.3)`–`(2.8)`
  (`\lbl{n1}`–`\lbl{n5}`): `prop_condition_not_sufficient`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology

namespace Papers.arxiv_2512_14940

private lemma integral_cos_mul_sin_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) = 0 := by
  have hrew : ∀ t : ℝ, Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) =
      (1 / 2 : ℝ) * Real.sin (((2 * n : ℕ) : ℝ) * t) := fun t ↦ by
    have h2 : ((2 * n : ℕ) : ℝ) * t = 2 * ((n : ℝ) * t) := by push_cast; ring
    rw [h2, Real.sin_two_mul]
    ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have hm_ne : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -Real.cos (((2 * n : ℕ) : ℝ) * x) / ((2 * n : ℕ) : ℝ))
        (Real.sin (((2 * n : ℕ) : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ ((2 * n : ℕ) : ℝ) * x) (((2 * n : ℕ) : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (((2 * n : ℕ) : ℝ))
    refine (((HasDerivAt.comp t (Real.hasDerivAt_cos _) h1).neg).div_const _).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos : Real.cos (((2 * n : ℕ) : ℝ) * (2 * Real.pi)) = 1 :=
    Real.cos_nat_mul_two_pi (2 * n)
  rw [hcos]
  simp

private lemma integral_periodic_nat_mul {h : ℝ → ℝ}
    (hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b)
    (hh_per : Function.Periodic h (2 * Real.pi)) (n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h ((n : ℝ) * t) =
      if n = 0 then 2 * Real.pi * h 0 else ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [intervalIntegral.integral_const]
  · simp only [hn, ↓reduceIte]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcomp := intervalIntegral.integral_comp_mul_left (f := h) (a := (0 : ℝ))
      (b := 2 * Real.pi) hnR
    rw [mul_zero] at hcomp
    have hsum : ∀ k : ℕ, ∫ u in (0 : ℝ)..((k : ℝ) * (2 * Real.pi)), h u =
        (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
        rw [hstep, ← intervalIntegral.integral_add_adjacent_intervals (hh_int _ _) (hh_int _ _), ih]
        have hshift := intervalIntegral.integral_comp_add_right (f := h)
          (a := (0 : ℝ)) (b := 2 * Real.pi) ((k : ℝ) * (2 * Real.pi))
        rw [zero_add, add_comm (2 * Real.pi)] at hshift
        have hper_k : (fun t ↦ h (t + (k : ℝ) * (2 * Real.pi))) = h := by
          ext t
          exact hh_per.nat_mul k t
        rw [hper_k] at hshift
        rw [hshift]
        push_cast
        ring
    rw [hcomp, smul_eq_mul, hsum n]
    field_simp

private noncomputable def signStep (a b s : ℝ) : ℝ :=
  if 0 < s then a else if s < 0 then b else 0

private lemma integral_signStep_sin_mul_cos_two_pi {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), signStep a b (Real.sin ((n : ℝ) * t)) * Real.cos ((n : ℝ) * t) =
      0 := by
  let H : ℝ → ℝ := fun u ↦ signStep a b (Real.sin u) * Real.cos u
  have hH_bnd : ∀ u : ℝ, |H u| ≤ |a| + |b| := fun u ↦ by
    dsimp only [H, signStep]
    rw [abs_mul]
    have hs : |if 0 < Real.sin u then a else if Real.sin u < 0 then b else 0| ≤ |a| + |b| := by
      split_ifs <;> linarith [abs_nonneg a, abs_nonneg b, (abs_zero : |(0 : ℝ)| = 0)]
    calc |if 0 < Real.sin u then a else if Real.sin u < 0 then b else 0| * |Real.cos u|
      _ ≤ (|a| + |b|) * 1 := mul_le_mul hs (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = |a| + |b| := mul_one _
  have hH_meas : Measurable H := by
    dsimp only [H, signStep]
    refine Measurable.mul ?_ Real.measurable_cos
    exact Measurable.ite (measurableSet_lt measurable_const Real.measurable_sin)
      measurable_const (Measurable.ite (measurableSet_lt Real.measurable_sin measurable_const)
        measurable_const measurable_const)
  have hH_int : ∀ x y : ℝ, IntervalIntegrable H volume x y := by
    intro x y
    rw [intervalIntegrable_iff]
    exact MeasureTheory.Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hH_meas.aestronglyMeasurable (ae_of_all _ hH_bnd)
  have hH_per : Function.Periodic H (2 * Real.pi) := fun u ↦ by
    dsimp only [H]; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hnat := integral_periodic_nat_mul hH_int hH_per n
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at hnat
  change ∫ t in (0 : ℝ)..(2 * Real.pi), H ((n : ℝ) * t) = 0
  rw [hnat, ← intervalIntegral.integral_add_adjacent_intervals (hH_int 0 Real.pi)
    (hH_int Real.pi (2 * Real.pi))]
  have hI1 : ∫ u in (0 : ℝ)..Real.pi, H u = ∫ u in (0 : ℝ)..Real.pi, a * Real.cos u := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    simp [H, signStep, hsin]
  have hI2 : ∫ u in Real.pi..(2 * Real.pi), H u =
      ∫ u in Real.pi..(2 * Real.pi), b * Real.cos u := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsin : Real.sin u < 0 := by
      have hsub : Real.sin u = -Real.sin (u - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      have hpos : 0 < Real.sin (u - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
      linarith
    have hnot : ¬(0 < Real.sin u) := not_lt.mpr (le_of_lt hsin)
    simp [H, signStep, hnot, hsin]
  rw [hI1, hI2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcos_int (x y : ℝ) : ∫ u in x..y, Real.cos u = Real.sin y - Real.sin x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ Real.hasDerivAt_sin u)
      (Real.continuous_cos.intervalIntegrable x y)
  rw [hcos_int, hcos_int]
  simp

private noncomputable def triBump (η s : ℝ) : ℝ := max (0 : ℝ) (1 - |s| / (2 * η))

private lemma triBump_nonneg (η s : ℝ) : 0 ≤ triBump η s := le_max_left _ _

private lemma triBump_le_one {η : ℝ} (hη : 0 < η) (s : ℝ) : triBump η s ≤ 1 := by
  dsimp only [triBump]
  refine max_le zero_le_one ?_
  have : 0 ≤ |s| / (2 * η) := div_nonneg (abs_nonneg s) (by positivity)
  linarith

private lemma integral_triBump_quarter {η : ℝ} (hη : 0 < η) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), triBump η (Real.sin u) ≤ Real.pi * η := by
  have hcont : Continuous (fun u : ℝ ↦ triBump η (Real.sin u)) :=
    continuous_const.max (continuous_const.sub
      (Real.continuous_sin.abs.div_const (2 * η)))
  let c : ℝ := min (Real.pi * η) (Real.pi / 2)
  have hc0 : 0 ≤ c := le_min (by positivity) (by linarith [Real.pi_pos])
  have hc_le : c ≤ Real.pi / 2 := min_le_right _ _
  have hc_le_piη : c ≤ Real.pi * η := min_le_left _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c (Real.pi / 2))]
  have h1 : ∫ u in (0 : ℝ)..c, triBump η (Real.sin u) ≤ ∫ _ in (0 : ℝ)..c, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hc0 (hcont.intervalIntegrable 0 c)
      intervalIntegrable_const fun u _ ↦ triBump_le_one hη _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  have h2 : ∫ u in c..(Real.pi / 2), triBump η (Real.sin u) ≤ 0 := by
    by_cases hpiη : Real.pi * η ≤ Real.pi / 2
    · have hmono : ∫ u in c..(Real.pi / 2), triBump η (Real.sin u) ≤
          ∫ _ in c..(Real.pi / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on hc_le (hcont.intervalIntegrable c (Real.pi / 2))
          intervalIntegrable_const fun u hu ↦ ?_
        have hc_eq : c = Real.pi * η := min_eq_left hpiη
        have hu_ge : Real.pi * η ≤ u := hc_eq ▸ hu.1
        have hsin_ge : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin (by linarith) hu.2
        have hsin_pos : 0 ≤ Real.sin u :=
          le_trans (mul_nonneg (by positivity) (by linarith)) hsin_ge
        have hdiv_ge : 1 ≤ |Real.sin u| / (2 * η) := by
          rw [abs_of_nonneg hsin_pos, one_le_div (by positivity)]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          calc 2 * η = 2 / Real.pi * (Real.pi * η) := by field_simp
            _ ≤ 2 / Real.pi * u := mul_le_mul_of_nonneg_left hu_ge (by positivity)
            _ ≤ Real.sin u := hsin_ge
        dsimp only [triBump]
        exact max_le le_rfl (by linarith)
      rw [intervalIntegral.integral_zero] at hmono
      exact hmono
    · push Not at hpiη
      have hc_eq : c = Real.pi / 2 := min_eq_right (le_of_lt hpiη)
      rw [hc_eq, intervalIntegral.integral_same]
  linarith

private lemma integral_triBump_sin_le {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), triBump η (Real.sin ((n : ℝ) * t)) ≤ 4 * Real.pi * η := by
  let B : ℝ → ℝ := fun u ↦ triBump η (Real.sin u)
  have hB_cont : Continuous B :=
    continuous_const.max (continuous_const.sub (Real.continuous_sin.abs.div_const (2 * η)))
  have hB_per : Function.Periodic B (2 * Real.pi) := fun u ↦ by
    dsimp only [B]; rw [Real.sin_add_two_pi]
  have hnat := integral_periodic_nat_mul (fun a b ↦ hB_cont.intervalIntegrable a b) hB_per n
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at hnat
  change ∫ t in (0 : ℝ)..(2 * Real.pi), B ((n : ℝ) * t) ≤ 4 * Real.pi * η
  rw [hnat]
  have hq := integral_triBump_quarter hη
  have h_q2 : ∫ u in (Real.pi / 2)..Real.pi, B u = ∫ u in (0 : ℝ)..(Real.pi / 2), B u := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := B) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hpi_sub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hpi_sub] at hsub
    have heq : (fun v ↦ B (Real.pi - v)) = B := by
      ext v; dsimp only [B]; rw [Real.sin_pi_sub]
    rw [heq] at hsub
    exact hsub.symm
  have h_half2 : ∫ u in Real.pi..(2 * Real.pi), B u = ∫ u in (0 : ℝ)..Real.pi, B u := by
    have hshift := intervalIntegral.integral_comp_add_right (f := B)
      (a := (0 : ℝ)) (b := Real.pi) Real.pi
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [zero_add, h2pi] at hshift
    have heq : (fun v ↦ B (v + Real.pi)) = B := by
      ext v; simp only [B, triBump, Real.sin_add_pi, abs_neg]
    rw [heq] at hshift
    exact hshift.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hB_cont.intervalIntegrable 0 Real.pi) (hB_cont.intervalIntegrable Real.pi (2 * Real.pi)),
    h_half2, ← intervalIntegral.integral_add_adjacent_intervals
      (hB_cont.intervalIntegrable 0 (Real.pi / 2))
      (hB_cont.intervalIntegrable (Real.pi / 2) Real.pi),
    h_q2]
  linarith

private lemma integral_g_mul_cos_small_of_sin_defect
    {f g x : ℝ → ℝ} {n : ℕ} {F_neg F_pos g_neg g_pos M_g ε η δ_pos δ_neg : ℝ}
    (hn : 1 ≤ n) (hg : Continuous g) (hF_cont : Continuous (ODE.lienardPrimitive f))
    (hx_cont : Continuous x)
    (hF_bnd : ∀ z : ℝ, F_neg < ODE.lienardPrimitive f z ∧ ODE.lienardPrimitive f z < F_pos)
    (hMg : ∀ z : ℝ, |g z| ≤ M_g) (hMg0 : 0 ≤ M_g)
    (hε : 0 < ε) (hη : 0 < η) (hδ_pos : 0 < δ_pos) (hδ_neg : 0 < δ_neg)
    (hF_high_imp_g : ∀ z : ℝ, F_pos - ODE.lienardPrimitive f z < δ_pos → |g z - g_pos| ≤ η)
    (hF_low_imp_g : ∀ z : ℝ, ODE.lienardPrimitive f z - F_neg < δ_neg → |g z - g_neg| ≤ η)
    (hη_le : η ≤ ε / (4 * (1 + 4 * Real.pi) * (M_g + |g_pos| + |g_neg| + Real.pi + 1)))
    (hn_gt : 2 * (M_g + |g_pos| + |g_neg| + Real.pi + 1) / (η * min δ_pos δ_neg) < (n : ℝ))
    (hF_sin_ge : 2 * (n : ℝ) * (F_pos - F_neg) - ε ≤
      (n : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t)) :
    |∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t)| < ε := by
  let K_g : ℝ := M_g + |g_pos| + |g_neg| + Real.pi + 1
  have hK_g : 0 < K_g := by
    dsimp only [K_g]; linarith [abs_nonneg g_pos, abs_nonneg g_neg, Real.pi_pos]
  let δ_min : ℝ := min δ_pos δ_neg
  have hδ_min : 0 < δ_min := lt_min hδ_pos hδ_neg
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  -- Step 1: Resonant sine defect `D(t) ≥ 0` satisfies `∫_0^{2π} D(t) dt ≤ ε / n`.
  let D : ℝ → ℝ := fun t ↦
    (F_pos * max (Real.sin ((n : ℝ) * t)) 0 + F_neg * min (Real.sin ((n : ℝ) * t)) 0) -
      ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t)
  have hD_cont : Continuous D := by
    have hFx : Continuous (fun t ↦ ODE.lienardPrimitive f (x t)) := hF_cont.comp hx_cont
    have hsin : Continuous (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    dsimp only [D]
    fun_prop
  have hD_nonneg : ∀ t : ℝ, 0 ≤ D t := fun t ↦ by
    dsimp only [D]
    obtain ⟨hlo, hhi⟩ := hF_bnd (x t)
    rcases le_total 0 (Real.sin ((n : ℝ) * t)) with hs | hs
    · rw [max_eq_left hs, min_eq_right hs]; nlinarith
    · rw [max_eq_right hs, min_eq_left hs]; nlinarith
  have hD_int_le : ∫ t in (0 : ℝ)..(2 * Real.pi), D t ≤ ε / (n : ℝ) := by
    have hsin_c : Continuous (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hFx_c : Continuous (fun t ↦ ODE.lienardPrimitive f (x t)) := hF_cont.comp hx_cont
    have heval : ∫ t in (0 : ℝ)..(2 * Real.pi), D t =
        2 * (F_pos - F_neg) - ∫ t in (0 : ℝ)..(2 * Real.pi),
          ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t) := by
      dsimp only [D]
      rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hm1 := integral_max_sin_zero_eq_two hnZ 0
      have hm2 := integral_min_sin_zero_eq_neg_two hnZ 0
      simp only [sub_zero, hcast] at hm1 hm2
      rw [hm1, hm2]
      ring
    rw [heval, le_div_iff₀' hnR]
    linarith
  -- Step 2: Pointwise domination of `|(g(x t) - S_n t) cos(nt)|` by `η + 2 K_g triBump + ... D`.
  let S_n : ℝ → ℝ := fun t ↦ signStep g_pos g_neg (Real.sin ((n : ℝ) * t))
  have hS_bnd : ∀ t : ℝ, |S_n t| ≤ |g_pos| + |g_neg| := fun t ↦ by
    dsimp only [S_n, signStep]
    split_ifs <;> linarith [abs_nonneg g_pos, abs_nonneg g_neg, (abs_zero : |(0 : ℝ)| = 0)]
  have hpt_dom : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      |(g (x t) - S_n t) * Real.cos ((n : ℝ) * t)| ≤
        η + 2 * K_g * triBump η (Real.sin ((n : ℝ) * t)) +
          (K_g / (η * δ_min)) * D t := by
    intro t _
    have hcos_le : |Real.cos ((n : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
    have hdiff_le_Kg : |g (x t) - S_n t| ≤ K_g := by
      calc |g (x t) - S_n t| ≤ |g (x t)| + |S_n t| := abs_sub _ _
        _ ≤ M_g + (|g_pos| + |g_neg|) := add_le_add (hMg (x t)) (hS_bnd t)
        _ ≤ K_g := by dsimp only [K_g]; linarith [Real.pi_pos]
    have hdiff_cos : |(g (x t) - S_n t) * Real.cos ((n : ℝ) * t)| ≤ |g (x t) - S_n t| := by
      rw [abs_mul]
      calc |g (x t) - S_n t| * |Real.cos ((n : ℝ) * t)|
        _ ≤ |g (x t) - S_n t| * 1 :=
            mul_le_mul_of_nonneg_left hcos_le (abs_nonneg _)
        _ = |g (x t) - S_n t| := mul_one _
    have hb_nonneg : 0 ≤ 2 * K_g * triBump η (Real.sin ((n : ℝ) * t)) :=
      mul_nonneg (by positivity) (triBump_nonneg _ _)
    have hD_term_nonneg : 0 ≤ (K_g / (η * δ_min)) * D t :=
      mul_nonneg (div_nonneg (le_of_lt hK_g) (mul_nonneg (le_of_lt hη) (le_of_lt hδ_min)))
        (hD_nonneg t)
    by_cases hsin_small : |Real.sin ((n : ℝ) * t)| ≤ η
    · have hb_ge : (1 / 2 : ℝ) ≤ triBump η (Real.sin ((n : ℝ) * t)) := by
        dsimp only [triBump]
        have hdiv : |Real.sin ((n : ℝ) * t)| / (2 * η) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact le_trans (by linarith) (le_max_right _ _)
      have : K_g ≤ 2 * K_g * triBump η (Real.sin ((n : ℝ) * t)) := by nlinarith
      linarith [le_of_lt hη]
    · push Not at hsin_small
      rcases lt_or_gt_of_ne (abs_ne_zero.mp (ne_of_gt (lt_trans hη hsin_small))) with hneg | hpos
      · have hsin_le : Real.sin ((n : ℝ) * t) < -η := by
          rw [abs_of_neg hneg] at hsin_small; linarith
        have hS_eq : S_n t = g_neg := by
          have hnot : ¬(0 < Real.sin ((n : ℝ) * t)) := not_lt.mpr (le_of_lt hneg)
          simp [S_n, signStep, hnot, hneg]
        rw [hS_eq] at hdiff_cos hdiff_le_Kg ⊢
        by_cases hF_close : ODE.lienardPrimitive f (x t) - F_neg < δ_neg
        · have hg_close := hF_low_imp_g (x t) hF_close
          linarith
        · push Not at hF_close
          have hD_ge : δ_min * η ≤ D t := by
            dsimp only [D]
            rw [max_eq_right (le_of_lt hneg), min_eq_left (le_of_lt hneg)]
            have h1 : (ODE.lienardPrimitive f (x t) - F_neg) * η ≤
                (ODE.lienardPrimitive f (x t) - F_neg) * (-Real.sin ((n : ℝ) * t)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith [hF_bnd (x t)])
            have h2 : δ_min * η ≤ (ODE.lienardPrimitive f (x t) - F_neg) * η :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hF_close) (le_of_lt hη)
            linarith
          have hcoeff : (K_g / (η * δ_min)) * (δ_min * η) = K_g := by
            have hη_ne : η ≠ 0 := hη.ne'
            have hδ_ne : δ_min ≠ 0 := hδ_min.ne'
            field_simp
          have hD_scaled : K_g ≤ (K_g / (η * δ_min)) * D t := by
            calc K_g = (K_g / (η * δ_min)) * (δ_min * η) := hcoeff.symm
              _ ≤ (K_g / (η * δ_min)) * D t := mul_le_mul_of_nonneg_left hD_ge
                  (div_nonneg (le_of_lt hK_g) (mul_nonneg (le_of_lt hη) (le_of_lt hδ_min)))
          linarith [le_of_lt hη]
      · have hsin_ge : η < Real.sin ((n : ℝ) * t) := by
          rw [abs_of_pos hpos] at hsin_small; exact hsin_small
        have hS_eq : S_n t = g_pos := by
          simp [S_n, signStep, hpos]
        rw [hS_eq] at hdiff_cos hdiff_le_Kg ⊢
        by_cases hF_close : F_pos - ODE.lienardPrimitive f (x t) < δ_pos
        · have hg_close := hF_high_imp_g (x t) hF_close
          linarith
        · push Not at hF_close
          have hD_ge : δ_min * η ≤ D t := by
            dsimp only [D]
            rw [max_eq_left (le_of_lt hpos), min_eq_right (le_of_lt hpos)]
            have h1 : (F_pos - ODE.lienardPrimitive f (x t)) * η ≤
                (F_pos - ODE.lienardPrimitive f (x t)) * Real.sin ((n : ℝ) * t) :=
              mul_le_mul_of_nonneg_left (le_of_lt hsin_ge) (by linarith [hF_bnd (x t)])
            have h2 : δ_min * η ≤ (F_pos - ODE.lienardPrimitive f (x t)) * η :=
              mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hF_close) (le_of_lt hη)
            linarith
          have hcoeff : (K_g / (η * δ_min)) * (δ_min * η) = K_g := by
            have hη_ne : η ≠ 0 := hη.ne'
            have hδ_ne : δ_min ≠ 0 := hδ_min.ne'
            field_simp
          have hD_scaled : K_g ≤ (K_g / (η * δ_min)) * D t := by
            calc K_g = (K_g / (η * δ_min)) * (δ_min * η) := hcoeff.symm
              _ ≤ (K_g / (η * δ_min)) * D t := mul_le_mul_of_nonneg_left hD_ge
                  (div_nonneg (le_of_lt hK_g) (mul_nonneg (le_of_lt hη) (le_of_lt hδ_min)))
          linarith [le_of_lt hη]
  -- Step 3: Integrate the domination bound to deduce `|∫ g(x) cos(nt)| < ε`.
  have hcos_c : Continuous (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hS_cos_int : IntervalIntegrable (fun t ↦ S_n t * Real.cos ((n : ℝ) * t))
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt Real.two_pi_pos)]
    have hmeas : Measurable (fun t : ℝ ↦ S_n t * Real.cos ((n : ℝ) * t)) := by
      dsimp only [S_n, signStep]
      refine Measurable.mul ?_ hcos_c.measurable
      have hsin_m : Measurable (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) :=
        Real.measurable_sin.comp (measurable_const.mul measurable_id)
      exact Measurable.ite (measurableSet_lt measurable_const hsin_m) measurable_const
        (Measurable.ite (measurableSet_lt hsin_m measurable_const)
          measurable_const measurable_const)
    have hbnd : ∀ t : ℝ, |S_n t * Real.cos ((n : ℝ) * t)| ≤ |g_pos| + |g_neg| := fun t ↦ by
      rw [abs_mul]
      calc |S_n t| * |Real.cos ((n : ℝ) * t)|
        _ ≤ (|g_pos| + |g_neg|) * 1 :=
            mul_le_mul (hS_bnd t) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = |g_pos| + |g_neg| := mul_one _
    exact MeasureTheory.Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hmeas.aestronglyMeasurable (ae_of_all _ hbnd)
  have hgx_cos_int : IntervalIntegrable (fun t ↦ g (x t) * Real.cos ((n : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    ((hg.comp hx_cont).mul hcos_c).intervalIntegrable _ _
  have hbump_c : Continuous (fun t ↦ triBump η (Real.sin ((n : ℝ) * t))) :=
    continuous_const.max (continuous_const.sub
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.div_const (2 * η)))
  have hdiff_int : IntervalIntegrable (fun t ↦ (g (x t) - S_n t) * Real.cos ((n : ℝ) * t))
      volume 0 (2 * Real.pi) := by
    have heq : (fun t ↦ (g (x t) - S_n t) * Real.cos ((n : ℝ) * t)) =
        fun t ↦ g (x t) * Real.cos ((n : ℝ) * t) - S_n t * Real.cos ((n : ℝ) * t) := by
      ext t; ring
    rw [heq]
    exact hgx_cos_int.sub hS_cos_int
  have hint_dom := intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos)
    hdiff_int.abs
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    hpt_dom
  have hdom_eval : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (η + 2 * K_g * triBump η (Real.sin ((n : ℝ) * t)) + (K_g / (η * δ_min)) * D t) ≤
      2 * Real.pi * η + 2 * K_g * (4 * Real.pi * η) + (K_g / (η * δ_min)) * (ε / (n : ℝ)) := by
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    have hb_le := integral_triBump_sin_le hn hη
    have h1 := mul_le_mul_of_nonneg_left hb_le (by positivity : 0 ≤ 2 * K_g)
    have h2 := mul_le_mul_of_nonneg_left hD_int_le
      (div_nonneg (le_of_lt hK_g) (mul_nonneg (le_of_lt hη) (le_of_lt hδ_min)))
    linarith
  have hsplit_g : ∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (g (x t) - S_n t) * Real.cos ((n : ℝ) * t) := by
    have heq : (fun t ↦ (g (x t) - S_n t) * Real.cos ((n : ℝ) * t)) =
        fun t ↦ g (x t) * Real.cos ((n : ℝ) * t) - S_n t * Real.cos ((n : ℝ) * t) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_sub hgx_cos_int hS_cos_int,
      integral_signStep_sin_mul_cos_two_pi hn g_pos g_neg, sub_zero]
  rw [hsplit_g]
  have habs_int : |∫ t in (0 : ℝ)..(2 * Real.pi), (g (x t) - S_n t) * Real.cos ((n : ℝ) * t)| ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), |(g (x t) - S_n t) * Real.cos ((n : ℝ) * t)| :=
    intervalIntegral.abs_integral_le_integral_abs (le_of_lt Real.two_pi_pos)
  have h_eta_term : 2 * Real.pi * η + 2 * K_g * (4 * Real.pi * η) ≤ ε / 2 := by
    have h1 : 2 * Real.pi * η + 2 * K_g * (4 * Real.pi * η) ≤
        2 * (1 + 4 * Real.pi) * K_g * η := by
      have hexp : 2 * (1 + 4 * Real.pi) * K_g * η =
          2 * K_g * η + 2 * K_g * (4 * Real.pi * η) := by ring
      have hpi_le : Real.pi ≤ K_g := by
        dsimp only [K_g]; linarith [abs_nonneg g_pos, abs_nonneg g_neg]
      rw [hexp]
      nlinarith
    have h2 : 2 * (1 + 4 * Real.pi) * K_g * η ≤
        2 * (1 + 4 * Real.pi) * K_g * (ε / (4 * (1 + 4 * Real.pi) * K_g)) :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have h3 : 2 * (1 + 4 * Real.pi) * K_g * (ε / (4 * (1 + 4 * Real.pi) * K_g)) = ε / 2 := by
      have hne : (1 + 4 * Real.pi) * K_g ≠ 0 := by positivity
      field_simp
      ring
    linarith
  have h_D_term : (K_g / (η * δ_min)) * (ε / (n : ℝ)) < ε / 2 := by
    have h1 : (K_g / (η * δ_min)) * (ε / (n : ℝ)) =
        (K_g / (η * δ_min * (n : ℝ))) * ε := by ring
    rw [h1]
    have hfrac : K_g / (η * δ_min * (n : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : 2 * K_g < (n : ℝ) * (η * δ_min) := (div_lt_iff₀ (by positivity)).mp hn_gt
      linarith
    nlinarith
  linarith

/-- **Proposition 2 (`\lbl{prop:20}`)**: Under the standing asymptotic assumptions (`\lbl{2}`)
and (`\lbl{2.1}`), the combined necessary condition
`√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))` (`\lbl{3}`) is **not** sufficient for
the existence of a `2π`-periodic classical solution of `x'' + f(x)x' + g(x) + n^2 x = e(t)`
(`\lbl{1}`). Specifically, there exist `n ≥ 1` and a `2π`-periodic forcing `e(t) = E cos(nt)`
satisfying (`\lbl{3}`) for which (`\lbl{1}`) admits no `2π`-periodic solution. -/
theorem prop_condition_not_sufficient {f g : ℝ → ℝ} {F_neg F_pos g_neg g_pos : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos)
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos) :
    ∃ (n : ℕ) (e : ℝ → ℝ), 1 ≤ n ∧ Continuous e ∧ Function.Periodic e (2 * Real.pi) ∧
      ODE.fourierAmp e n < 2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) ∧
      ¬ ∃ x : ℝ → ℝ, ODE.IsPeriodicResonantSol f g n e x := by
  have hF_lt : F_neg < F_pos := hF.lt_limits
  have hg_lt : g_neg < g_pos := hg_lim.lt_limits
  have hF_cont : Continuous (ODE.lienardPrimitive f) := ODE.continuous_lienardPrimitive hf
  obtain ⟨M_g, hMg⟩ := hg_lim.exists_abs_le
  have hMg0 : 0 ≤ M_g := (abs_nonneg (g 0)).trans (hMg 0)
  let ε : ℝ := (g_pos - g_neg) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let E_of : ℕ → ℝ := fun n ↦
    (2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) - ε) / Real.pi
  let e_of : ℕ → ℝ → ℝ := fun n t ↦ E_of n * Real.cos ((n : ℝ) * t)
  have hE_pos : ∀ n : ℕ, 1 ≤ n → 0 < E_of n := fun n hn ↦ by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [E_of, ε]
    have hnum : 0 < 2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) -
        (g_pos - g_neg) / 2 := by nlinarith
    exact div_pos hnum Real.pi_pos
  have he_cont : ∀ n : ℕ, Continuous (e_of n) := fun n ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have he_per : ∀ n : ℕ, Function.Periodic (e_of n) (2 * Real.pi) := fun n t ↦ by
    dsimp only [e_of]
    have harg : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have he_cos : ∀ n : ℕ, 1 ≤ n → ODE.fourierCosCoeff (e_of n) n = E_of n * Real.pi := by
    intro n hn
    rw [ODE.fourierCosCoeff_apply]
    have hrew : ∀ t : ℝ, e_of n t * Real.cos ((n : ℝ) * t) =
        E_of n * Real.cos ((n : ℝ) * t - 0) ^ 2 := fun t ↦ by
      dsimp only [e_of]; rw [sub_zero]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_cos_sub_sq_two_pi hn 0]
  have he_sin : ∀ n : ℕ, 1 ≤ n → ODE.fourierSinCoeff (e_of n) n = 0 := by
    intro n hn
    rw [ODE.fourierSinCoeff_apply]
    have hrew : ∀ t : ℝ, e_of n t * Real.sin ((n : ℝ) * t) =
        E_of n * (Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) := fun t ↦ by
      dsimp only [e_of]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi hn, mul_zero]
  have he_amp : ∀ n : ℕ, 1 ≤ n → ODE.fourierAmp (e_of n) n = E_of n * Real.pi := by
    intro n hn
    rw [ODE.fourierAmp_apply, he_cos n hn, he_sin n hn]
    have hpos : 0 ≤ E_of n * Real.pi := mul_nonneg (le_of_lt (hE_pos n hn)) Real.pi_pos.le
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hpos]
  by_contra! hall
  -- Choose `η > 0` small enough that the continuous cutoff error is `< ε / 2`.
  let K_g : ℝ := M_g + |g_pos| + |g_neg| + Real.pi + 1
  have hK_g : 0 < K_g := by
    dsimp only [K_g]; linarith [abs_nonneg g_pos, abs_nonneg g_neg, Real.pi_pos]
  let η : ℝ := min (1 / 2) (ε / (4 * (1 + 4 * Real.pi) * K_g))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hg_lim.2.1.eventually (Metric.ball_mem_nhds g_pos hη))
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.mp (hg_lim.1.eventually (Metric.ball_mem_nhds g_neg hη))
  -- Lower bound `F_pos - F(z)` on `(-∞, X₁]` and `F(z) - F_neg` on `[X₂, +∞)`.
  let F_mid : ℝ := (F_neg + F_pos) / 2
  obtain ⟨A₁, hA₁⟩ := eventually_atBot.mp
    (hF.1.eventually (gt_mem_nhds (by dsimp only [F_mid]; linarith : F_neg < F_mid)))
  let L₁ : ℝ := min A₁ X₁
  obtain ⟨z₁, _, hz₁_max⟩ := (isCompact_Icc (a := L₁) (b := X₁)).exists_isMaxOn
    ⟨L₁, left_mem_Icc.mpr (min_le_right _ _)⟩ hF_cont.continuousOn
  let δ_pos : ℝ := F_pos - max F_mid (ODE.lienardPrimitive f z₁)
  have hδ_pos : 0 < δ_pos := by
    dsimp only [δ_pos, F_mid]
    have := (hF.2.2 z₁).2
    have : max ((F_neg + F_pos) / 2) (ODE.lienardPrimitive f z₁) < F_pos :=
      max_lt (by linarith) this
    linarith
  have hF_high_imp_g : ∀ z : ℝ, F_pos - ODE.lienardPrimitive f z < δ_pos → |g z - g_pos| ≤ η := by
    intro z hlt
    have hz_gt : X₁ < z := by
      by_contra! hz_le
      by_cases hz_A1 : z ≤ A₁
      · have hFA : ODE.lienardPrimitive f z < F_mid := hA₁ z hz_A1
        have : F_mid ≤ max F_mid (ODE.lienardPrimitive f z₁) := le_max_left _ _
        dsimp only [δ_pos] at hlt; linarith
      · push Not at hz_A1
        have hz_mem : z ∈ Icc L₁ X₁ := ⟨le_trans (min_le_left _ _) (le_of_lt hz_A1), hz_le⟩
        have hFz : ODE.lienardPrimitive f z ≤ ODE.lienardPrimitive f z₁ := hz₁_max hz_mem
        have : ODE.lienardPrimitive f z₁ ≤ max F_mid (ODE.lienardPrimitive f z₁) := le_max_right _ _
        dsimp only [δ_pos] at hlt; linarith
    exact le_of_lt (by simpa [Real.dist_eq] using hX₁ z (le_of_lt hz_gt))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp
    (hF.2.1.eventually (lt_mem_nhds (by dsimp only [F_mid]; linarith : F_mid < F_pos)))
  let U₂ : ℝ := max A₂ X₂
  obtain ⟨z₂, _, hz₂_min⟩ := (isCompact_Icc (a := X₂) (b := U₂)).exists_isMinOn
    ⟨X₂, left_mem_Icc.mpr (le_max_right _ _)⟩ hF_cont.continuousOn
  let δ_neg : ℝ := min F_mid (ODE.lienardPrimitive f z₂) - F_neg
  have hδ_neg : 0 < δ_neg := by
    dsimp only [δ_neg, F_mid]
    have := (hF.2.2 z₂).1
    have : F_neg < min ((F_neg + F_pos) / 2) (ODE.lienardPrimitive f z₂) :=
      lt_min (by linarith) this
    linarith
  have hF_low_imp_g : ∀ z : ℝ, ODE.lienardPrimitive f z - F_neg < δ_neg → |g z - g_neg| ≤ η := by
    intro z hlt
    have hz_lt : z < X₂ := by
      by_contra! hz_ge
      by_cases hz_A2 : A₂ ≤ z
      · have hFA : F_mid < ODE.lienardPrimitive f z := hA₂ z hz_A2
        have : min F_mid (ODE.lienardPrimitive f z₂) ≤ F_mid := min_le_left _ _
        dsimp only [δ_neg] at hlt; linarith
      · push Not at hz_A2
        have hz_mem : z ∈ Icc X₂ U₂ := ⟨hz_ge, le_trans (le_of_lt hz_A2) (le_max_left _ _)⟩
        have hFz : ODE.lienardPrimitive f z₂ ≤ ODE.lienardPrimitive f z := hz₂_min hz_mem
        have : min F_mid (ODE.lienardPrimitive f z₂) ≤ ODE.lienardPrimitive f z₂ := min_le_right _ _
        dsimp only [δ_neg] at hlt; linarith
    exact le_of_lt (by simpa [Real.dist_eq] using hX₂ z (le_of_lt hz_lt))
  let δ_min : ℝ := min δ_pos δ_neg
  have hδ_min : 0 < δ_min := lt_min hδ_pos hδ_neg
  -- Choose `n ≥ 1` large enough that `(K_g / (η * δ_min)) * (ε / n) < ε / 2`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * K_g / (η * δ_min))
  let n : ℕ := max 1 N₀
  have hn : 1 ≤ n := le_max_left 1 N₀
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  have hn_gt : 2 * K_g / (η * δ_min) < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_right 1 N₀)
  obtain ⟨x, hx⟩ := hall n (e_of n) hn (he_cont n) (he_per n) (by
    rw [he_amp n hn]
    dsimp only [E_of]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith)
  obtain ⟨hx_sol, hx_per⟩ := (ODE.isPeriodicResonantSol_iff f g n (e_of n) x).mp hx
  -- Step 1: Resonant IBP identity for `x` gives the defect integral lower bound.
  have hibp := ODE.resonant_ibp_identity_periodic 0 hf hg (he_cont n)
    (fun t _ ↦ (hx_sol.hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (hx_sol.hasDerivAt_deriv t).hasDerivWithinAt)
    (by simpa using hx_per 0)
    (by simpa using hx.periodic_deriv 0)
  simp only [sub_zero] at hibp
  have hrhs_ibp : ∫ t in (0 : ℝ)..(2 * Real.pi), e_of n t * Real.cos ((n : ℝ) * t) =
      E_of n * Real.pi := by
    rw [← ODE.fourierCosCoeff_apply, he_cos n hn]
  rw [hrhs_ibp] at hibp
  have hg_cos_bnd : ∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t) ≤
      2 * (g_pos - g_neg) := by
    have h1 := ODE.integral_mul_cos_le_two_mul_sub hnZ 0
      (hg.comp hx_sol.continuous).continuousOn
      (fun t _ ↦ ⟨le_of_lt (hg_lim.2.2 (x t)).1, le_of_lt (hg_lim.2.2 (x t)).2⟩)
    simpa [hcast] using h1
  have hF_sin_ge : 2 * (n : ℝ) * (F_pos - F_neg) - ε ≤
      (n : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t) := by
    have hE_eq : E_of n * Real.pi =
        2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) - ε := by
      dsimp only [E_of]; exact div_mul_cancel₀ _ Real.pi_ne_zero
    linarith
  have hg_cos_small : |∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t)| < ε :=
    integral_g_mul_cos_small_of_sin_defect hn hg hF_cont hx_sol.continuous hF.2.2
      hMg hMg0 hε hη hδ_pos hδ_neg hF_high_imp_g hF_low_imp_g (min_le_right _ _) hn_gt hF_sin_ge
  -- Step 2: Apply Theorem 1.2 (`\lbl{thm:2}`) to `x'' + f(x)x' + n^2 x = e_n(t) - g(x(t))`.
  have hcos_c : Continuous (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hgx_cos_int : IntervalIntegrable (fun t ↦ g (x t) * Real.cos ((n : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    ((hg.comp hx_sol.continuous).mul hcos_c).intervalIntegrable _ _
  let e_bar : ℝ → ℝ := fun t ↦ e_of n t - g (x t)
  have he_bar_cont : Continuous e_bar := (he_cont n).sub (hg.comp hx_sol.continuous)
  have he_bar_per : Function.Periodic e_bar (2 * Real.pi) := fun t ↦ by
    dsimp only [e_bar]; rw [he_per n t, hx_per t]
  have hx_bar : ODE.IsPeriodicResonantSol f 0 n e_bar x := by
    refine (ODE.isPeriodicResonantSol_iff f 0 n e_bar x).mpr ⟨⟨?_, ?_⟩, hx_per⟩
    · exact hx_sol.hasDerivAt
    · intro t
      refine (hx_sol.hasDerivAt_deriv t).congr_deriv ?_
      dsimp only [e_bar, Pi.zero_apply]
      ring
  have hthm2 := (thm_lazer_korman_li hn hf he_bar_cont he_bar_per hF).mp ⟨x, hx_bar⟩
  have hA_bar : ODE.fourierCosCoeff e_bar n =
      E_of n * Real.pi - ∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t) := by
    rw [ODE.fourierCosCoeff_apply]
    have heq : (fun t ↦ e_bar t * Real.cos ((n : ℝ) * t)) =
        fun t ↦ e_of n t * Real.cos ((n : ℝ) * t) - g (x t) * Real.cos ((n : ℝ) * t) := by
      ext t; dsimp only [e_bar]; ring
    rw [heq, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) hgx_cos_int,
      ← ODE.fourierCosCoeff_apply, he_cos n hn]
  have hamp_ge : 2 * (n : ℝ) * (F_pos - F_neg) ≤ ODE.fourierAmp e_bar n := by
    rw [ODE.fourierAmp_apply]
    have hE_eq : E_of n * Real.pi =
        2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) - ε := by
      dsimp only [E_of]; exact div_mul_cancel₀ _ Real.pi_ne_zero
    have hA_ge : 2 * (n : ℝ) * (F_pos - F_neg) ≤ ODE.fourierCosCoeff e_bar n := by
      have := (abs_lt.mp hg_cos_small).2
      dsimp only [ε] at hE_eq this
      linarith
    calc 2 * (n : ℝ) * (F_pos - F_neg)
      _ ≤ ODE.fourierCosCoeff e_bar n := hA_ge
      _ ≤ |ODE.fourierCosCoeff e_bar n| := le_abs_self _
      _ = Real.sqrt (ODE.fourierCosCoeff e_bar n ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (ODE.fourierCosCoeff e_bar n ^ 2 + ODE.fourierSinCoeff e_bar n ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith

end Papers.arxiv_2512_14940
