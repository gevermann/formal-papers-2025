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

public import PaperLib.Analysis.ODE.ResonantOscillator.PeriodicGreen
public import PaperLib.Analysis.ODE.ResonantOscillator.ResonantComplement
public import Papers.arxiv_2512_14940.LazerLeachExistence
public import Papers.arxiv_2512_14940.NecessityAndUnboundedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# The Lazer–Korman–Li Existence and Necessity Theorem (`\lbl{thm:2}`)

This module formalizes Theorem 1.2 (`\lbl{thm:2}`, proved by A. C. Lazer, *Electron. J. Differ.
Equ. Conf.* **5** (2000), 113–119 for `n = 1` and by P. Korman and Y. Li, *Acta Math. Sci.
Ser. B Engl. Ed.* **34** (2014), 1025–1028 for all `n ≥ 1`) from Philip Korman and Yi Li,
*"Nonlinear oscillators at resonance with periodic forcing"* (`arXiv:2512.14940`,
*Quarterly of Applied Mathematics* 2025, Vol. 83, No. 3, 573–579): for an integer `n ≥ 1`,
continuous `2π`-periodic `e`, and continuous `f` whose Liénard primitive
`F(x) = ∫_0^x f(z) dz` satisfies `F(-∞) < F(x) < F(+∞)` (`\lbl{2}`), the condition
`√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞))` is both necessary and sufficient for the existence of a
`2π`-periodic classical solution of `x'' + f(x)x' + n^2 x = e(t)` (`\lbl{1b}`).

Necessity follows from Proposition 4 (`\lbl{prop:2}`) at `g = 0`, while sufficiency is proved
unconditionally under standard Lean axioms via Leray–Schauder continuation
(`TauCeti.leraySchauderFixedPoint_closedBall`) on `C(AddCircle (2 * Real.pi), ℝ)` applied to
`T(u) = L_n⁻¹(e + (1/2)u) - (L_n⁻¹(F ∘ u))'`, combining a shifted Liénard-form resonant-complement
`C⁰` bound with a large-amplitude sine-weighted trigonometric asymptotic estimate.

## Main declarations

- `Papers.arxiv_2512_14940.thm_lazer_korman_li`: necessary and sufficient condition
  `√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞))` for `2π`-periodic solvability of
  `x'' + f(x)x' + n^2 x = e(t)` (Theorem 1.2, `\lbl{thm:2}`).

## Source correspondence

- Source file: `harmonic-new9.tex` (`arXiv:2512.14940v1`).
- Section 1, equation `(1.5)` (`\lbl{1b}`) and Theorem 1.2 (`\lbl{thm:2}`): `thm_lazer_korman_li`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology

namespace Papers.arxiv_2512_14940

private instance instFactTwoPiPosKL : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Shifted Liénard-Form Resonant-Complement Bound -/

private lemma memLp_two_Ioc_real {u : ℝ → ℝ} (hu : Continuous u) :
    MemLp (fun t : ℝ ↦ (u t : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  have hcont : Continuous (fun t : ℝ ↦ (u t : ℂ)) := Complex.continuous_ofReal.comp hu
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hC t (Ioc_subset_Icc_self ht))

private lemma hasSum_sq_fourier_real {u : ℝ → ℝ} (hu : Continuous u) :
    HasSum (fun k : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos (fun t ↦ (u t : ℂ)) k‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn Real.two_pi_pos (memLp_two_Ioc_real hu)
  simpa only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private lemma fourier_hasDerivAt_real {u u' : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu'_cont : Continuous u')
    (hderiv : ∀ t, HasDerivAt u (u' t) t) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t ↦ (u' t : ℂ)) k =
      Complex.I * (k : ℂ) * fourierCoeffOn Real.two_pi_pos (fun t ↦ (u t : ℂ)) k := by
  have hderivC : ∀ t, HasDerivAt (fun s : ℝ ↦ (u s : ℂ)) (u' t : ℂ) t :=
    fun t ↦ (hderiv t).ofReal_comp
  have hu_end : (u (2 * Real.pi) : ℂ) = (u 0 : ℂ) := by
    have := hu_per 0
    rw [zero_add] at this
    exact congrArg Complex.ofReal this
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, mul_zero, zero_mul, fourierCoeffOn_eq_integral, neg_zero,
      fourier_zero, one_smul, sub_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderivC t)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hu_end, sub_self, smul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk
      (f := fun t : ℝ ↦ (u t : ℂ)) (f' := fun t : ℝ ↦ (u' t : ℂ))
      (fun t _ ↦ hderivC t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hu_end, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    rw [h]
    push_cast
    field_simp

private lemma exists_deriv_resonantCompl_real (n : ℕ) {u u' : ℝ → ℝ}
    (hu'_cont : Continuous u') (hderiv : ∀ t, HasDerivAt u (u' t) t) :
    ∃ w' : ℝ → ℝ, Continuous w' ∧ ∀ t, HasDerivAt (ODE.resonantCompl n u) (w' t) t := by
  set A := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos ((n : ℝ) * s)
  set B := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin ((n : ℝ) * s)
  refine ⟨fun t ↦ u' t - (-A * (n : ℝ) * Real.sin ((n : ℝ) * t) +
    B * (n : ℝ) * Real.cos ((n : ℝ) * t)), by fun_prop, fun t ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ (n : ℝ) * s) (n : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  have hcos : HasDerivAt (fun s ↦ A * Real.cos ((n : ℝ) * s))
      (-A * (n : ℝ) * Real.sin ((n : ℝ) * t)) t := by
    refine ((HasDerivAt.comp t (Real.hasDerivAt_cos _) h1).const_mul A).congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun s ↦ B * Real.sin ((n : ℝ) * s))
      (B * (n : ℝ) * Real.cos ((n : ℝ) * t)) t := by
    refine ((HasDerivAt.comp t (Real.hasDerivAt_sin _) h1).const_mul B).congr_deriv ?_
    ring
  exact (hderiv t).sub (hcos.add hsin)

private lemma shifted_denom_bounds {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    {k : ℤ} (hkn : k ≠ (n : ℤ)) (hkneg : k ≠ -(n : ℤ)) :
    1 ≤ |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| ∧
      |(k : ℝ)| ≤ |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| ∧
      (k : ℝ) ^ 2 ≤ 2 * ((n : ℝ) + 1) * |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| := by
  set m : ℕ := k.natAbs
  have hm_ne : m ≠ n := by
    intro hmn
    rcases Int.natAbs_eq k with hk | hk
    · exact hkn (by omega)
    · exact hkneg (by omega)
  have hk_abs : |(k : ℝ)| = (m : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hk_sq : (k : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
    rw [← sq_abs, hk_abs]
  rw [hk_abs, hk_sq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have hdiff_ge : 2 * (m : ℝ) + 1 ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    have hpos : 0 ≤ (n : ℝ) ^ 2 + μ - (m : ℝ) ^ 2 := by linarith
    rw [abs_of_nonneg hpos]
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have hdiff_ge : (m : ℝ) + (n : ℝ) ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    have hneg : (n : ℝ) ^ 2 + μ - (m : ℝ) ^ 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    refine ⟨by linarith, by linarith, ?_⟩
    have h2 : (n : ℝ) + 1 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
    nlinarith

private lemma avg_sq_le_sq_real {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t ^ 2 ≤ M ^ 2 := by
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), f t ^ 2 ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 := by
    by_cases hf : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 (2 * Real.pi)
    · refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hf
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ ?_
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (f t), hM t]) (hM t)
    · rw [intervalIntegral.integral_undef hf]
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg M
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have h2pi_pos := Real.two_pi_pos
  calc (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t ^ 2
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M ^ 2) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi_pos.le)
    _ = M ^ 2 := by field_simp

private lemma abs_resonantCompl_le_of_shifted_deriv_ode {n : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) {x x' x'' p p' q : ℝ → ℝ}
    (hx_per : Function.Periodic x (2 * Real.pi)) (hx'_per : Function.Periodic x' (2 * Real.pi))
    (hp_per : Function.Periodic p (2 * Real.pi))
    (hx''_cont : Continuous x'') (hp'_cont : Continuous p') (hq_cont : Continuous q)
    (hx_deriv : ∀ t, HasDerivAt x (x' t) t) (hx'_deriv : ∀ t, HasDerivAt x' (x'' t) t)
    (hp_deriv : ∀ t, HasDerivAt p (p' t) t)
    (hode : ∀ t, x'' t + ((n : ℝ) ^ 2 + μ) * x t = p' t + q t)
    {M_p M_q : ℝ} (hMp : ∀ t, |p t| ≤ M_p) (hMq : ∀ t, |q t| ≤ M_q) (t : ℝ) :
    |ODE.resonantCompl n x t| ≤
      Real.sqrt 2 * ((1 + 4 * Real.pi * ((n : ℝ) + 1)) * M_p + (1 + 2 * Real.pi) * M_q) := by
  have hx'_cont : Continuous x' :=
    continuous_iff_continuousAt.mpr fun r ↦ (hx'_deriv r).continuousAt
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun r ↦ (hx_deriv r).continuousAt
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun r ↦ (hp_deriv r).continuousAt
  have hMp0 : 0 ≤ M_p := (abs_nonneg (p 0)).trans (hMp 0)
  have hMq0 : 0 ≤ M_q := (abs_nonneg (q 0)).trans (hMq 0)
  obtain ⟨w', hw'_cont, hw'_deriv⟩ := exists_deriv_resonantCompl_real n hx'_cont hx_deriv
  have hw_cont : Continuous (ODE.resonantCompl n x) := ODE.continuous_resonantCompl n hx_cont
  have hw_per : Function.Periodic (ODE.resonantCompl n x) (2 * Real.pi) :=
    ODE.periodic_resonantCompl n hx_per
  have hmode : ∀ k : ℤ,
      ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (ODE.resonantCompl n x s : ℂ)) k‖ ^ 2 ≤
        2 * ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖ ^ 2 +
        2 * ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k‖ ^ 2 ∧
      ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (w' s : ℂ)) k‖ ^ 2 ≤
        8 * ((n : ℝ) + 1) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖ ^ 2 +
        2 * ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k‖ ^ 2 := by
    intro k
    rw [fourier_hasDerivAt_real hw_per hw'_cont hw'_deriv k]
    set pk := ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖
    set qk := ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k‖
    by_cases hk : k = (n : ℤ) ∨ k = -(n : ℤ)
    · rw [ODE.fourierCoeffOn_resonantCompl_eq_zero hn hx_cont hk]
      simp only [norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact ⟨by positivity, by positivity⟩
    · push Not at hk
      rw [ODE.fourierCoeffOn_resonantCompl_eq n hx_cont hk.1 hk.2]
      set xk := ‖fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖
      have hode_eq :
          (fun s : ℝ ↦ (x'' s : ℂ) + (((n : ℝ) ^ 2 + μ : ℝ) : ℂ) * (x s : ℂ)) =
          fun s ↦ (p' s : ℂ) + (q s : ℂ) := by
        ext s
        have := congrArg Complex.ofReal (hode s)
        simpa only [Complex.ofReal_add, Complex.ofReal_mul] using this
      have hlhs : fourierCoeffOn Real.two_pi_pos
            (fun s : ℝ ↦ (x'' s : ℂ) + (((n : ℝ) ^ 2 + μ : ℝ) : ℂ) * (x s : ℂ)) k =
          (((n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2 : ℝ) : ℂ) *
            fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k := by
        rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          fourierCoeffOn.const_mul,
          fourier_hasDerivAt_real hx'_per hx''_cont hx'_deriv k,
          fourier_hasDerivAt_real hx_per hx'_cont hx_deriv k]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (k : ℂ) ^ 2 *
          fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k * hI2
      have hrhs : fourierCoeffOn Real.two_pi_pos (fun s : ℝ ↦ (p' s : ℂ) + (q s : ℂ)) k =
          Complex.I * (k : ℂ) * fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k +
          fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k := by
        rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          fourier_hasDerivAt_real hp_per hp'_cont hp_deriv k]
      rw [hode_eq, hrhs] at hlhs
      have htri : |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| * xk ≤ |(k : ℝ)| * pk + qk := by
        have hnorm : ‖(((n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2 : ℝ) : ℂ) *
              fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖ ≤
            ‖Complex.I * (k : ℂ) * fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖ + qk := by
          rw [← hlhs]
          exact norm_add_le _ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_intCast] at hnorm
        simpa [xk, pk] using hnorm
      obtain ⟨h1, hk_le, hsq_le⟩ := shifted_denom_bounds hn hμ0 hμ1 hk.1 hk.2
      have hdenom_pos : 0 < |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| := by linarith
      have hxk_le : xk ≤ pk + qk := by
        have h1' : |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| * xk ≤
            |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| * (pk + qk) := by
          nlinarith [norm_nonneg (fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k),
            norm_nonneg (fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k)]
        exact le_of_mul_le_mul_left h1' hdenom_pos
      have hk_xk_le : |(k : ℝ)| * xk ≤ 2 * ((n : ℝ) + 1) * pk + qk := by
        have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg (k : ℝ))
        have h2' : |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| * (|(k : ℝ)| * xk) ≤
            |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| * (2 * ((n : ℝ) + 1) * pk + qk) := by
          have hk2 : |(k : ℝ)| * |(k : ℝ)| = (k : ℝ) ^ 2 := by rw [← sq, sq_abs]
          nlinarith [norm_nonneg (fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k),
            norm_nonneg (fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k)]
        exact le_of_mul_le_mul_left h2' hdenom_pos
      have hIk : ‖Complex.I * (k : ℂ) * fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖ =
          |(k : ℝ)| * xk := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      rw [hIk]
      have hxk0 : 0 ≤ xk := norm_nonneg _
      have hpk0 : 0 ≤ pk := norm_nonneg _
      have hqk0 : 0 ≤ qk := norm_nonneg _
      constructor
      · have hsq : xk ^ 2 ≤ (pk + qk) ^ 2 := sq_le_sq' (by linarith) hxk_le
        nlinarith [sq_nonneg (pk - qk)]
      · have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        have hk_xk0 : 0 ≤ |(k : ℝ)| * xk := mul_nonneg (abs_nonneg _) hxk0
        have hsq : (|(k : ℝ)| * xk) ^ 2 ≤ (2 * ((n : ℝ) + 1) * pk + qk) ^ 2 :=
          sq_le_sq' (by nlinarith) hk_xk_le
        nlinarith [sq_nonneg (2 * ((n : ℝ) + 1) * pk - qk)]
  have hPw := hasSum_sq_fourier_real hw_cont
  have hPw' := hasSum_sq_fourier_real hw'_cont
  have hPp := hasSum_sq_fourier_real hp_cont
  have hPq := hasSum_sq_fourier_real hq_cont
  have hMp_L2 := avg_sq_le_sq_real hMp
  have hMq_L2 := avg_sq_le_sq_real hMq
  have hw_L2 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), ODE.resonantCompl n x s ^ 2 ≤
      2 * (M_p + M_q) ^ 2 := by
    have hrhs_sum := (hPp.mul_left 2).add (hPq.mul_left 2)
    have hsum := hasSum_mono hPw hrhs_sum fun k ↦ (hmode k).1
    nlinarith
  have hw'_L2 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2 ≤
      2 * (2 * ((n : ℝ) + 1) * M_p + M_q) ^ 2 := by
    have hrhs_sum := (hPp.mul_left (8 * ((n : ℝ) + 1) ^ 2)).add (hPq.mul_left 2)
    have hsum := hasSum_mono hPw' hrhs_sum fun k ↦ (hmode k).2
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (mul_nonneg hMp0 hMq0)]
  have hsq1 : Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi),
      ODE.resonantCompl n x s ^ 2) ≤ Real.sqrt 2 * (M_p + M_q) := by
    calc Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), ODE.resonantCompl n x s ^ 2)
      _ ≤ Real.sqrt (2 * (M_p + M_q) ^ 2) := Real.sqrt_le_sqrt hw_L2
      _ = Real.sqrt 2 * Real.sqrt ((M_p + M_q) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (M_p + M_q) := by rw [Real.sqrt_sq (by linarith)]
  have hsq2 : Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2) ≤
      Real.sqrt 2 * (2 * ((n : ℝ) + 1) * M_p + M_q) := by
    calc Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2)
      _ ≤ Real.sqrt (2 * (2 * ((n : ℝ) + 1) * M_p + M_q) ^ 2) := Real.sqrt_le_sqrt hw'_L2
      _ = Real.sqrt 2 * Real.sqrt ((2 * ((n : ℝ) + 1) * M_p + M_q) ^ 2) :=
        Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (2 * ((n : ℝ) + 1) * M_p + M_q) := by
        rw [Real.sqrt_sq (by positivity)]
  have hsob := ODE.abs_le_of_L2_and_deriv_L2 hw_per hw'_cont hw'_deriv t
  nlinarith [Real.pi_pos]

/-! ### 2. Large-Amplitude Sine-Weighted Asymptotic Lower Bound -/

private lemma integral_sin_mul_sub_zero {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t - φ) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -Real.cos ((n : ℝ) * x - φ) / (n : ℝ))
        (Real.sin ((n : ℝ) * t - φ)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ (n : ℝ) * x - φ) (n : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const φ
    refine (((HasDerivAt.comp t (Real.hasDerivAt_cos _) h1).neg).div_const _).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos : Real.cos ((n : ℝ) * (2 * Real.pi) - φ) = Real.cos ((n : ℝ) * 0 - φ) := by
    have : (n : ℝ) * (2 * Real.pi) - φ = ((n : ℝ) * 0 - φ) + n * (2 * Real.pi) := by ring
    rw [this]; simpa [mul_comm] using Real.cos_periodic.int_mul n (-φ)
  simp [hcos]

/-- For every nonzero integer `n` and every phase `φ : ℝ`,
`∫_0^{2π} max (sin(nt - φ)) 0 dt = 2`. -/
theorem integral_max_sin_zero_eq_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), max (Real.sin ((n : ℝ) * t - φ)) 0 = 2 := by
  have hpt : ∀ t, max (Real.sin ((n : ℝ) * t - φ)) 0 =
      (|Real.sin ((n : ℝ) * t - φ)| + Real.sin ((n : ℝ) * t - φ)) / 2 := fun t ↦ by
    rcases le_total 0 (Real.sin ((n : ℝ) * t - φ)) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    ODE.integral_abs_sin_eq_four hn φ, integral_sin_mul_sub_zero hn φ]
  · norm_num
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- For every nonzero integer `n` and every phase `φ : ℝ`,
`∫_0^{2π} min (sin(nt - φ)) 0 dt = -2`. -/
theorem integral_min_sin_zero_eq_neg_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), min (Real.sin ((n : ℝ) * t - φ)) 0 = -2 := by
  have hpt : ∀ t, min (Real.sin ((n : ℝ) * t - φ)) 0 =
      (Real.sin ((n : ℝ) * t - φ) - |Real.sin ((n : ℝ) * t - φ)|) / 2 := fun t ↦ by
    rcases le_total 0 (Real.sin ((n : ℝ) * t - φ)) with h | h
    · rw [min_eq_right h, abs_of_nonneg h]; ring
    · rw [min_eq_left h, abs_of_nonpos h]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
    ODE.integral_abs_sin_eq_four hn φ, integral_sin_mul_sub_zero hn φ]
  · norm_num
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### 3. The Lazer–Korman–Li Existence and Necessity Theorem (`\lbl{thm:2}`) -/

private lemma periodicShiftedHarmonicInvDeriv_sub (n : ℕ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hp₁ : Function.Periodic h₁ (2 * Real.pi))
    (hh₂ : Continuous h₂) (hp₂ : Function.Periodic h₂ (2 * Real.pi)) (t : ℝ) :
    ODE.periodicShiftedHarmonicInvDeriv n h₁ t - ODE.periodicShiftedHarmonicInvDeriv n h₂ t =
      ODE.periodicShiftedHarmonicInvDeriv n (fun s ↦ h₁ s - h₂ s) t := by
  have hd1 := (ODE.hasDerivAt_periodicShiftedHarmonicInv n hh₁ hp₁ t).sub
    (ODE.hasDerivAt_periodicShiftedHarmonicInv n hh₂ hp₂ t)
  have hd2 := ODE.hasDerivAt_periodicShiftedHarmonicInv n (hh₁.sub hh₂)
    (fun s ↦ by simp only [Pi.sub_apply]; rw [hp₁ s, hp₂ s]) t
  have heq : (fun r ↦ ODE.periodicShiftedHarmonicInv n h₁ r -
      ODE.periodicShiftedHarmonicInv n h₂ r) =
      ODE.periodicShiftedHarmonicInv n (fun s ↦ h₁ s - h₂ s) :=
    funext (ODE.periodicShiftedHarmonicInv_sub n hh₁ hh₂)
  change HasDerivAt (fun r ↦ ODE.periodicShiftedHarmonicInv n h₁ r -
      ODE.periodicShiftedHarmonicInv n h₂ r) _ t at hd1
  rw [heq] at hd1
  exact hd1.unique hd2

private lemma abs_periodicShiftedHarmonicInvDeriv_sub_le (n : ℕ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hp₁ : Function.Periodic h₁ (2 * Real.pi))
    (hh₂ : Continuous h₂) (hp₂ : Function.Periodic h₂ (2 * Real.pi))
    {M : ℝ} (hM : ∀ s, |h₁ s - h₂ s| ≤ M) (t : ℝ) :
    |ODE.periodicShiftedHarmonicInvDeriv n h₁ t - ODE.periodicShiftedHarmonicInvDeriv n h₂ t| ≤
      (Real.pi / |Real.sin (ODE.shiftedFreq n * Real.pi)|) * M := by
  rw [periodicShiftedHarmonicInvDeriv_sub n hh₁ hp₁ hh₂ hp₂ t]
  exact ODE.abs_periodicShiftedHarmonicInvDeriv_le n hM t

private noncomputable def kormanLiOp_apply (f e : ℝ → ℝ) (n : ℕ)
    (u : C(AddCircle (2 * Real.pi), ℝ)) (s : ℝ) : ℝ :=
  ODE.periodicShiftedHarmonicInv n
      (fun r ↦ e r + (1 / 2 : ℝ) * u (r : AddCircle (2 * Real.pi))) s -
    ODE.periodicShiftedHarmonicInvDeriv n
      (fun r ↦ ODE.lienardPrimitive f (u (r : AddCircle (2 * Real.pi)))) s

private lemma kormanLiOp_apply_continuous (f e : ℝ → ℝ) (n : ℕ)
    (hf : Continuous f) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (u : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (kormanLiOp_apply f e n u) := by
  let u_lift : ℝ → ℝ := fun t ↦ u (t : AddCircle (2 * Real.pi))
  have hu_cont : Continuous u_lift := u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun t ↦ by
    dsimp only [u_lift]
    have : ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (t : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [this]
  let rhs₁ : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * u_lift s
  let rhs₂ : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (u_lift s)
  have hrhs₁_cont : Continuous rhs₁ := he.add (continuous_const.mul hu_cont)
  have hrhs₁_per : Function.Periodic rhs₁ (2 * Real.pi) := fun s ↦ by
    dsimp only [rhs₁]; rw [he_per s, hu_per s]
  have hrhs₂_cont : Continuous rhs₂ := (ODE.continuous_lienardPrimitive hf).comp hu_cont
  have hrhs₂_per : Function.Periodic rhs₂ (2 * Real.pi) := fun s ↦ by
    dsimp only [rhs₂]; rw [hu_per s]
  exact (continuous_iff_continuousAt.mpr fun t ↦
      (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs₁_cont hrhs₁_per t).continuousAt).sub
    (continuous_iff_continuousAt.mpr fun t ↦
      (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₂_cont hrhs₂_per t).continuousAt)

private lemma kormanLiOp_apply_periodic (f e : ℝ → ℝ) (n : ℕ)
    (he_per : Function.Periodic e (2 * Real.pi))
    (u : C(AddCircle (2 * Real.pi), ℝ)) :
    Function.Periodic (kormanLiOp_apply f e n u) (2 * Real.pi) := by
  let u_lift : ℝ → ℝ := fun t ↦ u (t : AddCircle (2 * Real.pi))
  have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun t ↦ by
    dsimp only [u_lift]
    have : ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (t : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [this]
  let rhs₁ : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * u_lift s
  let rhs₂ : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (u_lift s)
  have hrhs₁_per : Function.Periodic rhs₁ (2 * Real.pi) := fun s ↦ by
    dsimp only [rhs₁]; rw [he_per s, hu_per s]
  have hrhs₂_per : Function.Periodic rhs₂ (2 * Real.pi) := fun s ↦ by
    dsimp only [rhs₂]; rw [hu_per s]
  intro s
  dsimp only [kormanLiOp_apply]
  rw [ODE.periodic_periodicShiftedHarmonicInv n hrhs₁_per s,
    ODE.periodic_periodicShiftedHarmonicInvDeriv n hrhs₂_per s]

private noncomputable def kormanLiOp (f e : ℝ → ℝ) (n : ℕ)
    (hf : Continuous f) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (u : C(AddCircle (2 * Real.pi), ℝ)) : C(AddCircle (2 * Real.pi), ℝ) :=
  ODE.periodicContinuousMap (kormanLiOp_apply f e n u)
    (kormanLiOp_apply_continuous f e n hf he he_per u)
    (kormanLiOp_apply_periodic f e n he_per u)

private lemma kormanLiOp_coe {f e : ℝ → ℝ} {n : ℕ}
    (hf : Continuous f) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (u : C(AddCircle (2 * Real.pi), ℝ)) (t : ℝ) :
    kormanLiOp f e n hf he he_per u (t : AddCircle (2 * Real.pi)) =
      ODE.periodicShiftedHarmonicInv n
          (fun s ↦ e s + (1 / 2 : ℝ) * u (s : AddCircle (2 * Real.pi))) t -
        ODE.periodicShiftedHarmonicInvDeriv n
          (fun s ↦ ODE.lienardPrimitive f (u (s : AddCircle (2 * Real.pi)))) t :=
  ODE.periodicContinuousMap_coe (kormanLiOp_apply f e n u)
    (kormanLiOp_apply_continuous f e n hf he he_per u)
    (kormanLiOp_apply_periodic f e n he_per u) t

private lemma continuous_kormanLiOp {f e : ℝ → ℝ} {n : ℕ} {F_neg F_pos : ℝ}
    (hf : Continuous f) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos) :
    Continuous (kormanLiOp f e n hf he he_per) := by
  have hF_cont : Continuous (ODE.lienardPrimitive f) := ODE.continuous_lienardPrimitive hf
  have hF_uc := uniformContinuous_of_tendsto_atBot_atTop hF_cont hF.1 hF.2.1
  rw [Metric.continuous_iff]
  intro u ε hε
  let C₀ : ℝ := Real.pi / (ODE.shiftedFreq n * |Real.sin (ODE.shiftedFreq n * Real.pi)|)
  let C₁ : ℝ := Real.pi / |Real.sin (ODE.shiftedFreq n * Real.pi)|
  have hC₀_pos : 0 < C₀ := by
    have hω := ODE.shiftedFreq_pos n
    have hsin := abs_pos.mpr (ODE.sin_shiftedFreq_mul_pi_ne_zero n)
    have hpi := Real.pi_pos
    positivity
  have hC₁_pos : 0 < C₁ := by
    have hsin := abs_pos.mpr (ODE.sin_shiftedFreq_mul_pi_ne_zero n)
    have hpi := Real.pi_pos
    positivity
  obtain ⟨δ_F, hδF_pos, hδF⟩ := Metric.uniformContinuous_iff.mp hF_uc (ε / (4 * C₁))
    (by positivity)
  refine ⟨min δ_F (ε / (2 * C₀)), lt_min hδF_pos (by positivity), fun v huv ↦ ?_⟩
  have hdist_F : dist v u < δ_F := lt_of_lt_of_le huv (min_le_left _ _)
  have hdist_u : dist v u < ε / (2 * C₀) := lt_of_lt_of_le huv (min_le_right _ _)
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  dsimp only [kormanLiOp, ContinuousMap.coe_sub, Pi.sub_apply]
  rw [ODE.periodicContinuousMap_coe, ODE.periodicContinuousMap_coe]
  let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
  let v_lift : ℝ → ℝ := fun s ↦ v (s : AddCircle (2 * Real.pi))
  have hu_cont : Continuous u_lift := u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hv_cont : Continuous v_lift := v.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun s ↦ by
    dsimp only [u_lift]
    have : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (s : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [this]
  have hv_per : Function.Periodic v_lift (2 * Real.pi) := fun s ↦ by
    dsimp only [v_lift]
    have : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (s : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [this]
  let r1_v : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * v_lift s
  let r1_u : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * u_lift s
  let r2_v : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (v_lift s)
  let r2_u : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (u_lift s)
  have hvu : ∀ s : ℝ, dist (v_lift s) (u_lift s) ≤ dist v u := fun s ↦ by
    rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (v - u) (s : AddCircle (2 * Real.pi))
  have hb1 : ∀ s : ℝ, |r1_v s - r1_u s| ≤ ε / (2 * C₀) := fun s ↦ by
    have hdiff : r1_v s - r1_u s = (1 / 2 : ℝ) * (v_lift s - u_lift s) := by
      dsimp only [r1_v, r1_u]; ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hvu_abs : |v_lift s - u_lift s| ≤ ε / (2 * C₀) :=
      le_of_lt (lt_of_le_of_lt (by simpa [Real.dist_eq] using hvu s) hdist_u)
    linarith [abs_nonneg (v_lift s - u_lift s)]
  have hb2 : ∀ s : ℝ, |r2_v s - r2_u s| ≤ ε / (4 * C₁) := fun s ↦
    le_of_lt (by simpa [Real.dist_eq, r2_v, r2_u] using hδF (lt_of_le_of_lt (hvu s) hdist_F))
  have hsub1 := ODE.abs_periodicShiftedHarmonicInv_sub_le n
    (he.add (continuous_const.mul hv_cont)) (he.add (continuous_const.mul hu_cont))
    (M := ε / (2 * C₀)) hb1 t
  have hsub2 := abs_periodicShiftedHarmonicInvDeriv_sub_le n
    (hF_cont.comp hv_cont) (fun s ↦ by simp only [Function.comp_apply]; rw [hv_per s])
    (hF_cont.comp hu_cont) (fun s ↦ by simp only [Function.comp_apply]; rw [hu_per s])
    (M := ε / (4 * C₁)) hb2 t
  change |ODE.periodicShiftedHarmonicInv n r1_v t - ODE.periodicShiftedHarmonicInv n r1_u t| ≤
    C₀ * (ε / (2 * C₀)) at hsub1
  change |ODE.periodicShiftedHarmonicInvDeriv n r2_v t -
    ODE.periodicShiftedHarmonicInvDeriv n r2_u t| ≤ C₁ * (ε / (4 * C₁)) at hsub2
  have htri : |(ODE.periodicShiftedHarmonicInv n r1_v t -
        ODE.periodicShiftedHarmonicInvDeriv n r2_v t) -
      (ODE.periodicShiftedHarmonicInv n r1_u t -
        ODE.periodicShiftedHarmonicInvDeriv n r2_u t)| ≤
      |ODE.periodicShiftedHarmonicInv n r1_v t - ODE.periodicShiftedHarmonicInv n r1_u t| +
      |ODE.periodicShiftedHarmonicInvDeriv n r2_v t -
        ODE.periodicShiftedHarmonicInvDeriv n r2_u t| := by
    have : (ODE.periodicShiftedHarmonicInv n r1_v t -
          ODE.periodicShiftedHarmonicInvDeriv n r2_v t) -
        (ODE.periodicShiftedHarmonicInv n r1_u t -
          ODE.periodicShiftedHarmonicInvDeriv n r2_u t) =
        (ODE.periodicShiftedHarmonicInv n r1_v t - ODE.periodicShiftedHarmonicInv n r1_u t) -
        (ODE.periodicShiftedHarmonicInvDeriv n r2_v t -
          ODE.periodicShiftedHarmonicInvDeriv n r2_u t) := by ring
    rw [this]
    exact abs_sub _ _
  have hc1 : C₀ * (ε / (2 * C₀)) = ε / 2 := by field_simp
  have hc2 : C₁ * (ε / (4 * C₁)) = ε / 4 := by field_simp
  dsimp only [kormanLiOp_apply, r1_v, r1_u, r2_v, r2_u, u_lift, v_lift, Real.norm_eq_abs] at *
  linarith

/-- **Theorem 1.2 (`\lbl{thm:2}`, Lazer–Korman–Li)**: For an integer `n ≥ 1`, continuous
`2π`-periodic `e`, and continuous `f` whose Liénard primitive `F(x) = ∫_0^x f(z) dz` satisfies
`F(-∞) < F(x) < F(+∞)` (`\lbl{2}`), the condition `√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞))` is
necessary and sufficient for the existence of a `2π`-periodic classical solution of
`x'' + f(x)x' + n^2 x = e(t)` (`\lbl{1b}`). -/
theorem thm_lazer_korman_li {f e : ℝ → ℝ} {n : ℕ} {F_neg F_pos : ℝ}
    (hn : 1 ≤ n) (hf : Continuous f) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos) :
    (∃ x : ℝ → ℝ, ODE.IsPeriodicResonantSol f 0 n e x) ↔
      ODE.fourierAmp e n < 2 * (n : ℝ) * (F_pos - F_neg) := by
  have hF_cont : Continuous (ODE.lienardPrimitive f) := ODE.continuous_lienardPrimitive hf
  constructor
  · rintro ⟨x, hx⟩
    have hrange0 : Set.range (0 : ℝ → ℝ) = {0} := Set.range_const
    have hFl : BddBelow (Set.range (ODE.lienardPrimitive f)) :=
      ⟨F_neg, by rintro _ ⟨z, rfl⟩; exact le_of_lt (hF.2.2 z).1⟩
    have hFu : BddAbove (Set.range (ODE.lienardPrimitive f)) :=
      ⟨F_pos, by rintro _ ⟨z, rfl⟩; exact le_of_lt (hF.2.2 z).2⟩
    have hle_sup : sSup (Set.range (ODE.lienardPrimitive f)) ≤ F_pos :=
      csSup_le ⟨ODE.lienardPrimitive f 0, ⟨0, rfl⟩⟩
        (by rintro _ ⟨z, rfl⟩; exact le_of_lt (hF.2.2 z).2)
    have hge_inf : F_neg ≤ sInf (Set.range (ODE.lienardPrimitive f)) :=
      le_csInf ⟨ODE.lienardPrimitive f 0, ⟨0, rfl⟩⟩
        (by rintro _ ⟨z, rfl⟩; exact le_of_lt (hF.2.2 z).1)
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hF.2.1.eventually_const_lt (hF.2.2 0).2)
    have hF_nonconst : sInf (Set.range (ODE.lienardPrimitive f)) <
        sSup (Set.range (ODE.lienardPrimitive f)) :=
      lt_of_le_of_lt (csInf_le hFl ⟨0, rfl⟩)
        (lt_of_lt_of_le (hx₁ x₁ le_rfl) (le_csSup hFu ⟨x₁, rfl⟩))
    have hnec := prop_necessary_condition_bdd (g := 0) hn hf continuous_zero he
      hFl hFu (hrange0 ▸ bddBelow_singleton) (hrange0 ▸ bddAbove_singleton)
      (Or.inl hF_nonconst) hx
    rw [hrange0, csSup_singleton, csInf_singleton, sub_self, mul_zero, add_zero] at hnec
    have hn_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    nlinarith
  · intro hamp
    obtain ⟨M_F, hMF⟩ := hF.exists_abs_le
    obtain ⟨M_e, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (he.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))
    let M_e' : ℝ := max M_e 0
    have hMe' : ∀ t : ℝ, |e t| ≤ M_e' := by
      intro t
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      have hk_le : (k : ℝ) * (2 * Real.pi) ≤ t :=
        (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
      have hk_gt : t < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
      have hmem : t + (-k : ℤ) • (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [zsmul_eq_mul, Int.cast_neg]
        exact ⟨by linarith, by linarith⟩
      have hper : e t = e (t + (-k : ℤ) • (2 * Real.pi)) := by
        rw [zsmul_eq_mul]
        exact (he_per.int_mul (-k) t).symm
      rw [hper]
      exact le_trans (by simpa using hMe _ hmem) (le_max_left _ _)
    let M_w : ℝ := Real.sqrt 2 *
      ((1 + 4 * Real.pi * ((n : ℝ) + 1)) * M_F + (1 + 2 * Real.pi) * M_e')
    let δ₀ : ℝ := (2 * (n : ℝ) * (F_pos - F_neg) - ODE.fourierAmp e n) / (2 * (n : ℝ))
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
    obtain ⟨R_crit, hR_crit_pos, hR_crit⟩ := ODE.exists_large_amp_integral_mul_cos_ge hn hF_cont
      hF.1 hF.2.1 (M_w := max M_w 0) hδ₀
    let R_ball : ℝ := R_crit + max M_w 0 + 1
    have hR_ball_pos : 0 < R_ball := by positivity
    let T := kormanLiOp f e n hf he he_per
    have hT_cont : Continuous T := continuous_kormanLiOp hf he he_per hF
    let C₀ : ℝ := Real.pi / (ODE.shiftedFreq n * |Real.sin (ODE.shiftedFreq n * Real.pi)|)
    let C₁ : ℝ := Real.pi / |Real.sin (ODE.shiftedFreq n * Real.pi)|
    have hT_comp : IsCompact (closure (T '' Metric.closedBall 0 R_ball)) := by
      let M_rhs1 : ℝ := M_e' + (1 / 2 : ℝ) * R_ball
      let M₀ : ℝ := C₀ * M_rhs1 + C₁ * M_F
      let M₁ : ℝ := C₁ * M_rhs1 + M_F + ((n : ℝ) ^ 2 + 1 / 2) * (C₀ * M_F)
      refine ODE.isCompact_closure_of_uniform_bound_and_hasDerivAt (M₀ := M₀) (M₁ := M₁) ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩ t
        dsimp only [T, kormanLiOp]
        rw [ODE.periodicContinuousMap_coe]
        let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
        let rhs₁ : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * u_lift s
        let rhs₂ : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (u_lift s)
        have hu_le : ∀ s : ℝ, |u_lift s| ≤ R_ball := fun s ↦ by
          have : ‖u‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          exact (ContinuousMap.norm_coe_le_norm u (s : AddCircle (2 * Real.pi))).trans this
        have hb1 := ODE.abs_periodicShiftedHarmonicInv_le n (M := M_rhs1) (fun s ↦ by
          calc |rhs₁ s| ≤ |e s| + |(1 / 2 : ℝ) * u_lift s| := abs_add_le _ _
            _ = |e s| + (1 / 2 : ℝ) * |u_lift s| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            _ ≤ M_rhs1 := by dsimp only [M_rhs1]; linarith [hMe' s, hu_le s]) t
        have hb2 := ODE.abs_periodicShiftedHarmonicInvDeriv_le n (M := M_F)
          (fun s ↦ hMF (u_lift s)) t
        calc |ODE.periodicShiftedHarmonicInv n rhs₁ t -
              ODE.periodicShiftedHarmonicInvDeriv n rhs₂ t|
          _ ≤ |ODE.periodicShiftedHarmonicInv n rhs₁ t| +
              |ODE.periodicShiftedHarmonicInvDeriv n rhs₂ t| := abs_sub _ _
          _ ≤ M₀ := by dsimp only [M₀, C₀, C₁]; linarith
      · rintro _ ⟨u, hu, rfl⟩
        let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
        have hu_cont : Continuous u_lift :=
          u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
        have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun s ↦ by
          dsimp only [u_lift]
          have : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
              (s : AddCircle (2 * Real.pi)) := by
            rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
          rw [this]
        let rhs₁ : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * u_lift s
        let rhs₂ : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (u_lift s)
        have hrhs₁_cont : Continuous rhs₁ := he.add (continuous_const.mul hu_cont)
        have hrhs₁_per : Function.Periodic rhs₁ (2 * Real.pi) := fun s ↦ by
          dsimp only [rhs₁]; rw [he_per s, hu_per s]
        have hrhs₂_cont : Continuous rhs₂ := hF_cont.comp hu_cont
        have hrhs₂_per : Function.Periodic rhs₂ (2 * Real.pi) := fun s ↦ by
          dsimp only [rhs₂]; rw [hu_per s]
        refine ⟨fun t ↦ ODE.periodicShiftedHarmonicInvDeriv n rhs₁ t -
          (rhs₂ t - ((n : ℝ) ^ 2 + 1 / 2) * ODE.periodicShiftedHarmonicInv n rhs₂ t),
          fun t ↦ ?_, fun t ↦ ?_⟩
        · have heq : (fun s : ℝ ↦ T u (s : AddCircle (2 * Real.pi))) = fun s ↦
              ODE.periodicShiftedHarmonicInv n rhs₁ s -
                ODE.periodicShiftedHarmonicInvDeriv n rhs₂ s := by
            ext s; dsimp only [T]; rw [kormanLiOp_coe]
          rw [heq]
          exact (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs₁_cont hrhs₁_per t).sub
            (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₂_cont hrhs₂_per t)
        · have hu_le : ∀ s : ℝ, |u_lift s| ≤ R_ball := fun s ↦ by
            have : ‖u‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
            exact (ContinuousMap.norm_coe_le_norm u (s : AddCircle (2 * Real.pi))).trans this
          have hb1 := ODE.abs_periodicShiftedHarmonicInvDeriv_le n (M := M_rhs1) (fun s ↦ by
            calc |rhs₁ s| ≤ |e s| + |(1 / 2 : ℝ) * u_lift s| := abs_add_le _ _
              _ = |e s| + (1 / 2 : ℝ) * |u_lift s| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              _ ≤ M_rhs1 := by dsimp only [M_rhs1]; linarith [hMe' s, hu_le s]) t
          have hb2 := ODE.abs_periodicShiftedHarmonicInv_le n (M := M_F)
            (fun s ↦ hMF (u_lift s)) t
          have hshift_nonneg : 0 ≤ (n : ℝ) ^ 2 + 1 / 2 := by positivity
          calc |ODE.periodicShiftedHarmonicInvDeriv n rhs₁ t -
                (rhs₂ t - ((n : ℝ) ^ 2 + 1 / 2) * ODE.periodicShiftedHarmonicInv n rhs₂ t)|
            _ ≤ |ODE.periodicShiftedHarmonicInvDeriv n rhs₁ t| +
                |rhs₂ t - ((n : ℝ) ^ 2 + 1 / 2) * ODE.periodicShiftedHarmonicInv n rhs₂ t| :=
                abs_sub _ _
            _ ≤ |ODE.periodicShiftedHarmonicInvDeriv n rhs₁ t| +
                (|rhs₂ t| + |((n : ℝ) ^ 2 + 1 / 2) * ODE.periodicShiftedHarmonicInv n rhs₂ t|) := by
                gcongr; exact abs_sub _ _
            _ = |ODE.periodicShiftedHarmonicInvDeriv n rhs₁ t| +
                (|rhs₂ t| + ((n : ℝ) ^ 2 + 1 / 2) * |ODE.periodicShiftedHarmonicInv n rhs₂ t|) := by
                rw [abs_mul, abs_of_nonneg hshift_nonneg]
            _ ≤ M₁ := by
                dsimp only [M₁, C₀, C₁]
                have := hMF (u_lift t)
                nlinarith
    have hbd : ∀ u : C(AddCircle (2 * Real.pi), ℝ), ‖u‖ = R_ball →
        ∀ θ ∈ Ioo (0 : ℝ) 1, u ≠ θ • T u := by
      intro u hu_norm θ hθ hu_eq
      let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
      have hu_cont : Continuous u_lift :=
        u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
      have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun s ↦ by
        dsimp only [u_lift]
        have : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
            (s : AddCircle (2 * Real.pi)) := by
          rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
        rw [this]
      let rhs₁ : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * u_lift s
      let rhs₂ : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (u_lift s)
      have hrhs₁_cont : Continuous rhs₁ := he.add (continuous_const.mul hu_cont)
      have hrhs₁_per : Function.Periodic rhs₁ (2 * Real.pi) := fun s ↦ by
        dsimp only [rhs₁]; rw [he_per s, hu_per s]
      have hrhs₂_cont : Continuous rhs₂ := hF_cont.comp hu_cont
      have hrhs₂_per : Function.Periodic rhs₂ (2 * Real.pi) := fun s ↦ by
        dsimp only [rhs₂]; rw [hu_per s]
      have hu_val : ∀ s : ℝ, u_lift s = θ * (ODE.periodicShiftedHarmonicInv n rhs₁ s -
          ODE.periodicShiftedHarmonicInvDeriv n rhs₂ s) := by
        intro s
        have hpt := congrArg
          (fun fn : C(AddCircle (2 * Real.pi), ℝ) ↦ fn (s : AddCircle (2 * Real.pi))) hu_eq
        dsimp only [T, kormanLiOp, ContinuousMap.smul_apply, smul_eq_mul] at hpt
        rw [ODE.periodicContinuousMap_coe] at hpt
        exact hpt
      let y₁ : ℝ → ℝ := ODE.periodicShiftedHarmonicInv n rhs₁
      let y₁' : ℝ → ℝ := ODE.periodicShiftedHarmonicInvDeriv n rhs₁
      let y₂ : ℝ → ℝ := ODE.periodicShiftedHarmonicInv n rhs₂
      let y₂' : ℝ → ℝ := ODE.periodicShiftedHarmonicInvDeriv n rhs₂
      let y₂'' : ℝ → ℝ := fun s ↦ rhs₂ s - ((n : ℝ) ^ 2 + 1 / 2) * y₂ s
      let u' : ℝ → ℝ := fun s ↦ θ * (y₁' s - y₂'' s)
      have hu_deriv : ∀ s : ℝ, HasDerivAt u_lift (u' s) s := by
        intro s
        have heq : u_lift = fun r ↦ θ * (y₁ r - y₂' r) := funext hu_val
        rw [heq]
        exact ((ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs₁_cont hrhs₁_per s).sub
          (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₂_cont hrhs₂_per s)).const_mul θ
      have hu'_cont : Continuous u' := by
        dsimp only [u', y₁', y₂'', y₂]
        have hy1' : Continuous (ODE.periodicShiftedHarmonicInvDeriv n rhs₁) :=
          continuous_iff_continuousAt.mpr fun s ↦
            (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₁_cont hrhs₁_per s).continuousAt
        have hy2 : Continuous (ODE.periodicShiftedHarmonicInv n rhs₂) :=
          continuous_iff_continuousAt.mpr fun s ↦
            (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs₂_cont hrhs₂_per s).continuousAt
        fun_prop
      have hrhs₂_deriv : ∀ s : ℝ, HasDerivAt rhs₂ (f (u_lift s) * u' s) s := fun s ↦
        (ODE.hasDerivAt_lienardPrimitive hf (u_lift s)).comp s (hu_deriv s)
      let u'' : ℝ → ℝ := fun s ↦ θ * ((rhs₁ s - ((n : ℝ) ^ 2 + 1 / 2) * y₁ s) -
        (f (u_lift s) * u' s - ((n : ℝ) ^ 2 + 1 / 2) * y₂' s))
      have hu'_deriv : ∀ s : ℝ, HasDerivAt u' (u'' s) s := fun s ↦
        ((ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₁_cont hrhs₁_per s).sub
          ((hrhs₂_deriv s).sub ((ODE.hasDerivAt_periodicShiftedHarmonicInv n
            hrhs₂_cont hrhs₂_per s).const_mul ((n : ℝ) ^ 2 + 1 / 2)))).const_mul θ
      have hu'_per : Function.Periodic u' (2 * Real.pi) := fun s ↦ by
        dsimp only [u', y₁', y₂'', y₂]
        rw [ODE.periodic_periodicShiftedHarmonicInvDeriv n hrhs₁_per s,
          hrhs₂_per s, ODE.periodic_periodicShiftedHarmonicInv n hrhs₂_per s]
      have hu''_cont : Continuous u'' := by
        dsimp only [u'', y₁, y₂']
        have hy1 : Continuous (ODE.periodicShiftedHarmonicInv n rhs₁) :=
          continuous_iff_continuousAt.mpr fun s ↦
            (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs₁_cont hrhs₁_per s).continuousAt
        have hy2' : Continuous (ODE.periodicShiftedHarmonicInvDeriv n rhs₂) :=
          continuous_iff_continuousAt.mpr fun s ↦
            (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₂_cont hrhs₂_per s).continuousAt
        have hfu : Continuous (fun s ↦ f (u_lift s) * u' s) :=
          (hf.comp hu_cont).mul hu'_cont
        fun_prop
      let μ : ℝ := (1 - θ) / 2
      have hμ_pos : 0 < μ := by dsimp only [μ]; linarith [hθ.2]
      have hμ_le : μ ≤ 1 / 2 := by dsimp only [μ]; linarith [hθ.1]
      let p : ℝ → ℝ := fun s ↦ -θ * ODE.lienardPrimitive f (u_lift s)
      let p' : ℝ → ℝ := fun s ↦ -θ * (f (u_lift s) * u' s)
      let q : ℝ → ℝ := fun s ↦ θ * e s
      have hp_per : Function.Periodic p (2 * Real.pi) := fun s ↦ by
        dsimp only [p]; rw [hu_per s]
      have hp'_cont : Continuous p' := continuous_const.mul ((hf.comp hu_cont).mul hu'_cont)
      have hq_cont : Continuous q := continuous_const.mul he
      have hp_deriv : ∀ s : ℝ, HasDerivAt p (p' s) s := fun s ↦
        (hrhs₂_deriv s).const_mul (-θ)
      have hode : ∀ s : ℝ, u'' s + ((n : ℝ) ^ 2 + μ) * u_lift s = p' s + q s := by
        intro s
        dsimp only [u'', rhs₁, μ, p', q]
        rw [hu_val s]
        dsimp only [y₁, y₂']
        ring
      have hp_bnd : ∀ s : ℝ, |p s| ≤ M_F := fun s ↦ by
        dsimp only [p]
        rw [abs_mul, abs_neg, abs_of_pos hθ.1]
        nlinarith [hθ.2, hMF (u_lift s), abs_nonneg (ODE.lienardPrimitive f (u_lift s))]
      have hq_bnd : ∀ s : ℝ, |q s| ≤ M_e' := fun s ↦ by
        dsimp only [q]
        rw [abs_mul, abs_of_pos hθ.1]
        nlinarith [hθ.2, hMe' s, abs_nonneg (e s)]
      have hw_bnd : ∀ s : ℝ, |ODE.resonantCompl n u_lift s| ≤ max M_w 0 := fun s ↦
        (abs_resonantCompl_le_of_shifted_deriv_ode hn (le_of_lt hμ_pos) hμ_le hu_per hu'_per
          hp_per hu''_cont hp'_cont hq_cont hu_deriv hu'_deriv hp_deriv hode hp_bnd hq_bnd
          s).trans (le_max_left _ _)
      set a : ℝ := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u_lift s * Real.cos ((n : ℝ) * s)
      set b : ℝ := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u_lift s * Real.sin ((n : ℝ) * s)
      obtain ⟨φ, -, hφ⟩ := ODE.exists_phase_cos_eq a b
      let R₀ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      have hR₀_nonneg : 0 ≤ R₀ := Real.sqrt_nonneg _
      have hu_decomp : ∀ s : ℝ,
          u_lift s = R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s := fun s ↦ by
        rw [ODE.resonantCompl_apply, ODE.resonantProj_apply]
        have := hφ ((n : ℝ) * s)
        dsimp only [R₀, a, b] at this ⊢
        linarith
      have hR₀_lt : R₀ < R_crit := by
        by_contra! hR₀_ge
        let ψ : ℝ := φ - Real.pi / 2
        have hneg_sin_eq_cos : ∀ s : ℝ, -Real.sin ((n : ℝ) * s - φ) = Real.cos ((n : ℝ) * s - ψ) :=
          fun s ↦ by
            have : (n : ℝ) * s - φ = ((n : ℝ) * s - ψ) - Real.pi / 2 := by dsimp only [ψ]; ring
            rw [this, Real.sin_sub_pi_div_two]
            ring
        have hcos_c : Continuous (fun s : ℝ ↦ Real.cos ((n : ℝ) * s - φ)) :=
          Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
        have hsin_c : Continuous (fun s : ℝ ↦ Real.sin ((n : ℝ) * s - φ)) :=
          Real.continuous_sin.comp ((continuous_const.mul continuous_id).sub continuous_const)
        have hw_c : Continuous (ODE.resonantCompl n u_lift) :=
          ODE.continuous_resonantCompl n hu_cont
        have hproj_int : ∫ s in (0 : ℝ)..(2 * Real.pi),
            u_lift s * (-Real.sin ((n : ℝ) * s - φ)) = 0 := by
          have hsplit : ∀ s : ℝ, u_lift s * (-Real.sin ((n : ℝ) * s - φ)) =
              (-R₀ * (Real.cos ((n : ℝ) * s - φ) * Real.sin ((n : ℝ) * s - φ))) +
                ODE.resonantCompl n u_lift s * Real.cos ((n : ℝ) * s - ψ) := fun s ↦ by
            calc u_lift s * (-Real.sin ((n : ℝ) * s - φ))
              _ = (R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s) *
                    (-Real.sin ((n : ℝ) * s - φ)) := by rw [hu_decomp s]
              _ = (R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s) *
                    Real.cos ((n : ℝ) * s - ψ) := by rw [hneg_sin_eq_cos s]
              _ = (-R₀ * (Real.cos ((n : ℝ) * s - φ) * Real.sin ((n : ℝ) * s - φ))) +
                    ODE.resonantCompl n u_lift s * Real.cos ((n : ℝ) * s - ψ) := by
                  rw [← hneg_sin_eq_cos s]
                  ring
          have hcs_zero : ∫ s in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((n : ℝ) * s - φ) * Real.sin ((n : ℝ) * s - φ) = 0 := by
            have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
                HasDerivAt (fun r : ℝ ↦ -Real.cos ((n : ℝ) * r - φ) ^ 2 / (2 * (n : ℝ)))
                  (Real.cos ((n : ℝ) * s - φ) * Real.sin ((n : ℝ) * s - φ)) s := by
              intro s _
              have harg : HasDerivAt (fun r : ℝ ↦ (n : ℝ) * r - φ) (n : ℝ) s := by
                simpa using ((hasDerivAt_id s).const_mul (n : ℝ)).sub_const φ
              have hcos_d : HasDerivAt (fun r : ℝ ↦ Real.cos ((n : ℝ) * r - φ))
                  (-Real.sin ((n : ℝ) * s - φ) * (n : ℝ)) s :=
                HasDerivAt.comp s (Real.hasDerivAt_cos _) harg
              have hsq_d := (hcos_d.pow 2).neg.div_const (2 * (n : ℝ))
              have hn_ne : (n : ℝ) ≠ 0 := hnR.ne'
              refine hsq_d.congr_deriv ?_
              field_simp
              ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (Continuous.intervalIntegrable (by fun_prop) _ _)]
            have hcos_p : Real.cos ((n : ℝ) * (2 * Real.pi) - φ) =
                Real.cos ((n : ℝ) * 0 - φ) := by
              have : (n : ℝ) * (2 * Real.pi) - φ =
                  ((n : ℝ) * 0 - φ) + (n : ℕ) * (2 * Real.pi) := by ring
              rw [this, Real.cos_add_nat_mul_two_pi]
            simp [hcos_p]
          simp_rw [hsplit]
          rw [intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul (r := -R₀)
              (f := fun s ↦ Real.cos ((n : ℝ) * s - φ) * Real.sin ((n : ℝ) * s - φ)),
            hcs_zero, mul_zero, zero_add,
            integral_resonantCompl_mul_cos_sub_eq_zero hn hu_cont ψ]
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        let Φ : ℝ → ℝ := fun s ↦
          -u' s * Real.sin ((n : ℝ) * s - φ) + (n : ℝ) * u_lift s * Real.cos ((n : ℝ) * s - φ)
        have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
            ((u'' s + (n : ℝ) ^ 2 * u_lift s) * (-Real.sin ((n : ℝ) * s - φ))) s := by
          intro s
          have harg : HasDerivAt (fun r : ℝ ↦ (n : ℝ) * r - φ) (n : ℝ) s := by
            simpa using ((hasDerivAt_id s).const_mul (n : ℝ)).sub_const φ
          refine ((((hu'_deriv s).neg).mul harg.sin).add
            (((hu_deriv s).const_mul (n : ℝ)).mul harg.cos)).congr_deriv ?_
          simp only [Pi.neg_apply]
          ring
        have hΦ_per : Φ (2 * Real.pi) = Φ 0 := by
          have hu0 : u_lift (2 * Real.pi) = u_lift 0 := by simpa using hu_per 0
          have hu'0 : u' (2 * Real.pi) = u' 0 := by simpa using hu'_per 0
          have hcos_p : Real.cos ((n : ℝ) * (2 * Real.pi) - φ) = Real.cos ((n : ℝ) * 0 - φ) := by
            have : (n : ℝ) * (2 * Real.pi) - φ =
                ((n : ℝ) * 0 - φ) + (n : ℕ) * (2 * Real.pi) := by ring
            rw [this, Real.cos_add_nat_mul_two_pi]
          have hsin_p : Real.sin ((n : ℝ) * (2 * Real.pi) - φ) = Real.sin ((n : ℝ) * 0 - φ) := by
            have : (n : ℝ) * (2 * Real.pi) - φ =
                ((n : ℝ) * 0 - φ) + (n : ℕ) * (2 * Real.pi) := by ring
            rw [this, Real.sin_add_nat_mul_two_pi]
          dsimp only [Φ]
          rw [hu0, hu'0, hcos_p, hsin_p]
        have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΦ_deriv s)
          (((hu''_cont.add (continuous_const.mul hu_cont)).mul hsin_c.neg).intervalIntegrable 0
            (2 * Real.pi))
        rw [hΦ_per, sub_self] at hftc1
        have hid1 : ∀ s : ℝ, (p' s + q s) * (-Real.sin ((n : ℝ) * s - φ)) =
            (u'' s + (n : ℝ) ^ 2 * u_lift s) * (-Real.sin ((n : ℝ) * s - φ)) +
              μ * (u_lift s * (-Real.sin ((n : ℝ) * s - φ))) := fun s ↦ by
          rw [← hode s]; ring
        have hibp1 : (0 : ℝ) =
            ∫ s in (0 : ℝ)..(2 * Real.pi), (p' s + q s) * (-Real.sin ((n : ℝ) * s - φ)) := by
          simp_rw [hid1]
          rw [intervalIntegral.integral_add, hftc1, zero_add,
            intervalIntegral.integral_const_mul (r := μ)
              (f := fun s ↦ u_lift s * (-Real.sin ((n : ℝ) * s - φ))), hproj_int, mul_zero]
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        let Ψ : ℝ → ℝ := fun s ↦
          -ODE.lienardPrimitive f (u_lift s) * Real.sin ((n : ℝ) * s - φ)
        have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ
            (-f (u_lift s) * u' s * Real.sin ((n : ℝ) * s - φ) -
              (n : ℝ) * ODE.lienardPrimitive f (u_lift s) * Real.cos ((n : ℝ) * s - φ)) s := by
          intro s
          have harg : HasDerivAt (fun r : ℝ ↦ (n : ℝ) * r - φ) (n : ℝ) s := by
            simpa using ((hasDerivAt_id s).const_mul (n : ℝ)).sub_const φ
          refine (((hrhs₂_deriv s).neg).mul harg.sin).congr_deriv ?_
          simp only [Pi.neg_apply, rhs₂]
          ring
        have hΨ_per : Ψ (2 * Real.pi) = Ψ 0 := by
          have hu0 : u_lift (2 * Real.pi) = u_lift 0 := by simpa using hu_per 0
          have hsin_p : Real.sin ((n : ℝ) * (2 * Real.pi) - φ) = Real.sin ((n : ℝ) * 0 - φ) := by
            have : (n : ℝ) * (2 * Real.pi) - φ =
                ((n : ℝ) * 0 - φ) + (n : ℕ) * (2 * Real.pi) := by ring
            rw [this, Real.sin_add_nat_mul_two_pi]
          dsimp only [Ψ]
          rw [hu0, hsin_p]
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΨ_deriv s)
          (((((hf.comp hu_cont).neg).mul hu'_cont).mul hsin_c |>.sub
            ((continuous_const.mul (hF_cont.comp hu_cont)).mul hcos_c)).intervalIntegrable 0
              (2 * Real.pi))
        rw [hΨ_per, sub_self] at hftc2
        have hp_int : ∫ s in (0 : ℝ)..(2 * Real.pi), p' s * (-Real.sin ((n : ℝ) * s - φ)) =
            -θ * ((n : ℝ) * ∫ s in (0 : ℝ)..(2 * Real.pi),
              ODE.lienardPrimitive f (R₀ * Real.cos ((n : ℝ) * s - φ) +
                ODE.resonantCompl n u_lift s) * Real.cos ((n : ℝ) * s - φ)) := by
          have hrew_p : ∀ s : ℝ, p' s * (-Real.sin ((n : ℝ) * s - φ)) =
              (-θ) * (-f (u_lift s) * u' s * Real.sin ((n : ℝ) * s - φ) -
                (n : ℝ) * ODE.lienardPrimitive f (u_lift s) * Real.cos ((n : ℝ) * s - φ)) +
              (-θ) * ((n : ℝ) * (ODE.lienardPrimitive f (R₀ * Real.cos ((n : ℝ) * s - φ) +
                ODE.resonantCompl n u_lift s) * Real.cos ((n : ℝ) * s - φ))) := fun s ↦ by
            rw [← hu_decomp s]
            dsimp only [p']
            ring
          simp_rw [hrew_p]
          rw [intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul (r := -θ), hftc2, mul_zero, zero_add,
            intervalIntegral.integral_const_mul (r := -θ),
            intervalIntegral.integral_const_mul (r := (n : ℝ))]
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        have hq_int : ∫ s in (0 : ℝ)..(2 * Real.pi), q s * (-Real.sin ((n : ℝ) * s - φ)) ≤
            θ * ODE.fourierAmp e n := by
          have hrew_q : ∀ s : ℝ, q s * (-Real.sin ((n : ℝ) * s - φ)) =
              θ * (Real.cos ψ * (e s * Real.cos ((n : ℝ) * s)) +
                Real.sin ψ * (e s * Real.sin ((n : ℝ) * s))) := fun s ↦ by
            dsimp only [q]
            rw [hneg_sin_eq_cos s, Real.cos_sub]
            ring
          simp_rw [hrew_q]
          rw [intervalIntegral.integral_const_mul (r := θ), intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul (r := Real.cos ψ),
            intervalIntegral.integral_const_mul (r := Real.sin ψ),
            ← ODE.fourierCosCoeff_apply, ← ODE.fourierSinCoeff_apply]
          · obtain ⟨δ_e, -, hδ_e⟩ :=
              ODE.exists_phase_cos_eq (ODE.fourierCosCoeff e n) (ODE.fourierSinCoeff e n)
            have hcomb := hδ_e ψ
            rw [← ODE.fourierAmp_apply] at hcomb
            have hcos_le : Real.cos (ψ - δ_e) ≤ 1 := Real.cos_le_one _
            have hamp_le : Real.cos ψ * ODE.fourierCosCoeff e n +
                Real.sin ψ * ODE.fourierSinCoeff e n ≤ ODE.fourierAmp e n := by
              nlinarith [ODE.fourierAmp_nonneg e n]
            exact mul_le_mul_of_nonneg_left hamp_le (le_of_lt hθ.1)
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        have hrhs_split :
            ∫ s in (0 : ℝ)..(2 * Real.pi), (p' s + q s) * (-Real.sin ((n : ℝ) * s - φ)) =
              (∫ s in (0 : ℝ)..(2 * Real.pi), p' s * (-Real.sin ((n : ℝ) * s - φ))) +
                ∫ s in (0 : ℝ)..(2 * Real.pi), q s * (-Real.sin ((n : ℝ) * s - φ)) := by
          have : ∀ s : ℝ, (p' s + q s) * (-Real.sin ((n : ℝ) * s - φ)) =
              p' s * (-Real.sin ((n : ℝ) * s - φ)) + q s * (-Real.sin ((n : ℝ) * s - φ)) :=
            fun s ↦ by ring
          simp_rw [this]
          exact intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
        have hF_int := hR_crit R₀ hR₀_ge φ (ODE.resonantCompl n u_lift) hw_c hw_bnd
        have hn_F_ge : (n : ℝ) * (2 * (F_pos - F_neg) - δ₀) ≤
            (n : ℝ) * ∫ s in (0 : ℝ)..(2 * Real.pi),
              ODE.lienardPrimitive f (R₀ * Real.cos ((n : ℝ) * s - φ) +
                ODE.resonantCompl n u_lift s) * Real.cos ((n : ℝ) * s - φ) :=
          mul_le_mul_of_nonneg_left hF_int (le_of_lt hnR)
        have hδ₀_mul : (n : ℝ) * (2 * (F_pos - F_neg) - δ₀) =
            (2 * (n : ℝ) * (F_pos - F_neg) + ODE.fourierAmp e n) / 2 := by
          dsimp only [δ₀]
          have hn_ne : (n : ℝ) ≠ 0 := hnR.ne'
          field_simp
          ring
        have hp_upper : ∫ s in (0 : ℝ)..(2 * Real.pi), p' s * (-Real.sin ((n : ℝ) * s - φ)) ≤
            -θ * ((2 * (n : ℝ) * (F_pos - F_neg) + ODE.fourierAmp e n) / 2) := by
          rw [hp_int]
          nlinarith [hθ.1]
        have hsum_neg :
            (∫ s in (0 : ℝ)..(2 * Real.pi), p' s * (-Real.sin ((n : ℝ) * s - φ))) +
              ∫ s in (0 : ℝ)..(2 * Real.pi), q s * (-Real.sin ((n : ℝ) * s - φ)) < 0 := by
          have hstrict : -θ * ((2 * (n : ℝ) * (F_pos - F_neg) + ODE.fourierAmp e n) / 2) +
              θ * ODE.fourierAmp e n < 0 := by
            have hdiff_pos : 0 < (2 * (n : ℝ) * (F_pos - F_neg) - ODE.fourierAmp e n) / 2 := by
              linarith
            have hprod := mul_pos hθ.1 hdiff_pos
            linarith
          linarith
        linarith
      have hu_strict : ‖u‖ < R_ball := by
        rw [ContinuousMap.norm_lt_iff _ hR_ball_pos]
        intro x
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
        change |u_lift s| < R_ball
        calc |u_lift s|
          _ = |R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s| := by
              rw [hu_decomp s]
          _ ≤ |R₀ * Real.cos ((n : ℝ) * s - φ)| + |ODE.resonantCompl n u_lift s| := abs_add_le _ _
          _ ≤ R₀ * 1 + max M_w 0 := by
              rw [abs_mul, abs_of_nonneg hR₀_nonneg]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hR₀_nonneg) (hw_bnd s)
          _ < R_ball := by dsimp only [R_ball]; linarith
      linarith
    obtain ⟨u, -, hfix⟩ := TauCeti.leraySchauderFixedPoint_closedBall hR_ball_pos
      hT_cont.continuousOn hT_comp hbd
    let x : ℝ → ℝ := fun t ↦ u (t : AddCircle (2 * Real.pi))
    have hx_cont : Continuous x := u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
    have hx_per : Function.Periodic x (2 * Real.pi) := fun t ↦ by
      dsimp only [x]
      have : ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          (t : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [this]
    let rhs₁ : ℝ → ℝ := fun s ↦ e s + (1 / 2 : ℝ) * x s
    let rhs₂ : ℝ → ℝ := fun s ↦ ODE.lienardPrimitive f (x s)
    have hrhs₁_cont : Continuous rhs₁ := he.add (continuous_const.mul hx_cont)
    have hrhs₁_per : Function.Periodic rhs₁ (2 * Real.pi) := fun s ↦ by
      dsimp only [rhs₁]; rw [he_per s, hx_per s]
    have hrhs₂_cont : Continuous rhs₂ := hF_cont.comp hx_cont
    have hrhs₂_per : Function.Periodic rhs₂ (2 * Real.pi) := fun s ↦ by
      dsimp only [rhs₂]; rw [hx_per s]
    have hx_eq : ∀ t : ℝ, x t = ODE.periodicShiftedHarmonicInv n rhs₁ t -
        ODE.periodicShiftedHarmonicInvDeriv n rhs₂ t := fun t ↦ by
      have hpt := congrArg
        (fun fn : C(AddCircle (2 * Real.pi), ℝ) ↦ fn (t : AddCircle (2 * Real.pi))) hfix.eq
      dsimp only [T, rhs₁, rhs₂] at hpt ⊢
      rw [kormanLiOp_coe] at hpt
      exact hpt.symm
    let x' : ℝ → ℝ := fun t ↦ ODE.periodicShiftedHarmonicInvDeriv n rhs₁ t -
      (rhs₂ t - ((n : ℝ) ^ 2 + 1 / 2) * ODE.periodicShiftedHarmonicInv n rhs₂ t)
    have hx_deriv : ∀ t : ℝ, HasDerivAt x (x' t) t := by
      intro t
      have heq : x = fun r ↦ ODE.periodicShiftedHarmonicInv n rhs₁ r -
          ODE.periodicShiftedHarmonicInvDeriv n rhs₂ r := funext hx_eq
      rw [heq]
      exact (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs₁_cont hrhs₁_per t).sub
        (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₂_cont hrhs₂_per t)
    have hderiv_eq : deriv x = x' := funext fun t ↦ (hx_deriv t).deriv
    have hrhs₂_deriv : ∀ t : ℝ, HasDerivAt rhs₂ (f (x t) * x' t) t := fun t ↦
      (ODE.hasDerivAt_lienardPrimitive hf (x t)).comp t (hx_deriv t)
    refine ⟨x, (ODE.isPeriodicResonantSol_iff f 0 n e x).mpr ⟨⟨?_, ?_⟩, hx_per⟩⟩
    · intro t
      rw [hderiv_eq]
      exact hx_deriv t
    · intro t
      rw [hderiv_eq]
      refine ((ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs₁_cont hrhs₁_per t).sub
        ((hrhs₂_deriv t).sub ((ODE.hasDerivAt_periodicShiftedHarmonicInv n
          hrhs₂_cont hrhs₂_per t).const_mul ((n : ℝ) ^ 2 + 1 / 2)))).congr_deriv ?_
      have hsol_t := hx_eq t
      dsimp only [rhs₁, rhs₂, Pi.zero_apply] at *
      have hbilin : ((n : ℝ) ^ 2 + 1 / 2) * x t =
          ((n : ℝ) ^ 2 + 1 / 2) *
              ODE.periodicShiftedHarmonicInv n (fun s ↦ e s + 1 / 2 * x s) t -
            ((n : ℝ) ^ 2 + 1 / 2) *
              ODE.periodicShiftedHarmonicInvDeriv n (fun s ↦ ODE.lienardPrimitive f (x s)) t := by
        rw [hsol_t]; ring
      have hneg_f : (-f (x t)) * x' t = -(f (x t) * x' t) := by ring
      linarith

end Papers.arxiv_2512_14940
