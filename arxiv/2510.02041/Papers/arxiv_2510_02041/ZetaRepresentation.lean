module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Euler–Maclaurin Representation of `ζ'(s)`, Remainder Bound, and Exponential-Sum Convexity

This module formalizes the Euler–Maclaurin derivative formula for `riemannZeta` and the
auxiliary estimates from Section 2 of Liu, Ma, Chang, and Xiong (`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.zetaTermA`, `Papers.arxiv_2510_02041.zetaTermB`,
  `Papers.arxiv_2510_02041.zetaTermC`, `Papers.arxiv_2510_02041.zetaTermD`,
  `Papers.arxiv_2510_02041.zetaErrE`,
  `Papers.arxiv_2510_02041.deriv_riemannZeta_eq_neg_sum_add_err`: differentiation of the
  order-0 Euler–Maclaurin representation of `riemannZeta s` on `0 < s.re`, `s ≠ 1` (`N ≥ 1`).
- `Papers.arxiv_2510_02041.lemma2_3`, `Papers.arxiv_2510_02041.norm_zetaErrE_le_of_exp_two_le`,
  `Papers.arxiv_2510_02041.norm_zetaErrE_le_of_exp_six_le`: explicit upper bounds on the
  Euler–Maclaurin remainder `zetaErrE ⌊t^2⌋₊ (1/2 + t * I)` for `t ≥ exp 2` and `t ≥ exp 6`.
- `Papers.arxiv_2510_02041.subsetExpMax`, `Papers.arxiv_2510_02041.lemma2_5`,
  `Papers.arxiv_2510_02041.norm_sum_mul_le_of_antitone_pos`: convexity-at-vertices bound for
  exponential sums with non-decreasing positive weights and Abel partial-sum bound for
  non-increasing positive weights.

## Source correspondence

- `riemann-zeta.tex` Section 2, Eq. `\label{3}` (lines 168–182): `zetaTermA`, `zetaTermB`,
  `zetaTermC`, `zetaTermD`, `zetaErrE`, `deriv_riemannZeta_eq_neg_sum_add_err`.
- `riemann-zeta.tex` Section 2, Lemma `\label{lemma2.3}` (Eq. `\label{4}`, lines 184–213) and
  Section 3–4 Eqs. `\label{51}` (lines 372, 394): `lemma2_3`, `norm_zetaErrE_le_of_exp_two_le`,
  `norm_zetaErrE_le_of_exp_six_le`.
- `riemann-zeta.tex` Section 2, Lemma `\label{lemma2.5}` (lines 327–359): `subsetExpMax`,
  `lemma2_5`, `norm_sum_mul_le_of_antitone_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset

namespace Papers.arxiv_2510_02041

/-! ### Euler–Maclaurin representation of `ζ'(s)` (Eq. `\label{3}`) -/

/-- First Euler–Maclaurin tail term `A(N, s) = -∫_N^∞ (u - ⌊u⌋₊) u^{-(s + 1)} du`. -/
noncomputable def zetaTermA (N : ℕ) (s : ℂ) : ℂ :=
  -∫ u in Ioi (N : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))

/-- Second Euler–Maclaurin tail term `B(N, s) = s ∫_N^∞ (u - ⌊u⌋₊) u^{-(s + 1)} log u du`. -/
noncomputable def zetaTermB (N : ℕ) (s : ℂ) : ℂ :=
  s * ∫ u in Ioi (N : ℝ),
    ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ)

/-- Third Euler–Maclaurin boundary term `C(N, s) = -1 / ((s - 1)^2 N^{s - 1})`. -/
noncomputable def zetaTermC (N : ℕ) (s : ℂ) : ℂ :=
  -(1 / ((s - 1) ^ 2 * (N : ℂ) ^ (s - 1)))

/-- Fourth Euler–Maclaurin boundary term `D(N, s) = -log N / ((s - 1) N^{s - 1})`. -/
noncomputable def zetaTermD (N : ℕ) (s : ℂ) : ℂ :=
  -((Real.log N : ℂ) / ((s - 1) * (N : ℂ) ^ (s - 1)))

/-- Combined Euler–Maclaurin remainder `E(N, s) = A(N, s) + B(N, s) + C(N, s) + D(N, s)`. -/
noncomputable def zetaErrE (N : ℕ) (s : ℂ) : ℂ :=
  zetaTermA N s + zetaTermB N s + zetaTermC N s + zetaTermD N s

/-- Definitional unfolding lemma for `zetaTermD`. -/
@[simp] theorem zetaTermD_def (N : ℕ) (s : ℂ) :
    zetaTermD N s = -((Real.log N : ℂ) / ((s - 1) * (N : ℂ) ^ (s - 1))) := rfl

/-- Definitional unfolding lemma for `zetaErrE`. -/
@[simp] theorem zetaErrE_def (N : ℕ) (s : ℂ) :
    zetaErrE N s = zetaTermA N s + zetaTermB N s + zetaTermC N s + zetaTermD N s := rfl

private lemma aestronglyMeasurable_ofReal_cpow_Ioi {N : ℕ} (hN : 1 ≤ N) (c : ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ c) (volume.restrict (Ioi (N : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro u hu
  exact (Complex.continuousAt_ofReal_cpow_const u c
    (Or.inr (hNpos.trans hu).ne')).continuousWithinAt

private lemma measurable_sawtooth_ofReal :
    Measurable (fun u : ℝ ↦ ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))

private lemma integrableOn_rpow_log_Ioi {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(α + 1)) * Real.log u) (Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom : IntegrableOn (fun u : ℝ ↦ (2 / α) * u ^ (-(α / 2 + 1))) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(α / 2 + 1) < -1) hNpos).const_mul _
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
    have hu_pos : 0 < u := hNpos.trans hu
    exact ((continuousAt_id.rpow_const (Or.inl hu_pos.ne')).mul
      (Real.continuousAt_log hu_pos.ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt1 : 1 < u := lt_of_le_of_lt (by exact_mod_cast hN) hu
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
      abs_of_pos (Real.log_pos hu_gt1)]
    have hlog_le : Real.log u ≤ u ^ (α / 2) / (α / 2) :=
      Real.log_le_rpow_div hu_pos.le (by positivity : 0 < α / 2)
    calc u ^ (-(α + 1)) * Real.log u
        ≤ u ^ (-(α + 1)) * (u ^ (α / 2) / (α / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hu_pos.le _)
      _ = (2 / α) * (u ^ (-(α + 1)) * u ^ (α / 2)) := by ring
      _ = (2 / α) * u ^ (-(α / 2 + 1)) := by
          rw [← Real.rpow_add hu_pos]; congr 2; ring

private lemma integrableOn_sawtooth_cpow_Ioi {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(s.re + 1))) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  refine hdom.mono' (measurable_sawtooth_ofReal.aestronglyMeasurable.mul
    (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := hNpos.trans hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
    Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  simp only [neg_re, add_re, one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (by linarith [Nat.lt_floor_add_one u])

private lemma integrableOn_sawtooth_cpow_log_Ioi {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun u : ℝ ↦ ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ))
      (Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom := integrableOn_rpow_log_Ioi hN hs
  refine hdom.mono' ?_ ?_
  · have hlog_m : Measurable (fun u : ℝ ↦ (Real.log u : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp Real.measurable_log
    exact ((measurable_sawtooth_ofReal.aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))).mul hlog_m.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt1 : 1 < u := lt_of_le_of_lt (by exact_mod_cast hN) hu
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
      abs_of_pos (Real.log_pos hu_gt1), Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp only [neg_re, add_re, one_re]
    calc (u - (⌊u⌋₊ : ℝ)) * u ^ (-(s.re + 1)) * Real.log u
        ≤ 1 * u ^ (-(s.re + 1)) * Real.log u := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [Nat.lt_floor_add_one u]) (Real.rpow_nonneg hu_pos.le _))
            (Real.log_nonneg hu_gt1.le)
      _ = u ^ (-(s.re + 1)) * Real.log u := by ring

private lemma hasDerivAt_sawtooth_integral {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ u in Ioi (N : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))
      (-∫ u in Ioi (N : ℝ),
        ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ)) s := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set r : ℝ := s.re / 2
  have hr_pos : 0 < r := by positivity
  let F : ℂ → ℝ → ℂ := fun z u ↦ ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1))
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    -((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)) * (Real.log u : ℂ)
  have hball_re : ∀ z ∈ Metric.ball s r, r < z.re := fun z hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 := (Complex.abs_re_le_norm (z - s)).trans_lt hz
    have h2 := (abs_lt.mp h1).1
    simp only [Complex.sub_re] at h2
    dsimp [r] at h2 ⊢; linarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioi (N : ℝ)))
    (Metric.ball_mem_nhds s hr_pos)
    (Eventually.of_forall fun z ↦ measurable_sawtooth_ofReal.aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(z + 1))))
    (integrableOn_sawtooth_cpow_Ioi hN hs)
    (by
      have hlog_m : Measurable (fun u : ℝ ↦ (Real.log u : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp Real.measurable_log
      exact ((measurable_sawtooth_ofReal.neg.aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))).mul hlog_m.aestronglyMeasurable))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
      have hu_gt1 : 1 < u := lt_of_le_of_lt (by exact_mod_cast hN) hu
      have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
      have hrz : r < z.re := hball_re z hz
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
        abs_of_pos (Real.log_pos hu_gt1), Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      simp only [neg_re, add_re, one_re]
      calc (u - (⌊u⌋₊ : ℝ)) * u ^ (-(z.re + 1)) * Real.log u
          ≤ 1 * u ^ (-(r + 1)) * Real.log u := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul
              (by linarith [Nat.lt_floor_add_one u])
              (Real.rpow_le_rpow_of_exponent_le hu_gt1.le (by linarith))
              (Real.rpow_nonneg hu_pos.le _) zero_le_one) (Real.log_nonneg hu_gt1.le)
        _ = u ^ (-(r + 1)) * Real.log u := by ring)
    (integrableOn_rpow_log_Ioi hN hr_pos)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
      have hu_pos : 0 < u := hNpos.trans hu
      have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      have hexp : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1) z :=
        ((hasDerivAt_id z).add_const 1).neg
      have hcp := hexp.const_cpow (Or.inl hu_ne)
      refine (hcp.const_mul ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ)).congr_deriv ?_
      dsimp [F']
      rw [← Complex.ofReal_log hu_pos.le]
      ring)
  refine hd.2.congr_deriv ?_
  dsimp [F']
  simp_rw [neg_mul]
  exact integral_neg _

/-- **Euler–Maclaurin formula for `ζ'(s)`** (`riemann-zeta.tex` Eq. `\label{3}`, lines 168–182):
for `0 < s.re`, `s ≠ 1`, and `1 ≤ N`,
`deriv riemannZeta s = -∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s) + zetaErrE N s`. -/
theorem deriv_riemannZeta_eq_neg_sum_add_err {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s =
      -(∑ n ∈ Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) + zetaErrE N s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ne
  have hsU : s ∈ U := ⟨hs, hs1⟩
  let G : ℂ → ℂ := fun z ↦
    (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) / (z - 1) -
      z * ∫ u in Ioi (N : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1))
  have hev : riemannZeta =ᶠ[𝓝 s] G := by
    filter_upwards [hU_open.mem_nhds hsU] with z hz
    exact RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral hN hz.1 hz.2
  rw [hev.deriv_eq]
  have hd_sum : HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z))
      (-(∑ n ∈ Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))) s := by
    have h1 : HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z))
        (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s) * Complex.log (n : ℂ) * (-1)) s := by
      refine HasDerivAt.fun_sum fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      exact (hasDerivAt_id s).neg.const_cpow (Or.inl hn0)
    refine h1.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    ring
  have hd_pole : HasDerivAt (fun z : ℂ ↦ (N : ℂ) ^ (1 - z) / (z - 1))
      (zetaTermC N s + zetaTermD N s) s := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hnum : HasDerivAt (fun z : ℂ ↦ (N : ℂ) ^ (1 - z))
        ((N : ℂ) ^ (1 - s) * Complex.log (N : ℂ) * (-1)) s :=
      ((hasDerivAt_id s).const_sub (1 : ℂ)).const_cpow (Or.inl hN0)
    have hden : HasDerivAt (fun z : ℂ ↦ z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    refine (hnum.div hden hs1').congr_deriv ?_
    have hNpow_ne : (N : ℂ) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
    have hpow_rel : (N : ℂ) ^ (1 - s) * (N : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hN0, show 1 - s + (s - 1) = 0 by ring, Complex.cpow_zero]
    dsimp [zetaTermC, zetaTermD]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le]
    field_simp [hs1', hNpow_ne]
    calc (N : ℂ) ^ (1 - s) * (-((Real.log N : ℂ) * (s - 1)) - 1) * (N : ℂ) ^ (s - 1)
        = ((N : ℂ) ^ (1 - s) * (N : ℂ) ^ (s - 1)) * (-((Real.log N : ℂ) * (s - 1)) - 1) := by
          ring
      _ = 1 * (-((Real.log N : ℂ) * (s - 1)) - 1) := by rw [hpow_rel]
      _ = -1 + -((Real.log N : ℂ) * (s - 1)) := by ring
  have hd_tail : HasDerivAt
      (fun z : ℂ ↦ z * ∫ u in Ioi (N : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))
      (-(zetaTermA N s + zetaTermB N s)) s := by
    refine ((hasDerivAt_id s).mul (hasDerivAt_sawtooth_integral hN hs)).congr_deriv ?_
    dsimp [zetaTermA, zetaTermB]
    ring
  have hdG : HasDerivAt G
      (-(∑ n ∈ Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) + zetaErrE N s) s := by
    refine ((hd_sum.add hd_pole).sub hd_tail).congr_deriv ?_
    dsimp [zetaErrE]
    ring
  exact hdG.deriv

/-! ### Remainder bound on the critical line (Lemma 2.3) -/

private lemma integral_Ioi_rpow_log_eq {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∫ u in Ioi (N : ℝ), u ^ (-(α + 1)) * Real.log u =
      (α * Real.log N + 1) / (α ^ 2 * (N : ℝ) ^ α) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint := integrableOn_rpow_log_Ioi hN hα
  have hlim := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  let F : ℝ → ℝ := fun x ↦ -((α * Real.log x + 1) / α ^ 2) * x ^ (-α)
  have heval : ∀ᶠ R : ℝ in atTop,
      ∫ u in (N : ℝ)..R, u ^ (-(α + 1)) * Real.log u = F R - F N := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with R hR
    have hF : ∀ u ∈ uIcc (N : ℝ) R, HasDerivAt F (u ^ (-(α + 1)) * Real.log u) u := by
      intro u hu; rw [uIcc_of_le hR] at hu
      have hu_pos : 0 < u := hNpos.trans_le hu.1
      have hd1 : HasDerivAt (fun x : ℝ ↦ -((α * Real.log x + 1) / α ^ 2))
          (-(α * (1 / u) / α ^ 2)) u := by
        have h :=
          (((Real.hasDerivAt_log hu_pos.ne').const_mul α).add_const 1).div_const
            (α ^ 2) |>.neg
        exact h.congr_deriv (by simp [one_div])
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) ((-α) * u ^ (-α - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      refine (hd1.mul hd2).congr_deriv ?_
      have hpow1 : (1 / u) * u ^ (-α) = u ^ (-(α + 1)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; ring
      have hpow2 : u ^ (-α - 1) = u ^ (-(α + 1)) := by congr 1; ring
      rw [hpow2]
      calc -(α * (1 / u) / α ^ 2) * u ^ (-α) +
              -((α * Real.log u + 1) / α ^ 2) * (-α * u ^ (-(α + 1)))
          = -(1 / α) * ((1 / u) * u ^ (-α)) +
              ((α * Real.log u + 1) / α) * u ^ (-(α + 1)) := by
            field_simp [hα.ne']
        _ = (-(1 / α) + (α * Real.log u + 1) / α) * u ^ (-(α + 1)) := by rw [hpow1]; ring
        _ = u ^ (-(α + 1)) * Real.log u := by field_simp [hα.ne']; ring
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-(α + 1)) * Real.log u) (uIcc (N : ℝ) R) := by
      intro u hu; rw [uIcc_of_le hR] at hu
      have hu_pos : 0 < u := hNpos.trans_le hu.1
      exact ((continuousAt_id.rpow_const (Or.inl hu_pos.ne')).mul
        (Real.continuousAt_log hu_pos.ne')).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
  have hlimF : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -((α * Real.log R + 1) / α ^ 2) * R ^ (-α)) atTop (𝓝 0) := by
      have hsub : (fun R : ℝ ↦ -((α * Real.log R + 1) / α ^ 2) * R ^ (-α)) =
          fun R : ℝ ↦ -(1 / α) * (Real.log R * R ^ (-α)) - (1 / α ^ 2) * R ^ (-α) := by
        ext R; field_simp [hα.ne']; ring
      rw [hsub]
      have hl1 : Tendsto (fun R : ℝ ↦ Real.log R * R ^ (-α)) atTop (𝓝 0) := by
        have h := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
        refine h.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
        dsimp only
        rw [Real.rpow_neg hR.le, div_eq_mul_inv]
      have hl2 : Tendsto (fun R : ℝ ↦ R ^ (-α)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hα
      have hcomb := (hl1.const_mul (-(1 / α))).sub (hl2.const_mul (1 / α ^ 2))
      simpa [one_div] using hcomb
    exact h1
  have hlim2 : Tendsto (fun R : ℝ ↦ F R - F N) atTop (𝓝 (-F N)) := by
    simpa using hlimF.sub tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim (hlim2.congr' (heval.mono fun _ h ↦ h.symm))
  rw [heq]
  dsimp [F]
  rw [Real.rpow_neg hNpos.le, neg_mul, neg_neg, div_mul_eq_div_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_assoc]

/-- **Lemma 2.3** (`\label{lemma2.3}`, Eq. `\label{4}`, lines 184–213): for `s = 1/2 + i t` with
`1 < t` and `N = ⌊t^2⌋₊`,
`|E(N, s)| ≤ |A| + |B| + |C| + |D| ≤
  2 / √(t^2 - 1) + √((4 t^2 + 1) / (t^2 - 1)) (2 log t + 2) + 1 / t + 2 log t`. -/
theorem lemma2_3 {t : ℝ} (ht : 1 < t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    let N : ℕ := ⌊t ^ 2⌋₊
    ‖zetaErrE N s‖ ≤
      ‖zetaTermA N s‖ + ‖zetaTermB N s‖ + ‖zetaTermC N s‖ + ‖zetaTermD N s‖ ∧
    ‖zetaTermA N s‖ + ‖zetaTermB N s‖ + ‖zetaTermC N s‖ + ‖zetaTermD N s‖ ≤
      2 / Real.sqrt (t ^ 2 - 1) +
        Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) +
        1 / t + 2 * Real.log t := by
  intro s N
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have ht2_gt1 : 1 < t ^ 2 := by nlinarith
  have ht2_sub_pos : 0 < t ^ 2 - 1 := by linarith
  have hN_gt : t ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor (t ^ 2)
  have hN_le : (N : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0, Nat.cast_zero] at hN_gt; linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_norm : ‖s‖ = Real.sqrt (1 / 4 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hs_re, hs_im]
    ring_nf
  have hs1_norm : ‖s - 1‖ = Real.sqrt (1 / 4 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, hs_re, hs_im]
    ring_nf
  have htri : ‖zetaErrE N s‖ ≤
      ‖zetaTermA N s‖ + ‖zetaTermB N s‖ + ‖zetaTermC N s‖ + ‖zetaTermD N s‖ := by
    dsimp [zetaErrE]
    calc ‖zetaTermA N s + zetaTermB N s + zetaTermC N s + zetaTermD N s‖
        ≤ ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ + ‖zetaTermD N s‖ := norm_add_le _ _
      _ ≤ ‖zetaTermA N s + zetaTermB N s‖ + ‖zetaTermC N s‖ + ‖zetaTermD N s‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖zetaTermA N s‖ + ‖zetaTermB N s‖ + ‖zetaTermC N s‖ + ‖zetaTermD N s‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  have hA : ‖zetaTermA N s‖ ≤ 2 / Real.sqrt (t ^ 2 - 1) := by
    dsimp [zetaTermA]; rw [norm_neg]
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hN_pos
    have hint_le : ‖∫ u in Ioi (N : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        ∫ u in Ioi (N : ℝ), u ^ (-(3 / 2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        (integrableOn_sawtooth_cpow_Ioi hN1 (by rw [hs_re]; norm_num)).norm hdom
        measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hN_pos.trans hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_eq : (-(s + 1)).re = -(3 / 2 : ℝ) := by simp [hs_re]; norm_num
      rw [hre_eq]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _)
        (by linarith [Nat.lt_floor_add_one u])
    rw [integral_Ioi_rpow_of_lt (by norm_num) hN_pos] at hint_le
    have hpos_int : -(N : ℝ) ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) =
        2 / Real.sqrt (N : ℝ) := by
      have hr : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hr, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [Real.sqrt_pos.mpr hN_pos]
    rw [hpos_int] at hint_le
    exact hint_le.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht2_sub_pos)
      (Real.sqrt_le_sqrt hN_gt.le))
  have hB : ‖zetaTermB N s‖ ≤ Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) := by
    dsimp [zetaTermB]; rw [norm_mul]
    have hdom := integrableOn_rpow_log_Ioi hN1 (by norm_num : (0 : ℝ) < 1 / 2)
    have hint_le : ‖∫ u in Ioi (N : ℝ),
          ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ)‖ ≤
        ∫ u in Ioi (N : ℝ), u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        (integrableOn_sawtooth_cpow_log_Ioi hN1 (by rw [hs_re]; norm_num)).norm hdom
        measurableSet_Ioi fun u hu ↦ ?_
      have hu_gt1 : 1 < u := lt_of_le_of_lt (by exact_mod_cast hN1) hu
      have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
        abs_of_pos (Real.log_pos hu_gt1), Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_eq : (-(s + 1)).re = -((1 / 2 : ℝ) + 1) := by
        simp only [neg_re, add_re, one_re, hs_re]
      rw [hre_eq]
      calc (u - (⌊u⌋₊ : ℝ)) * u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u
          ≤ 1 * u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by linarith [Nat.lt_floor_add_one u]) (Real.rpow_nonneg hu_pos.le _))
              (Real.log_nonneg hu_gt1.le)
        _ = u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u := by ring
    rw [integral_Ioi_rpow_log_eq hN1 (by norm_num)] at hint_le
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log t := by
      calc Real.log (N : ℝ) ≤ Real.log (t ^ 2) := Real.log_le_log hN_pos hN_le
        _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    have heval : ((1 / 2 : ℝ) * Real.log N + 1) / ((1 / 2 : ℝ) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) =
        (2 * Real.log N + 4) / Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; field_simp [Real.sqrt_pos.mpr hN_pos]; ring
    rw [heval] at hint_le
    have hprod_eq : Real.sqrt (1 / 4 + t ^ 2) * ((2 * (2 * Real.log t) + 4) / Real.sqrt (N : ℝ)) =
        Real.sqrt ((4 * t ^ 2 + 1) / (N : ℝ)) * (2 * Real.log t + 2) := by
      rw [Real.sqrt_div (by positivity),
        show 1 / 4 + t ^ 2 = (4 * t ^ 2 + 1) / 4 by ring,
        Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    calc ‖s‖ * ‖∫ u in Ioi (N : ℝ),
          ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ)‖
        ≤ Real.sqrt (1 / 4 + t ^ 2) * ((2 * Real.log N + 4) / Real.sqrt (N : ℝ)) := by
          rw [hs_norm]; exact mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 / 4 + t ^ 2) * ((2 * (2 * Real.log t) + 4) / Real.sqrt (N : ℝ)) := by
          gcongr
      _ = Real.sqrt ((4 * t ^ 2 + 1) / (N : ℝ)) * (2 * Real.log t + 2) := hprod_eq
      _ ≤ Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) := by
          have hlogt_nn : 0 ≤ 2 * Real.log t + 2 := by
            have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ t); linarith
          refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hlogt_nn
          exact div_le_div_of_nonneg_left (by positivity) ht2_sub_pos hN_gt.le
  have hNpow_norm : ‖(N : ℂ) ^ (s - 1)‖ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    simp only [sub_re, one_re, hs_re]; norm_num
  have hC : ‖zetaTermC N s‖ ≤ 1 / t := by
    dsimp [zetaTermC]
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, hs1_norm, hNpow_norm,
      Real.sq_sqrt (by positivity), Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrtN : Real.sqrt (N : ℝ) ≤ t := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hN_le
        _ = t := Real.sqrt_sq ht_pos.le
    calc 1 / ((1 / 4 + t ^ 2) * (Real.sqrt (N : ℝ))⁻¹)
        = Real.sqrt (N : ℝ) / (1 / 4 + t ^ 2) := by
          field_simp [Real.sqrt_pos.mpr hN_pos]
      _ ≤ t / t ^ 2 := div_le_div₀ ht_pos.le hsqrtN (sq_pos_of_pos ht_pos) (by linarith)
      _ = 1 / t := by field_simp [ht_pos.ne']
  have hD : ‖zetaTermD N s‖ ≤ 2 * Real.log t := by
    dsimp [zetaTermD]
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN1)), norm_mul, hs1_norm, hNpow_norm,
      Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrtN : Real.sqrt (N : ℝ) ≤ t := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hN_le
        _ = t := Real.sqrt_sq ht_pos.le
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log t := by
      calc Real.log (N : ℝ) ≤ Real.log (t ^ 2) := Real.log_le_log hN_pos hN_le
        _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    have hsqrt_ge : t ≤ Real.sqrt (1 / 4 + t ^ 2) := by
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
        _ ≤ Real.sqrt (1 / 4 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hlogt_nn : 0 ≤ 2 * Real.log t :=
      mul_nonneg zero_le_two (Real.log_nonneg (by linarith : (1 : ℝ) ≤ t))
    calc Real.log (N : ℝ) / (Real.sqrt (1 / 4 + t ^ 2) * (Real.sqrt (N : ℝ))⁻¹)
        = Real.log (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (1 / 4 + t ^ 2) := by
          field_simp [Real.sqrt_pos.mpr hN_pos]
      _ ≤ (2 * Real.log t * t) / t :=
          div_le_div₀ (by positivity)
            (mul_le_mul hlogN_le hsqrtN (Real.sqrt_nonneg _) hlogt_nn) ht_pos hsqrt_ge
      _ = 2 * Real.log t := by field_simp [ht_pos.ne']
  exact ⟨htri, by linarith⟩

/-- Explicit numerical remainder bound for `t ≥ exp 2` (`riemann-zeta.tex` line 372):
`‖zetaErrE ⌊t^2⌋₊ (1/2 + t * I)‖ ≤ 4.455 + 6.047 * Real.log t`. -/
theorem norm_zetaErrE_le_of_exp_two_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ‖zetaErrE ⌊t ^ 2⌋₊ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4.455 + 6.047 * Real.log t := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht2_gt : (54.59814 : ℝ) < t ^ 2 := by nlinarith
  have hlogt_ge2 : 2 ≤ Real.log t := by
    have h1 : Real.log (Real.exp 2) ≤ Real.log t := Real.log_le_log (Real.exp_pos 2) ht
    rwa [Real.log_exp] at h1
  obtain ⟨h1, h2⟩ := lemma2_3 (by linarith : (1 : ℝ) < t)
  have hb1 : 2 / Real.sqrt (t ^ 2 - 1) ≤ 0.27319 := by
    have hsq : (7.32107 : ℝ) ≤ Real.sqrt (t ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.32107)]
      norm_num at ht2_gt
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    calc 2 / Real.sqrt (t ^ 2 - 1) ≤ 2 / 7.32107 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
      _ ≤ 0.27319 := by norm_num
  have hb2 : Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) ≤ 2.02319 := by
    have hq : (4 * t ^ 2 + 1) / (t ^ 2 - 1) ≤ 2.02319 ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      norm_num at ht2_gt
      norm_num; linarith
    calc Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1))
        ≤ Real.sqrt (2.02319 ^ 2) := Real.sqrt_le_sqrt hq
      _ = 2.02319 := Real.sqrt_sq (by norm_num)
  have hb3 : 1 / t ≤ 0.13534 := by
    calc 1 / t ≤ 1 / 7.389056 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le
      _ ≤ 0.13534 := by norm_num
  have hprod : Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) ≤
      2.02319 * (2 * Real.log t + 2) :=
    mul_le_mul_of_nonneg_right hb2 (by linarith)
  linarith [h1.trans h2]

/-- Explicit numerical bound on `A + B + C` (omitting `D`) for `t ≥ exp 2`, used together with
endpoint cancellation against `I₁` in Theorem 1.1. -/
theorem norm_zetaTermA_add_B_add_C_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    let N : ℕ := ⌊t ^ 2⌋₊
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ ≤ 4.455 + 4.047 * Real.log t := by
  intro N s
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht2_gt : (54.59814 : ℝ) < t ^ 2 := by nlinarith
  have ht_pos : 0 < t := by linarith
  have ht2_sub_pos : 0 < t ^ 2 - 1 := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num at *; linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_gt : t ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor (t ^ 2)
  have hN_le : (N : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_norm : ‖s‖ = Real.sqrt (1 / 4 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hs_re, hs_im]; ring_nf
  have hs1_norm : ‖s - 1‖ = Real.sqrt (1 / 4 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, hs_re, hs_im]; ring_nf
  have hA : ‖zetaTermA N s‖ ≤ 2 / Real.sqrt (t ^ 2 - 1) := by
    dsimp [zetaTermA]; rw [norm_neg]
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hN_pos
    have hint_le : ‖∫ u in Ioi (N : ℝ), ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        ∫ u in Ioi (N : ℝ), u ^ (-(3 / 2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        (integrableOn_sawtooth_cpow_Ioi hN1 (by rw [hs_re]; norm_num)).norm hdom
        measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hN_pos.trans hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_eq : (-(s + 1)).re = -(3 / 2 : ℝ) := by simp [hs_re]; norm_num
      rw [hre_eq]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _)
        (by linarith [Nat.lt_floor_add_one u])
    rw [integral_Ioi_rpow_of_lt (by norm_num) hN_pos] at hint_le
    have hpos_int : -(N : ℝ) ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) =
        2 / Real.sqrt (N : ℝ) := by
      have hr : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hr, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [Real.sqrt_pos.mpr hN_pos]
    rw [hpos_int] at hint_le
    exact hint_le.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht2_sub_pos)
      (Real.sqrt_le_sqrt hN_gt.le))
  have hB : ‖zetaTermB N s‖ ≤ Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) := by
    dsimp [zetaTermB]; rw [norm_mul]
    have hdom := integrableOn_rpow_log_Ioi hN1 (by norm_num : (0 : ℝ) < 1 / 2)
    have hint_le : ‖∫ u in Ioi (N : ℝ),
          ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ)‖ ≤
        ∫ u in Ioi (N : ℝ), u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        (integrableOn_sawtooth_cpow_log_Ioi hN1 (by rw [hs_re]; norm_num)).norm hdom
        measurableSet_Ioi fun u hu ↦ ?_
      have hu_gt1 : 1 < u := lt_of_le_of_lt (by exact_mod_cast hN1) hu
      have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu_pos.le)),
        abs_of_pos (Real.log_pos hu_gt1), Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_eq : (-(s + 1)).re = -((1 / 2 : ℝ) + 1) := by
        simp only [neg_re, add_re, one_re, hs_re]
      rw [hre_eq]
      calc (u - (⌊u⌋₊ : ℝ)) * u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u
          ≤ 1 * u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by linarith [Nat.lt_floor_add_one u]) (Real.rpow_nonneg hu_pos.le _))
              (Real.log_nonneg hu_gt1.le)
        _ = u ^ (-((1 / 2 : ℝ) + 1)) * Real.log u := by ring
    rw [integral_Ioi_rpow_log_eq hN1 (by norm_num)] at hint_le
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log t := by
      calc Real.log (N : ℝ) ≤ Real.log (t ^ 2) := Real.log_le_log hN_pos hN_le
        _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    have heval : ((1 / 2 : ℝ) * Real.log N + 1) / ((1 / 2 : ℝ) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) =
        (2 * Real.log N + 4) / Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; field_simp [Real.sqrt_pos.mpr hN_pos]; ring
    rw [heval] at hint_le
    have hprod_eq : Real.sqrt (1 / 4 + t ^ 2) * ((2 * (2 * Real.log t) + 4) / Real.sqrt (N : ℝ)) =
        Real.sqrt ((4 * t ^ 2 + 1) / (N : ℝ)) * (2 * Real.log t + 2) := by
      rw [Real.sqrt_div (by positivity),
        show 1 / 4 + t ^ 2 = (4 * t ^ 2 + 1) / 4 by ring,
        Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    calc ‖s‖ * ‖∫ u in Ioi (N : ℝ),
          ((u - (⌊u⌋₊ : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) * (Real.log u : ℂ)‖
        ≤ Real.sqrt (1 / 4 + t ^ 2) * ((2 * Real.log N + 4) / Real.sqrt (N : ℝ)) := by
          rw [hs_norm]; exact mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 / 4 + t ^ 2) * ((2 * (2 * Real.log t) + 4) / Real.sqrt (N : ℝ)) := by
          gcongr
      _ = Real.sqrt ((4 * t ^ 2 + 1) / (N : ℝ)) * (2 * Real.log t + 2) := hprod_eq
      _ ≤ Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) := by
          have hlogt_nn : 0 ≤ 2 * Real.log t + 2 := by
            have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ t); linarith
          refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hlogt_nn
          exact div_le_div_of_nonneg_left (by positivity) ht2_sub_pos hN_gt.le
  have hNpow_norm : ‖(N : ℂ) ^ (s - 1)‖ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    simp only [sub_re, one_re, hs_re]; norm_num
  have hC : ‖zetaTermC N s‖ ≤ 1 / t := by
    dsimp [zetaTermC]
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, hs1_norm, hNpow_norm,
      Real.sq_sqrt (by positivity), Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrtN : Real.sqrt (N : ℝ) ≤ t := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hN_le
        _ = t := Real.sqrt_sq ht_pos.le
    calc 1 / ((1 / 4 + t ^ 2) * (Real.sqrt (N : ℝ))⁻¹)
        = Real.sqrt (N : ℝ) / (1 / 4 + t ^ 2) := by
          field_simp [Real.sqrt_pos.mpr hN_pos]
      _ ≤ t / t ^ 2 := div_le_div₀ ht_pos.le hsqrtN (sq_pos_of_pos ht_pos) (by linarith)
      _ = 1 / t := by field_simp [ht_pos.ne']
  have hb1 : 2 / Real.sqrt (t ^ 2 - 1) ≤ 0.27319 := by
    have hsq : (7.32107 : ℝ) ≤ Real.sqrt (t ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.32107)]
      norm_num at ht2_gt
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    calc 2 / Real.sqrt (t ^ 2 - 1) ≤ 2 / 7.32107 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
      _ ≤ 0.27319 := by norm_num
  have hb2 : Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) ≤ 2.02319 := by
    have hq : (4 * t ^ 2 + 1) / (t ^ 2 - 1) ≤ 2.02319 ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      norm_num at ht2_gt
      norm_num; linarith
    calc Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1))
        ≤ Real.sqrt (2.02319 ^ 2) := Real.sqrt_le_sqrt hq
      _ = 2.02319 := Real.sqrt_sq (by norm_num)
  have hb3 : 1 / t ≤ 0.13534 := by
    calc 1 / t ≤ 1 / 7.389056 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le
      _ ≤ 0.13534 := by norm_num
  have hlogt_ge2 : 2 ≤ Real.log t := by
    have h1 : Real.log (Real.exp 2) ≤ Real.log t := Real.log_le_log (Real.exp_pos 2) ht
    rwa [Real.log_exp] at h1
  have hprod : Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) ≤
      2.02319 * (2 * Real.log t + 2) :=
    mul_le_mul_of_nonneg_right hb2 (by linarith)
  have htri : ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ ≤
      ‖zetaTermA N s‖ + ‖zetaTermB N s‖ + ‖zetaTermC N s‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Explicit numerical remainder bound for `t ≥ exp 6` (`riemann-zeta.tex` Eq. `\label{51}`,
line 394): `‖zetaErrE ⌊t^2⌋₊ (1/2 + t * I)‖ ≤ 4.008 + 6.001 * Real.log t`. -/
theorem norm_zetaErrE_le_of_exp_six_le {t : ℝ} (ht : Real.exp 6 ≤ t) :
    ‖zetaErrE ⌊t ^ 2⌋₊ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4.008 + 6.001 * Real.log t := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he6_gt : (403 : ℝ) < Real.exp 6 := by
    have h1 : Real.exp 6 = (Real.exp 1 ^ 2) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (7.389 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have h3 : (7.389 : ℝ) ^ 3 ≤ (Real.exp 1 ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h2.le 3
    linarith [show (403 : ℝ) < (7.389 : ℝ) ^ 3 by norm_num]
  have ht_gt : (403 : ℝ) < t := lt_of_lt_of_le he6_gt ht
  have ht2_gt : (162409 : ℝ) < t ^ 2 := by nlinarith
  have hlogt_ge6 : 6 ≤ Real.log t := by
    have h1 : Real.log (Real.exp 6) ≤ Real.log t := Real.log_le_log (Real.exp_pos 6) ht
    rwa [Real.log_exp] at h1
  obtain ⟨h1, h2⟩ := lemma2_3 (by linarith : (1 : ℝ) < t)
  have hb1 : 2 / Real.sqrt (t ^ 2 - 1) ≤ 0.005 := by
    have hsq : (400 : ℝ) ≤ Real.sqrt (t ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 400)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc 2 / Real.sqrt (t ^ 2 - 1) ≤ 2 / 400 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
      _ = 0.005 := by norm_num
  have hb3 : 1 / t ≤ 0.0025 := by
    calc 1 / t ≤ 1 / 403 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le
      _ ≤ 0.0025 := by norm_num
  have hb2_tight : Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) ≤ 2.0001 := by
    have hq : (4 * t ^ 2 + 1) / (t ^ 2 - 1) ≤ 2.0001 ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1))
        ≤ Real.sqrt (2.0001 ^ 2) := Real.sqrt_le_sqrt hq
      _ = 2.0001 := Real.sqrt_sq (by norm_num)
  have hprod : Real.sqrt ((4 * t ^ 2 + 1) / (t ^ 2 - 1)) * (2 * Real.log t + 2) ≤
      2.0001 * (2 * Real.log t + 2) :=
    mul_le_mul_of_nonneg_right hb2_tight (by linarith)
  linarith [h1.trans h2]

/-! ### Exponential sum convexity at vertices (Lemma 2.5) and Abel bound -/

/-- Maximum norm of a `k`-element sub-sum `‖∑ j ∈ S, exp(i x_j)‖` over subsets `S ⊆ Fin n` of
cardinality `k` (`1` when no such subset exists). -/
noncomputable def subsetExpMax {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : ∃ S : Finset (Fin n), S.card = k then
    Finset.sup' (Finset.powersetCard k Finset.univ)
      (let ⟨S, hS⟩ := h; ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩)
      (fun S ↦ ‖∑ j ∈ S, Complex.exp (Complex.I * (x j : ℂ))‖)
  else 1

private lemma norm_sum_unitCube_le_aux {n : ℕ} (x : Fin n → ℝ) (M : ℝ) (hM1 : 1 ≤ M)
    (hMS : ∀ S : Finset (Fin n), S.Nonempty → ‖∑ j ∈ S, Complex.exp (Complex.I * (x j : ℂ))‖ ≤ M) :
    ∀ (k : ℕ) (a : Fin n → ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ 1) →
      (Finset.univ.filter (fun j : Fin n ↦ a j ≠ 0 ∧ a j ≠ 1)).card ≤ k →
      ‖∑ j : Fin n, (a j : ℂ) * Complex.exp (Complex.I * (x j : ℂ))‖ ≤ M := by
  intro k
  induction k with
  | zero =>
    intro a ha hk
    have hcard0 : (Finset.univ.filter (fun j : Fin n ↦ a j ≠ 0 ∧ a j ≠ 1)).card = 0 :=
      Nat.le_zero.mp hk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ a j = 1)
    have hsum_eq : (∑ j : Fin n, (a j : ℂ) * Complex.exp (Complex.I * (x j : ℂ))) =
        ∑ j ∈ S, Complex.exp (Complex.I * (x j : ℂ)) := by
      dsimp [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ¬(a j ≠ 0 ∧ a j ≠ 1) := hcard0 (Finset.mem_univ j)
      by_cases h1 : a j = 1
      · simp [h1]
      · have h0 : a j = 0 := by tauto
        simp [h0]
    rw [hsum_eq]
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS]; simp; linarith
    · exact hMS S hS
  | succ k ih =>
    intro a ha hk
    let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ a j ≠ 0 ∧ a j ≠ 1)
    rcases F.eq_empty_or_nonempty with hF | ⟨j₀, hj₀⟩
    · exact ih a ha (by simp [F, hF])
    · have hj₀_prop : a j₀ ≠ 0 ∧ a j₀ ≠ 1 := (Finset.mem_filter.mp hj₀).2
      have ha0_lt : 0 < a j₀ := lt_of_le_of_ne (ha j₀).1 (Ne.symm hj₀_prop.1)
      have ha1_lt : a j₀ < 1 := lt_of_le_of_ne (ha j₀).2 hj₀_prop.2
      let a₀ : Fin n → ℝ := Function.update a j₀ 0
      let a₁ : Fin n → ℝ := Function.update a j₀ 1
      have ha₀_box : ∀ j, 0 ≤ a₀ j ∧ a₀ j ≤ 1 := fun j ↦ by
        by_cases h : j = j₀
        · subst h; simp [a₀]
        · simp [a₀, h, ha j]
      have ha₁_box : ∀ j, 0 ≤ a₁ j ∧ a₁ j ≤ 1 := fun j ↦ by
        by_cases h : j = j₀
        · subst h; simp [a₁]
        · simp [a₁, h, ha j]
      have hF₀ : Finset.univ.filter (fun j : Fin n ↦ a₀ j ≠ 0 ∧ a₀ j ≠ 1) = F.erase j₀ := by
        ext j; by_cases h : j = j₀ <;> simp [F, a₀, h]
      have hF₁ : Finset.univ.filter (fun j : Fin n ↦ a₁ j ≠ 0 ∧ a₁ j ≠ 1) = F.erase j₀ := by
        ext j; by_cases h : j = j₀ <;> simp [F, a₁, h]
      have hF_le : F.card ≤ k + 1 := hk
      have hcard_lt : (F.erase j₀).card ≤ k := by
        have h1 : (F.erase j₀).card + 1 = F.card := Finset.card_erase_add_one hj₀
        omega
      have hih₀ := ih a₀ ha₀_box (hF₀ ▸ hcard_lt)
      have hih₁ := ih a₁ ha₁_box (hF₁ ▸ hcard_lt)
      let z : Fin n → ℂ := fun j ↦ Complex.exp (Complex.I * (x j : ℂ))
      have hsplit_a : (∑ j : Fin n, (a j : ℂ) * z j) =
          (a j₀ : ℂ) * z j₀ + ∑ j ∈ Finset.univ.erase j₀, (a j : ℂ) * z j :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ (a j : ℂ) * z j) (Finset.mem_univ j₀)).symm
      have hsplit_a₀ : (∑ j : Fin n, (a₀ j : ℂ) * z j) =
          ∑ j ∈ Finset.univ.erase j₀, (a j : ℂ) * z j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (a₀ j : ℂ) * z j) (Finset.mem_univ j₀)]
        simp only [a₀, Function.update_self, Complex.ofReal_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hsplit_a₁ : (∑ j : Fin n, (a₁ j : ℂ) * z j) =
          z j₀ + ∑ j ∈ Finset.univ.erase j₀, (a j : ℂ) * z j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (a₁ j : ℂ) * z j) (Finset.mem_univ j₀)]
        simp only [a₁, Function.update_self, Complex.ofReal_one, one_mul]
        refine congrArg (z j₀ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hconv : (∑ j : Fin n, (a j : ℂ) * z j) =
          ((1 - a j₀ : ℝ) : ℂ) * (∑ j : Fin n, (a₀ j : ℂ) * z j) +
            ((a j₀ : ℝ) : ℂ) * (∑ j : Fin n, (a₁ j : ℂ) * z j) := by
        rw [hsplit_a, hsplit_a₀, hsplit_a₁]
        push_cast
        ring
      rw [hconv]
      calc ‖((1 - a j₀ : ℝ) : ℂ) * (∑ j : Fin n, (a₀ j : ℂ) * z j) +
              ((a j₀ : ℝ) : ℂ) * (∑ j : Fin n, (a₁ j : ℂ) * z j)‖
          ≤ ‖((1 - a j₀ : ℝ) : ℂ) * (∑ j : Fin n, (a₀ j : ℂ) * z j)‖ +
              ‖((a j₀ : ℝ) : ℂ) * (∑ j : Fin n, (a₁ j : ℂ) * z j)‖ := norm_add_le _ _
        _ = (1 - a j₀) * ‖∑ j : Fin n, (a₀ j : ℂ) * z j‖ +
              a j₀ * ‖∑ j : Fin n, (a₁ j : ℂ) * z j‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg ha0_lt.le]
        _ ≤ (1 - a j₀) * M + a j₀ * M := by
            gcongr
        _ = M := by ring

/-- **Lemma 2.5** (`\label{lemma2.5}`, lines 327–359): for `n ≥ 1`, real phases `x : Fin n → ℝ`,
and positive non-decreasing weights `0 < a 0` with `Monotone a`,
`‖∑ j : Fin n, a j * exp(I * x j)‖ ≤ a ⟨n - 1, _⟩ * max 1 (sup_{1 ≤ k ≤ n} subsetExpMax x k)`. -/
theorem lemma2_5 {n : ℕ} (hn : 1 ≤ n) (a x : Fin n → ℝ)
    (ha_pos : 0 < a ⟨0, hn⟩) (ha_mono : Monotone a) :
    ‖∑ j : Fin n, (a j : ℂ) * Complex.exp (Complex.I * (x j : ℂ))‖ ≤
      a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
        max 1 (Finset.sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (subsetExpMax x)) := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast_pos : 0 < a last :=
    lt_of_lt_of_le ha_pos (ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  let a' : Fin n → ℝ := fun j ↦ a j / a last
  have ha'_box : ∀ j, 0 ≤ a' j ∧ a' j ≤ 1 := fun j ↦ by
    have hj_nn : 0 ≤ a j :=
      le_of_lt (lt_of_lt_of_le ha_pos (ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le j.1))))
    have hj_le : a j ≤ a last :=
      ha_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
    exact ⟨div_nonneg hj_nn hlast_pos.le, (div_le_one hlast_pos).mpr hj_le⟩
  set M : ℝ := max 1 (Finset.sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    (subsetExpMax x))
  have hMS : ∀ S : Finset (Fin n), S.Nonempty →
      ‖∑ j ∈ S, Complex.exp (Complex.I * (x j : ℂ))‖ ≤ M := by
    intro S hS
    have hcard_le : S.card ≤ n := by simpa using S.card_le_univ
    have hcard_mem : S.card ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hS, hcard_le⟩
    have hle_sub : ‖∑ j ∈ S, Complex.exp (Complex.I * (x j : ℂ))‖ ≤ subsetExpMax x S.card := by
      dsimp [subsetExpMax]
      split_ifs with h_ex
      · exact Finset.le_sup'
          (fun T : Finset (Fin n) ↦ ‖∑ j ∈ T, Complex.exp (Complex.I * (x j : ℂ))‖)
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)
      · exact False.elim (h_ex ⟨S, rfl⟩)
    exact hle_sub.trans ((Finset.le_sup' (subsetExpMax x) hcard_mem).trans (le_max_right _ _))
  have hunit := norm_sum_unitCube_le_aux x M (le_max_left _ _) hMS n a' ha'_box
    ((Finset.card_filter_le _ _).trans (by simp))
  have hfactor : (∑ j : Fin n, (a j : ℂ) * Complex.exp (Complex.I * (x j : ℂ))) =
      (a last : ℂ) * ∑ j : Fin n, (a' j : ℂ) * Complex.exp (Complex.I * (x j : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [a']; push_cast; field_simp [hlast_pos.ne']
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlast_pos]
  exact mul_le_mul_of_nonneg_left hunit hlast_pos.le

private lemma sum_Icc_one_top_eq {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, g k = (∑ k ∈ Finset.Icc 1 (m - 1), g k) + g m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 1 + d - 1 = d := Nat.add_sub_cancel_left 1 d
  have h2 : 1 + d = d + 1 := Nat.add_comm 1 d
  rw [h1, h2, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1)]

private lemma abel_sum_Icc_identity (w : ℕ → ℝ) (z : ℕ → ℂ) (L : ℕ) (hL : 1 ≤ L) :
    (∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * z k) =
      (∑ k ∈ Finset.Icc 1 (L - 1), ((w k - w (k + 1) : ℝ) : ℂ) *
        (∑ m ∈ Finset.Icc 1 k, z m)) +
      (w L : ℂ) * (∑ m ∈ Finset.Icc 1 L, z m) := by
  induction L, hL using Nat.le_induction with
  | base =>
    simp
  | succ L hL ih =>
    have hsub1 : L + 1 - 1 = L := Nat.add_sub_cancel L 1
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1), ih, hsub1,
      sum_Icc_one_top_eq (fun k ↦ ((w k - w (k + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 k, z m) L hL,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
    push_cast
    ring

private lemma abel_weight_sum_Icc (w : ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L) :
    (∑ k ∈ Finset.Icc 1 (L - 1), (w k - w (k + 1))) + w L = w 1 := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ L hL ih =>
    have hsub1 : L + 1 - 1 = L := Nat.add_sub_cancel L 1
    rw [hsub1, sum_Icc_one_top_eq (fun k ↦ w k - w (k + 1)) L hL]
    linarith

/-- Abel partial-sum bound for positive non-increasing weights (`riemann-zeta.tex` Eqs. `\label{13}`
and `\label{20}`): if `1 ≤ L`, `0 < w L`, and `w` is antitone on `Finset.Icc 1 L`, then
`‖∑ k ∈ Finset.Icc 1 L, w k * exp(I * θ k)‖ ≤
  w 1 * max 1 (sup_{1 ≤ K ≤ L} ‖∑ k ∈ Icc 1 K, exp(I * θ k)‖)`. -/
theorem norm_sum_mul_le_of_antitone_pos {L : ℕ} (hL : 1 ≤ L) (w θ : ℕ → ℝ)
    (hw_pos : 0 < w L) (hw_anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ L → w j ≤ w i) :
    ‖∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))‖ ≤
      w 1 * max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
        (fun K ↦ ‖∑ k ∈ Finset.Icc 1 K, Complex.exp (Complex.I * (θ k : ℂ))‖)) := by
  let z : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))
  let S : ℕ → ℂ := fun K ↦ ∑ k ∈ Finset.Icc 1 K, z k
  have h1L : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  set B : ℝ := Finset.sup' (Finset.Icc 1 L) ⟨1, h1L⟩ (fun K ↦ ‖S K‖)
  have hB_nn : 0 ≤ B := (norm_nonneg (S 1)).trans (Finset.le_sup' (fun K ↦ ‖S K‖) h1L)
  rw [show (∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))) =
    ∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * z k from rfl, abel_sum_Icc_identity w z L hL]
  calc ‖(∑ k ∈ Finset.Icc 1 (L - 1), ((w k - w (k + 1) : ℝ) : ℂ) * S k) + (w L : ℂ) * S L‖
      ≤ ‖∑ k ∈ Finset.Icc 1 (L - 1), ((w k - w (k + 1) : ℝ) : ℂ) * S k‖ + ‖(w L : ℂ) * S L‖ :=
        norm_add_le _ _
    _ ≤ (∑ k ∈ Finset.Icc 1 (L - 1), ‖((w k - w (k + 1) : ℝ) : ℂ) * S k‖) + ‖(w L : ℂ) * S L‖ :=
        add_le_add (norm_sum_le _ _) le_rfl
    _ ≤ (∑ k ∈ Finset.Icc 1 (L - 1), (w k - w (k + 1)) * B) + w L * B := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hdiff_nn : 0 ≤ w k - w (k + 1) :=
            sub_nonneg.mpr (hw_anti k (k + 1) hk.1 (Nat.le_succ k) (by omega))
          have hkL : k ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun K ↦ ‖S K‖) hkL) hdiff_nn
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun K ↦ ‖S K‖) (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)) hw_pos.le
    _ = ((∑ k ∈ Finset.Icc 1 (L - 1), (w k - w (k + 1))) + w L) * B := by
        rw [← Finset.sum_mul, ← add_mul]
    _ = w 1 * B := by rw [abel_weight_sum_Icc w L hL]
    _ ≤ w 1 * max 1 B := by
        have hw1_nn : 0 ≤ w 1 := hw_pos.le.trans (hw_anti 1 L le_rfl hL le_rfl)
        exact mul_le_mul_of_nonneg_left (le_max_right 1 B) hw1_nn

end Papers.arxiv_2510_02041
