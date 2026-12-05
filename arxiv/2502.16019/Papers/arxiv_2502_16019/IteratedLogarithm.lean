module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2502_16019.ContinuousBound
public import Papers.arxiv_2502_16019.LILRemainder

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-Time Law of the Iterated Logarithm

This module formalizes the finite-time implicit, explicit, simplified, and `κ`-scaled laws of the
iterated logarithm from Section 4 and Appendix B
(`\label{lem:implicit_lil}`, and the prior-scaling remark) of
Koolen, Pérez-Ortiz, and Lardy, *A Generalisation of Ville's Inequality to Monotonic Lower Bounds
and Thresholds* (`arXiv:2502.16019v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16019.implicit_lil_of_condExp_le`,
  `Papers.arxiv_2502_16019.implicit_lil_of_iIndepFun`,
  `Papers.arxiv_2502_16019.implicit_lil_of_gaussianReal`: implicit finite-time LIL bounds in
  terms of `erfPotential (S_n / √(n + 1))` (with both crossing-probability `< δ` and
  simultaneous high-probability `> 1 - δ` forms).
* `Papers.arxiv_2502_16019.explicit_lil_of_condExp_le`,
  `Papers.arxiv_2502_16019.explicit_lil_of_iIndepFun`,
  `Papers.arxiv_2502_16019.explicit_lil_of_gaussianReal`,
  `Papers.arxiv_2502_16019.explicit_lil_printed_of_gaussianReal`: explicit finite-time LIL
  bounds with `explicit_lil_remainder` and `explicit_lil_printed_remainder`.
* `Papers.arxiv_2502_16019.simpler_lil_of_condExp_le`,
  `Papers.arxiv_2502_16019.simpler_lil_of_iIndepFun`,
  `Papers.arxiv_2502_16019.simpler_lil_of_hasCondSubgaussianMGF`,
  `Papers.arxiv_2502_16019.simpler_lil_of_gaussianReal`: simplified finite-time LIL with
  constant remainder `1 / √2`.
* `Papers.arxiv_2502_16019.simpler_lil_scaled_of_iIndepFun`: `κ`-scaled improper Gaussian prior
  analogue scaling `S_n` by `κ` and time `n` by `n / κ ^ 2`.
* `Papers.arxiv_2502_16019.simpler_lil_gaussianReal_infinitePi_witness`: non-vacuity witness
  instantiating `simpler_lil_of_gaussianReal` on `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`.
* `Papers.arxiv_2502_16019.not_one_sub_lt_measureReal_of_nonpos`,
  `Papers.arxiv_2502_16019.not_lil_gaussianReal_of_nonpos_delta`,
  `Papers.arxiv_2502_16019.not_forall_le_three_fifths_lil_gaussianReal`: formal counterexamples
  confirming that omitting `0 < δ` alongside `δ ≤ 3 / 5` in Lemmas 4.1, B.1, and B.3 makes the
  strict high-probability bound `1 - δ < P.real E` false for every `δ ≤ 0`.

## Source correspondence

* Appendix B, Lemma `\label{lem:implicit_lil}` (`main.tex` lines 737–751, 868–903):
  `implicit_lil_of_gaussianReal`, `implicit_lil_of_iIndepFun`, `implicit_lil_of_condExp_le`.
* Appendix B, Lemma `\label{lem:explicit_lil}` (`main.tex` lines 665–709):
  `explicit_lil_of_gaussianReal`, `explicit_lil_of_iIndepFun`, `explicit_lil_of_condExp_le`,
  `explicit_lil_printed_of_gaussianReal` (and remainder properties in
  `Papers.arxiv_2502_16019.LILRemainder`).
* Section 4, Lemma `\label{lem:simpler_lil}` (`main.tex` lines 541–562):
  `simpler_lil_of_iIndepFun`, `simpler_lil_of_condExp_le`, `simpler_lil_of_gaussianReal`.
* Appendix B, prior-scaling remark (`main.tex` lines 711–713):
  `simpler_lil_scaled_of_iIndepFun`.

## Formalization Notes

* In `arXiv:2502.16019v1`, Lemma `\label{lem:explicit_lil}` (`main.tex` lines 686–708) repeats
  the `2√2` factor inside `R(n) = explicit_lil_printed_remainder δ n` and claims that `n ↦ R(n)`
  is increasing. For `δ = 3/5`, `explicit_lil_printed_remainder (3 / 5) 15 <
  explicit_lil_printed_remainder (3 / 5) 0` (`not_monotone_explicit_lil_printed_remainder`),
  whereas `explicit_lil_remainder` (with `1 / √2`) is strictly increasing
  (`strictMono_explicit_lil_remainder`).
* Lemmas `\label{lem:simpler_lil}` (`main.tex` line 544), `\label{lem:explicit_lil}` (`main.tex`
  lines 665–666), and `\label{lem:implicit_lil}` (`main.tex` line 739) state `δ ≤ 3 / 5` without
  writing `0 < δ`. For `δ ≤ 0`, `1 - δ ≥ 1`, so no event on a probability space can have
  probability strictly exceeding `1 - δ` (`not_one_sub_lt_measureReal_of_nonpos`,
  `not_lil_gaussianReal_of_nonpos_delta`, `not_forall_le_three_fifths_lil_gaussianReal`); under
  `0 < δ ≤ 3/5` (or `0 < δ ≤ 1 - exp (-1)`), we obtain both `P.real {∃ n, ...} < δ` and
  `1 - δ < P.real {∀ n, ...}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real Asymptotics
open scoped Topology

namespace Papers.arxiv_2502_16019

/-! ### Strict survival improvement over the continuous bound -/

/-- General strict improvement: whenever `f, g : ℝ → ℝ` are monotone on `[0, ∞)`, `f` is
differentiable on `[0, ∞)`, `-f 0 < g 0`, `t ↦ deriv f t / (g t + f t)` is integrable on
`(0, ∞)`, `g (1 / 2) < g 1`, and `0 < c_der ≤ deriv f t` on `(0, 1 / 2]`, the discrete survival
factor `floorHuggerSurvival` at `0` strictly exceeds `exp (-∫_{0}^∞ deriv f t / (g t + f t))`. -/
private lemma exp_neg_integral_Ioi_lt_floorHuggerSurvival_of_step0 {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg_mono : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0))
    (hg_step : g (1 / 2) < g 1) {c_der : ℝ} (hc_pos : 0 < c_der)
    (hf'_lb : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), c_der ≤ deriv f t) :
    Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) <
      floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 0 := by
  have hfd : Monotone (fun n : ℕ ↦ f n) := fun i j hij ↦ hf_mono (Nat.cast_nonneg i)
    (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hgd : Monotone (fun n : ℕ ↦ g n) := fun i j hij ↦ hg_mono (Nat.cast_nonneg i)
    (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hfgd0 : -f (0 : ℕ) < g (0 : ℕ) := by simpa using hfg0
  have hint_01 := intervalIntegrable_deriv_div_on_Icc hf_mono hf_diff hg_mono hfg0 le_rfl
    zero_le_one
  have hg1_0 : -f 0 < g 1 := by
    have := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
    linarith
  have hint_c : IntervalIntegrable (fun t ↦ deriv f t / (g 1 + f t)) volume 0 1 :=
    intervalIntegrable_deriv_div_on_Icc hf_mono hf_diff (monotoneOn_const (c := g 1))
      hg1_0 le_rfl zero_le_one
  have hstep1_lt :
      -(∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t)) <
        Real.log (1 - (f 1 - f 0) / (g 1 + f 1)) := by
    have hlt_int : ∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g 1 + f t) <
        ∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
          deriv f t / (g 1 + f t) ≤ deriv f t / (g t + f t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hf'_nn : 0 ≤ deriv f t := by
          rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
          exact hf_mono.derivWithin_nonneg
        have hgf_pos : 0 < g t + f t := by
          linarith [hg_mono (Set.mem_Ici.mpr le_rfl) ht.1.le ht.1.le,
            hf_mono (Set.mem_Ici.mpr le_rfl) ht.1.le ht.1.le]
        exact div_le_div_of_nonneg_left hf'_nn hgf_pos
          (by linarith [hg_mono ht.1.le zero_le_one ht.2])
      have hhalf_int1 : IntegrableOn (fun t ↦ deriv f t / (g 1 + f t)) (Set.Ioc 0 (1 / 2)) :=
        hint_c.1.mono_set (Set.Ioc_subset_Ioc_right (by norm_num))
      have hhalf_int2 : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioc 0 (1 / 2)) :=
        hint_01.1.mono_set (Set.Ioc_subset_Ioc_right (by norm_num))
      have hrest_int1 : IntegrableOn (fun t ↦ deriv f t / (g 1 + f t)) (Set.Ioc (1 / 2) 1) :=
        hint_c.1.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))
      have hrest_int2 : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioc (1 / 2) 1) :=
        hint_01.1.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))
      have hden2_pos : 0 < g 1 + f (1 / 2) := by
        have := hg_mono (Set.mem_Ici.mpr le_rfl) zero_le_one zero_le_one
        have := hf_mono (Set.mem_Ici.mpr le_rfl) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        linarith
      have hden3_pos : 0 < g (1 / 2) + f (1 / 2) := by
        have := hg_mono (Set.mem_Ici.mpr le_rfl) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        have := hf_mono (Set.mem_Ici.mpr le_rfl) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        linarith
      have hhalf_lt : ∫ t in Set.Ioc (0 : ℝ) (1 / 2), deriv f t / (g 1 + f t) <
          ∫ t in Set.Ioc (0 : ℝ) (1 / 2), deriv f t / (g t + f t) := by
        set c := (g 1 - g (1 / 2)) * (c_der / ((g 1 + f (1 / 2)) * (g (1 / 2) + f (1 / 2))))
        have hconst_pos : 0 < c := by
          have : 0 < g 1 - g (1 / 2) := sub_pos.mpr hg_step
          positivity
        have hgap_ub : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
            deriv f t / (g 1 + f t) + c ≤ deriv f t / (g t + f t) := by
          intro t ht
          have ht1 : t ≤ 1 := ht.2.trans (by norm_num)
          have hf'_ge : c_der ≤ deriv f t := hf'_lb t ht
          have hpos_t : 0 < g t + f t := by
            linarith [hg_mono (Set.mem_Ici.mpr le_rfl) ht.1.le ht.1.le,
              hf_mono (Set.mem_Ici.mpr le_rfl) ht.1.le ht.1.le]
          have hg_le : g t ≤ g (1 / 2) := hg_mono ht.1.le (by norm_num) ht.2
          have hden1_pos : 0 < g 1 + f t := by
            linarith [hg_mono ht.1.le zero_le_one ht1,
              hf_mono (Set.mem_Ici.mpr le_rfl) ht.1.le ht.1.le]
          have hft_le : f t ≤ f (1 / 2) := hf_mono ht.1.le (by norm_num) ht.2
          have hsub_eq : deriv f t / (g t + f t) - deriv f t / (g 1 + f t) =
              deriv f t * (g 1 - g t) / ((g 1 + f t) * (g t + f t)) := by
            field_simp [hpos_t.ne', hden1_pos.ne']; ring
          have hg1_ge : 0 ≤ g 1 - g (1 / 2) := sub_nonneg.mpr hg_step.le
          have hnum_ge : c_der * (g 1 - g (1 / 2)) ≤ deriv f t * (g 1 - g t) :=
            mul_le_mul hf'_ge (sub_le_sub_left hg_le _) hg1_ge (hc_pos.le.trans hf'_ge)
          have hden_le : (g 1 + f t) * (g t + f t) ≤ (g 1 + f (1 / 2)) * (g (1 / 2) + f (1 / 2)) :=
            mul_le_mul (add_le_add_right hft_le (g 1)) (add_le_add hg_le hft_le)
              hpos_t.le hden2_pos.le
          have hdiv_ge : c_der * (g 1 - g (1 / 2)) /
              ((g 1 + f (1 / 2)) * (g (1 / 2) + f (1 / 2))) ≤
              deriv f t * (g 1 - g t) / ((g 1 + f t) * (g t + f t)) :=
            calc c_der * (g 1 - g (1 / 2)) / ((g 1 + f (1 / 2)) * (g (1 / 2) + f (1 / 2)))
                ≤ c_der * (g 1 - g (1 / 2)) / ((g 1 + f t) * (g t + f t)) :=
                  div_le_div_of_nonneg_left (mul_nonneg hc_pos.le hg1_ge)
                    (mul_pos hden1_pos hpos_t) hden_le
              _ ≤ deriv f t * (g 1 - g t) / ((g 1 + f t) * (g t + f t)) :=
                  div_le_div_of_nonneg_right hnum_ge (mul_pos hden1_pos hpos_t).le
          have hre : c = c_der * (g 1 - g (1 / 2)) /
              ((g 1 + f (1 / 2)) * (g (1 / 2) + f (1 / 2))) := by
            dsimp [c]; ring
          linarith [hsub_eq, hdiv_ge, hre]
        have hint_sum : ∫ t in Set.Ioc (0 : ℝ) (1 / 2), (deriv f t / (g 1 + f t) + c) =
            (∫ t in Set.Ioc (0 : ℝ) (1 / 2), deriv f t / (g 1 + f t)) + (1 / 2) * c := by
          rw [integral_add hhalf_int1 (integrableOn_const (by simp))]
          simp
        have hmono_half : ∫ t in Set.Ioc (0 : ℝ) (1 / 2), (deriv f t / (g 1 + f t) + c) ≤
            ∫ t in Set.Ioc (0 : ℝ) (1 / 2), deriv f t / (g t + f t) :=
          setIntegral_mono_on
            (hhalf_int1.add (integrableOn_const (by simp)))
            hhalf_int2 measurableSet_Ioc hgap_ub
        linarith [hint_sum, hmono_half, hconst_pos]
      have hrest_le : ∫ t in Set.Ioc (1 / 2 : ℝ) 1, deriv f t / (g 1 + f t) ≤
          ∫ t in Set.Ioc (1 / 2 : ℝ) 1, deriv f t / (g t + f t) := by
        refine setIntegral_mono_ae_restrict hrest_int1 hrest_int2 ?_
        exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_left (by norm_num)) hae
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2) 1) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hunion1 : ∫ t in Set.Ioc (0 : ℝ) 1, deriv f t / (g 1 + f t) =
          (∫ t in Set.Ioc (0 : ℝ) (1 / 2), deriv f t / (g 1 + f t)) +
            ∫ t in Set.Ioc (1 / 2 : ℝ) 1, deriv f t / (g 1 + f t) := by
        rw [← setIntegral_union hdisj measurableSet_Ioc hhalf_int1 hrest_int1,
          Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
      have hunion2 : ∫ t in Set.Ioc (0 : ℝ) 1, deriv f t / (g t + f t) =
          (∫ t in Set.Ioc (0 : ℝ) (1 / 2), deriv f t / (g t + f t)) +
            ∫ t in Set.Ioc (1 / 2 : ℝ) 1, deriv f t / (g t + f t) := by
        rw [← setIntegral_union hdisj measurableSet_Ioc hhalf_int2 hrest_int2,
          Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
      linarith
    have heq := integral_deriv_div_const_add_eq_neg_log hf_mono hf_diff
      (c := g 1) (k := 0) (by rw [Nat.cast_zero]; linarith [hg1_0])
    simp only [Nat.cast_zero, zero_add] at heq
    linarith
  have hsplit :
      ∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t) =
        (∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t)) +
          ∫ t in Set.Ioi (1 : ℝ), deriv f t / (g t + f t) := by
    have hint_01_oc : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioc 0 1) :=
      hint_01.1
    have hint_1i : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 1) :=
      hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_01_oc hint_1i,
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  have htail_le :
      Real.exp (-(∫ t in Set.Ioi (1 : ℝ), deriv f t / (g t + f t))) ≤
        floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 1 := by
    let f1 : ℝ → ℝ := fun t ↦ f (t + 1)
    let g1 : ℝ → ℝ := fun t ↦ g (t + 1)
    have hf1_mono : MonotoneOn f1 (Set.Ici 0) := fun x hx y hy hxy ↦
      hf_mono (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx]))
        (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])) (by linarith)
    have hf1_diff : DifferentiableOn ℝ f1 (Set.Ici 0) := fun t ht ↦
      (hf_diff (t + 1) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht]))).comp t
        ((differentiable_id.add_const 1).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx]))
    have hg1_mono : MonotoneOn g1 (Set.Ici 0) := fun x hx y hy hxy ↦
      hg_mono (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx]))
        (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])) (by linarith)
    have hfg10 : -f1 0 < g1 0 := by
      dsimp [f1, g1]; rw [zero_add]
      have := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
      have := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
      linarith
    have hcov : ∫ t in Set.Ioi (0 : ℝ), deriv f1 t / (g1 t + f1 t) =
        ∫ u in Set.Ioi (1 : ℝ), deriv f u / (g u + f u) := by
      have himg : (fun t : ℝ ↦ t + 1) '' Set.Ioi (0 : ℝ) = Set.Ioi 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨t, ht, h⟩ ↦ by linarith, fun hy ↦ ⟨y - 1, by linarith, by ring⟩⟩
      have hcov' := integral_image_eq_integral_deriv_smul_of_monotoneOn (F := ℝ)
        (s := Set.Ioi (0 : ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
        (fun t _ ↦ ((hasDerivAt_id t).add_const 1).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ by dsimp; linarith)
        (fun u ↦ deriv f u / (g u + f u))
      simp only [id_eq] at hcov'
      rw [himg] at hcov'
      rw [hcov']
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have heq_f : deriv f1 t = deriv f (t + 1) := by
        change deriv (fun y ↦ f (y + 1)) t = deriv f (t + 1); rw [deriv_comp_add_const]
      simp only [smul_eq_mul, one_mul, f1, g1, heq_f]
    have hint1 : IntegrableOn (fun t ↦ deriv f1 t / (g1 t + f1 t)) (Set.Ioi 0) := by
      have himg : (fun t : ℝ ↦ t + 1) '' Set.Ioi (0 : ℝ) = Set.Ioi 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨t, ht, h⟩ ↦ by linarith, fun hy ↦ ⟨y - 1, by linarith, by ring⟩⟩
      have hiff := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn (F := ℝ)
        (s := Set.Ioi (0 : ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
        (fun t _ ↦ ((hasDerivAt_id t).add_const 1).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ by dsimp; linarith)
        (fun u ↦ deriv f u / (g u + f u))
      simp only [id_eq] at hiff
      rw [himg] at hiff
      have h1 := hiff.mp (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      have heq_f : deriv f1 t = deriv f (t + 1) := by
        change deriv (fun y ↦ f (y + 1)) t = deriv f (t + 1); rw [deriv_comp_add_const]
      simp only [smul_eq_mul, one_mul, f1, g1, heq_f]
    have hsurv_eq : floorHuggerSurvival (fun n : ℕ ↦ f1 n) (fun n : ℕ ↦ g1 n) 0 =
        floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 1 := by
      have hfd1 : Monotone (fun n : ℕ ↦ f1 n) := fun i j hij ↦
        hf1_mono (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
      have hgd1 : Monotone (fun n : ℕ ↦ g1 n) := fun i j hij ↦
        hg1_mono (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
      have hfgd10 : -f1 (0 : ℕ) < g1 (0 : ℕ) := by simpa using hfg10
      have ht1 := tendsto_prod_range_floorHuggerSurvival hfd1 hgd1 hfgd10 0
      have ht2 := tendsto_prod_range_floorHuggerSurvival hfd hgd hfgd0 1
      refine tendsto_nhds_unique ht1 ?_
      refine ht2.congr fun N ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Nat.zero_add, one_sub_floorHuggerJumpProb hfd1 hgd1 hfgd10 k,
        one_sub_floorHuggerJumpProb hfd hgd hfgd0 (1 + k)]
      simp only [f1, g1, Nat.cast_add, Nat.cast_one]
      ring_nf
    rw [← hcov, ← hsurv_eq]
    exact exp_neg_integral_Ioi_le_floorHuggerSurvival hf1_mono hf1_diff hg1_mono hfg10 hint1
  have hrec := floorHuggerSurvival_recurrence hfd hgd hfgd0 0
  have h1_eq : 1 - floorHuggerJumpProb (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 0 =
      1 - (f 1 - f 0) / (g 1 + f 1) := by
    rw [one_sub_floorHuggerJumpProb hfd hgd hfgd0 0]
    simp only [Nat.cast_zero]
    have hden : g 1 + f 1 ≠ 0 := by
      have := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
      have := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
      linarith
    have h1n : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1n]
    field_simp [hden]
    ring
  have hstep1_pos : 0 < 1 - (f 1 - f 0) / (g 1 + f 1) := by
    rw [← h1_eq]
    exact one_sub_floorHuggerJumpProb_pos hfd hgd hfgd0 0
  have hexp_step1 :
      Real.exp (-(∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t))) <
        1 - (f 1 - f 0) / (g 1 + f 1) := by
    calc Real.exp (-(∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t)))
        < Real.exp (Real.log (1 - (f 1 - f 0) / (g 1 + f 1))) :=
          Real.exp_lt_exp.mpr hstep1_lt
      _ = 1 - (f 1 - f 0) / (g 1 + f 1) := Real.exp_log hstep1_pos
  have hsurv1_pos : 0 < floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 1 :=
    lt_of_lt_of_le (Real.exp_pos _) htail_le
  rw [hsplit, neg_add, Real.exp_add, hrec, h1_eq]
  calc Real.exp (-(∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t))) *
        Real.exp (-(∫ t in Set.Ioi (1 : ℝ), deriv f t / (g t + f t)))
      ≤ Real.exp (-(∫ t in (0 : ℝ)..(1 : ℝ), deriv f t / (g t + f t))) *
          floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 1 :=
        mul_le_mul_of_nonneg_left htail_le (Real.exp_pos _).le
    _ < (1 - (f 1 - f 0) / (g 1 + f 1)) *
          floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 1 :=
        mul_lt_mul_of_pos_right hexp_step1 hsurv1_pos

private lemma exp_neg_integral_Ioi_lt_floorHuggerSurvival_lil {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    Real.exp (-d) <
      floorHuggerSurvival (fun n : ℕ ↦ lilFloor n) (fun n : ℕ ↦ lilThreshold d n) 0 := by
  have hint : IntegrableOn (fun t ↦ deriv lilFloor t / (lilThreshold d t + lilFloor t))
      (Set.Ioi 0) := by
    simpa only [add_comm] using integrableOn_Ioi_deriv_lilFloor_div d
  have hint_eq :
      ∫ t in Set.Ioi (0 : ℝ), deriv lilFloor t / (lilThreshold d t + lilFloor t) = d := by
    simpa only [add_comm] using integral_Ioi_deriv_lilFloor_div_eq d
  have hlt := exp_neg_integral_Ioi_lt_floorHuggerSurvival_of_step0
    (f := lilFloor) (g := lilThreshold d)
    monotoneOn_lilFloor_Ici
    (fun t ht ↦ (hasDerivAt_lilFloor
      (by linarith [Set.mem_Ici.mp ht])).differentiableAt.differentiableWithinAt)
    (monotoneOn_lilThreshold_Ici hd₀ hd₁)
    (by rw [lilFloor_zero, neg_zero]; exact lilThreshold_zero_pos hd₀)
    hint
    (strictMonoOn_lilThreshold_Ici hd₀ hd₁ (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr zero_le_one) (by norm_num))
    (c_der := 1 / ((1 + (1 / 2 : ℝ)) * Real.sqrt (2 * Real.pi)))
    (by positivity)
    (fun t ht ↦ by
      rw [deriv_lilFloor_of_gt (by linarith [ht.1])]
      have hpos1 : 0 < 1 + t := by linarith [ht.1]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)))
  rwa [hint_eq] at hlt

/-! ### Implicit finite-time law of the iterated logarithm -/

private lemma implicit_lil_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ δ : ℝ}
    (hM : Supermartingale (gaussianMixtureProcess (centeredPartialSum X μ)) ℱ P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 - Real.exp (-1)) :
    P.real {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} < δ := by
  let d := lilCalibratedDelta δ
  have hδ_lt_1 : δ < 1 := by linarith [Real.exp_pos (-1 : ℝ)]
  have hd₀ : 0 < d := by
    dsimp [d]; rw [lilCalibratedDelta_def, neg_pos]
    exact Real.log_neg (by linarith) (by linarith)
  have hd₁ : d ≤ 1 := lilCalibratedDelta_le_one hδ₁
  let f : ℕ → ℝ := fun n ↦ lilFloor n
  let g : ℕ → ℝ := fun n ↦ lilThreshold d n
  have hf : Monotone f := fun i j hij ↦ monotoneOn_lilFloor_Ici
    (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hg : Monotone g := fun i j hij ↦ monotoneOn_lilThreshold_Ici hd₀ hd₁
    (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hfg0 : -f 0 < g 0 := by
    simp only [f, g, Nat.cast_zero, lilFloor_zero, neg_zero]
    exact lilThreshold_zero_pos hd₀
  let M := gaussianMixtureProcess (centeredPartialSum X μ)
  have hM_low : ∀ n ω, -f n ≤ M n ω := fun n ω ↦ by
    simpa [M, f, lilFloor_def, add_comm] using
      gaussianMixtureProcess_ge (centeredPartialSum X μ) n ω
  have hdisc := ville_monotonic_upper_bound hf hg hfg0 hM hM_low
  rw [← floorHuggerSurvival_zero_eq_tprod hf hg hfg0] at hdisc
  have hM0 : ∫ ω, M 0 ω ∂P = 0 := integral_gaussianMixtureProcess_centeredPartialSum_zero P X μ
  have hfrac_eq : (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) = 1 := by
    rw [hM0, sub_zero, show f 0 = 0 by simp [f], add_zero]
    have hg0_ne : g 0 ≠ 0 := by
      have := hfg0; simp only [f, Nat.cast_zero, lilFloor_zero, neg_zero] at this; exact this.ne'
    exact div_self hg0_ne
  rw [hfrac_eq, one_mul] at hdisc
  have hev : {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} =
      {ω | ∃ n : ℕ, g n ≤ M n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lilTau_eq_lilUpperAux, M, gaussianMixtureProcess_def, g]
    exact exists_congr fun n ↦ (lilThreshold_le_gaussianMixtureKernel_iff d _ n).symm
  rw [hev]
  have hlt := exp_neg_integral_Ioi_lt_floorHuggerSurvival_lil hd₀ hd₁
  have h1_exp : 1 - Real.exp (-d) = δ := one_sub_exp_neg_lilCalibratedDelta hδ_lt_1
  linarith

private lemma measurableSet_lilTau_crossing {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ δ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i)) :
    MeasurableSet {ω | ∃ n : ℕ, lilTau δ n ≤
      erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} := by
  have heq : {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} =
      ⋃ n : ℕ, {ω | lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const ?_
  have hS : Measurable (centeredPartialSum X μ n) :=
    (measurable_centeredPartialSum hX_meas μ n).mono (ℱ.le n) le_rfl
  exact measurable_erfPotential.comp (hS.div_const _)

private lemma le_one_sub_exp_neg_one_of_le_three_fifths {δ : ℝ} (hδ₁ : δ ≤ 3 / 5) :
    δ ≤ 1 - Real.exp (-1) := by
  have hlt := Real.exp_one_gt_d9
  have hinv : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h2 : (5 / 2 : ℝ) < Real.exp 1 := by linarith
  have : (Real.exp 1)⁻¹ < (5 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
  linarith

private lemma implicit_lil_bounds_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ δ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hM : Supermartingale (gaussianMixtureProcess (centeredPartialSum X μ)) ℱ P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    P.real {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} < δ ∧
      1 - δ < P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} ∧
      1 - δ ≤ P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) ≤ lilTau δ n} := by
  have hlt := implicit_lil_of_supermartingale hM hδ₀
    (le_one_sub_exp_neg_one_of_le_three_fifths hδ₁)
  have hm := measurableSet_lilTau_crossing (μ := μ) (δ := δ) hX_meas
  have hcompl : {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} =
      {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))}ᶜ := by
    ext ω; simp
  have hprob_lt : 1 - δ < P.real {ω | ∀ n : ℕ,
      erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} := by
    rw [hcompl, probReal_compl_eq_one_sub hm]; linarith
  have hle_set : {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} ⊆
      {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) ≤ lilTau δ n} :=
    fun ω h n ↦ (h n).le
  exact ⟨hlt, hprob_lt, hprob_lt.le.trans (measureReal_mono hle_set)⟩

/-- **Implicit finite-time LIL** (conditional sub-Gaussian MGF form):
for any filtration `ℱ`, increments `X_i` that are `ℱ_{i+1}`-measurable with `1`-sub-Gaussian
conditional MGF around `μ`, and `0 < δ ≤ 3/5`, we have both `P.real {∃ n, ...} < δ` and
`1 - δ < P.real {∀ n, erfPotential (S_n / √(n + 1)) < lilTau δ n}`. -/
theorem implicit_lil_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ δ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2))
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    P.real {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} < δ ∧
      1 - δ < P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} ∧
      1 - δ ≤ P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) ≤ lilTau δ n} :=
  implicit_lil_bounds_of_supermartingale hX_meas
    (supermartingale_gaussianMixtureProcess_of_condExp_le hX_meas hX_int hX_cond) hδ₀ hδ₁

/-- **Implicit finite-time LIL** (independent `1`-sub-Gaussian sequence form). -/
theorem implicit_lil_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    P.real {ω | ∃ n : ℕ, lilTau δ n ≤
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1))} < δ ∧
      1 - δ < P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} ∧
      1 - δ ≤ P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)) ≤ lilTau δ n} :=
  implicit_lil_bounds_of_supermartingale (ℱ := prefixFiltration X hX)
    (fun i ↦ measurable_prefixFiltration_of_lt hX (Nat.lt_succ_self i))
    (supermartingale_gaussianMixtureProcess_of_iIndepFun hX hindep hsubG) hδ₀ hδ₁

/-- **Implicit finite-time LIL** (Lemma `\label{lem:implicit_lil}`, i.i.d. standard normal form):
for an independent sequence `X` of standard normal random variables (`gaussianReal 0 1`) and
`0 < δ ≤ 3/5`, with probability strictly larger than `1 - δ`, simultaneously for all `n : ℕ`,
`I (S_n / √(n + 1)) ≤ (ln(n + 1) / √(2π) + e) / δ' * ln(ln(n + 1) / √(2π) + e) ^ 2`. -/
theorem implicit_lil_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      erfPotential (centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)) ≤ lilTau δ n} := by
  have hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - 0) 1 P := fun i ↦ by
    simpa using hasSubgaussianMGF_of_gaussianReal (hLaw i)
  have h := implicit_lil_of_iIndepFun hX hindep hsubG hδ₀ hδ₁
  have hsub : {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} ⊆
      {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)) ≤ lilTau δ n} :=
    fun ω hw n ↦ (hw n).le
  exact lt_of_lt_of_le h.2.1 (measureReal_mono hsub)


private lemma explicit_lil_subset_of_rem {Ω : Type*} {δ : ℝ} {S : ℕ → Ω → ℝ} {R : ℕ → ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) (hR : ∀ n, explicit_lil_remainder δ n ≤ R n) :
    {ω | ∀ n : ℕ, erfPotential (S n ω / Real.sqrt ((n : ℝ) + 1)) < lilTau δ n} ⊆
      {ω | ∀ n : ℕ, |S n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) + R n} := by
  intro ω hω n
  rw [← one_add_sqrt_two_mul_lilTau δ n]
  have hR' : invertRemainder (lilTau δ n) ≤ R n := by simpa [explicit_lil_remainder_def] using hR n
  exact (abs_le_of_erfPotential_integral_le (lilTau_pos hδ₀ hδ₁ n) (hω n).le).trans
    (add_le_add_right hR' _)

/-- **Explicit finite-time LIL** (conditional sub-Gaussian MGF form, with exact remainder
`invertRemainder`). -/
theorem explicit_lil_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ δ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2))
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          explicit_lil_remainder δ n} :=
  lt_of_lt_of_le (implicit_lil_of_condExp_le hX_meas hX_int hX_cond hδ₀ hδ₁).2.1
    (measureReal_mono (explicit_lil_subset_of_rem hδ₀ hδ₁ fun _ ↦ le_rfl))

/-- **Explicit finite-time LIL** (independent `1`-sub-Gaussian sequence form). -/
theorem explicit_lil_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          explicit_lil_remainder δ n} :=
  lt_of_lt_of_le (implicit_lil_of_iIndepFun hX hindep hsubG hδ₀ hδ₁).2.1
    (measureReal_mono (explicit_lil_subset_of_rem hδ₀ hδ₁ fun _ ↦ le_rfl))

/-- **Explicit finite-time LIL** (Lemma `\label{lem:explicit_lil}`, i.i.d. standard normal form
with exact remainder `explicit_lil_remainder`). -/
theorem explicit_lil_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          explicit_lil_remainder δ n} :=
  explicit_lil_of_iIndepFun hX hindep
    (fun i ↦ by simpa using hasSubgaussianMGF_of_gaussianReal (hLaw i)) hδ₀ hδ₁

/-- Printed-remainder variant of Lemma `\label{lem:explicit_lil}` with
`explicit_lil_printed_remainder` (still valid because
`explicit_lil_remainder ≤ explicit_lil_printed_remainder`). -/
theorem explicit_lil_printed_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          explicit_lil_printed_remainder δ n} :=
  lt_of_lt_of_le
    (implicit_lil_of_iIndepFun hX hindep
      (fun i ↦ by simpa using hasSubgaussianMGF_of_gaussianReal (hLaw i)) hδ₀ hδ₁).2.1
    (measureReal_mono (explicit_lil_subset_of_rem hδ₀ hδ₁
      fun n ↦ (explicit_lil_remainder_lt_printed hδ₀ hδ₁ n).le))

/-! ### Simplified finite-time LIL (`lem:simpler_lil`) and `κ`-prior scaling -/

/-- **Simplified finite-time LIL** (Lemma `\label{lem:simpler_lil}`, conditional sub-Gaussian
martingale-difference form): for any sequence `(X_i)` adapted to `(ℱ_{i+1})` with common
conditional mean `μ` and `1`-sub-Gaussian conditional MGF, and any `0 < δ ≤ 3/5`, with
probability strictly larger than `1 - δ`, simultaneously for all `n : ℕ`,
`|S_n / √(n + 1)| ≤ √(2 ln(1 + (ln(n + 1)/√π + e √2)/δ' * ln^2(ln(n + 1)/√(2π) + e))) + 1/√2`.
-/
theorem simpler_lil_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ δ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2))
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          1 / Real.sqrt 2} :=
  lt_of_lt_of_le (implicit_lil_of_condExp_le hX_meas hX_int hX_cond hδ₀ hδ₁).2.1
    (measureReal_mono (explicit_lil_subset_of_rem hδ₀ hδ₁
      (explicit_lil_remainder_le_inv_sqrt_two hδ₀ hδ₁)))

/-- **Simplified finite-time LIL** (Lemma `\label{lem:simpler_lil}`, independent `1`-sub-Gaussian
sequence form). -/
theorem simpler_lil_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          1 / Real.sqrt 2} :=
  lt_of_lt_of_le (implicit_lil_of_iIndepFun hX hindep hsubG hδ₀ hδ₁).2.1
    (measureReal_mono (explicit_lil_subset_of_rem hδ₀ hδ₁
      (explicit_lil_remainder_le_inv_sqrt_two hδ₀ hδ₁)))

/-- **Simplified finite-time LIL** (`HasCondSubgaussianMGF` Mathlib predicate version on standard
Borel spaces). -/
theorem simpler_lil_of_hasCondSubgaussianMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {μ δ : ℝ} (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_subG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ X i ω - μ) 1 P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          1 / Real.sqrt 2} :=
  simpler_lil_of_condExp_le hX_meas (fun i η ↦ (hX_subG i).integrable_exp_mul η)
    (fun i η ↦ by filter_upwards [(hX_subG i).ae_condExp_le η] with ω hω; simpa using hω)
    hδ₀ hδ₁

/-- **Simplified finite-time LIL** (i.i.d. standard normal form). -/
theorem simpler_lil_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta δ *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          1 / Real.sqrt 2} :=
  simpler_lil_of_iIndepFun hX hindep
    (fun i ↦ by simpa using hasSubgaussianMGF_of_gaussianReal (hLaw i)) hδ₀ hδ₁

/-- Scaled time-uniform LIL for the `κ`-scaled improper Gaussian prior (`0 < κ`), scaling `S_n` by
`κ` and effective sample size `n` by `n / κ ^ 2` (Appendix B prior-scaling remark). -/
theorem simpler_lil_scaled_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ δ κ : ℝ} (hκ : 0 < κ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    1 - δ < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω| ≤
        κ * Real.sqrt ((n : ℝ) / κ ^ 2 + 1) *
          (Real.sqrt (2 * Real.log (1 + Real.sqrt 2 *
            lilUpperAux (lilCalibratedDelta δ) (lilFloor ((n : ℝ) / κ ^ 2)))) +
            1 / Real.sqrt 2)} := by
  let d := lilCalibratedDelta δ
  have hδ_lt_1 : δ < 1 := by linarith
  have hd₀ : 0 < d := lilCalibratedDelta_pos hδ₀ hδ₁
  have hδ₁' : δ ≤ 1 - Real.exp (-1) := le_one_sub_exp_neg_one_of_le_three_fifths hδ₁
  have hd₁ : d ≤ 1 := lilCalibratedDelta_le_one hδ₁'
  let f : ℝ → ℝ := fun t ↦ lilFloor (t / κ ^ 2)
  let g : ℝ → ℝ := fun t ↦ lilThreshold d (t / κ ^ 2)
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun x hx y hy hxy ↦
    monotoneOn_lilFloor_Ici (div_nonneg (Set.mem_Ici.mp hx) (sq_nonneg κ))
      (div_nonneg (Set.mem_Ici.mp hy) (sq_nonneg κ)) (div_le_div_of_nonneg_right hxy (sq_nonneg κ))
  have hf_diff : DifferentiableOn ℝ f (Set.Ici 0) := fun x hx ↦ by
    have hnn : 0 ≤ x / κ ^ 2 := div_nonneg (Set.mem_Ici.mp hx) (sq_nonneg κ)
    have hgt : -1 < x / κ ^ 2 := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ t / κ ^ 2) (1 / κ ^ 2) x := (hasDerivAt_id x).div_const _
    have h1 := (hasDerivAt_lilFloor hgt).comp x hd
    exact h1.differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    monotoneOn_lilThreshold_Ici hd₀ hd₁ (div_nonneg (Set.mem_Ici.mp hx) (sq_nonneg κ))
      (div_nonneg (Set.mem_Ici.mp hy) (sq_nonneg κ)) (div_le_div_of_nonneg_right hxy (sq_nonneg κ))
  have hg_smono : StrictMonoOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    strictMonoOn_lilThreshold_Ici hd₀ hd₁ (div_nonneg (Set.mem_Ici.mp hx) (sq_nonneg κ))
      (div_nonneg (Set.mem_Ici.mp hy) (sq_nonneg κ))
      (div_lt_div_of_pos_right hxy (sq_pos_of_pos hκ))
  have hfg0 : -f 0 < g 0 := by
    simp only [f, g, zero_div, lilFloor_zero, neg_zero]
    exact lilThreshold_zero_pos hd₀
  have hfd : Monotone (fun n : ℕ ↦ f n) := fun i j hij ↦
    hf_mono (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hgd : Monotone (fun n : ℕ ↦ g n) := fun i j hij ↦
    hg_mono (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hfgd0 : -f (0 : ℕ) < g (0 : ℕ) := by simpa using hfg0
  let M := scaledGaussianMixtureProcess κ (centeredPartialSum X μ)
  have hM := supermartingale_scaledGaussianMixtureProcess_of_iIndepFun hκ hX hindep hsubG
  have hM_low : ∀ (n : ℕ) ω, -f n ≤ M n ω := fun n ω ↦ by
    simpa [M, f, lilFloor_def, add_comm] using
      scaledGaussianMixtureProcess_ge hκ (centeredPartialSum X μ) n ω
  have hdisc := ville_monotonic_upper_bound hfd hgd hfgd0 hM hM_low
  rw [← floorHuggerSurvival_zero_eq_tprod hfd hgd hfgd0] at hdisc
  have hM0 : ∫ ω, M 0 ω ∂P = 0 := by
    have hz : ∀ ω, M 0 ω = 0 := fun ω ↦ by
      simp [M, scaledGaussianMixtureProcess_def, scaledGaussianMixtureKernel_eq hκ]
    simp [hz]
  have hfrac_eq : (g (0 : ℕ) - ∫ ω, M 0 ω ∂P) / (g (0 : ℕ) + f (0 : ℕ)) = 1 := by
    rw [hM0, sub_zero, Nat.cast_zero, show f 0 = 0 by simp [f], add_zero]
    have hg0_ne : g 0 ≠ 0 := by
      have := hfg0; simp only [f, zero_div, lilFloor_zero, neg_zero] at this; exact this.ne'
    exact div_self hg0_ne
  rw [hfrac_eq, one_mul] at hdisc
  have hint_sc : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t) = d := by
    let φ : ℝ → ℝ := fun t ↦ t / κ ^ 2
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := fun x _ y _ hxy ↦
      div_le_div_of_nonneg_right hxy (sq_nonneg κ)
    have hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0) := by
      refine ⟨fun x hx ↦ div_nonneg hx (sq_nonneg κ), fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · exact (div_left_inj₀ (sq_pos_of_pos hκ).ne').mp hxy
      · exact ⟨y * κ ^ 2, mul_nonneg hy (sq_nonneg κ), by simp [φ, (sq_pos_of_pos hκ).ne']⟩
    have hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0) := fun t _ ↦
      ((hasDerivAt_id t).div_const (κ ^ 2)).differentiableAt.differentiableWithinAt
    have hf0_diff : DifferentiableOn ℝ lilFloor (Set.Ici 0) := fun t ht ↦
      (hasDerivAt_lilFloor
        (by linarith [Set.mem_Ici.mp ht])).differentiableAt.differentiableWithinAt
    have hint_comm : IntegrableOn (fun u ↦ deriv lilFloor u / (lilThreshold d u + lilFloor u))
        (Set.Ioi 0) := by
      simpa only [add_comm] using integrableOn_Ioi_deriv_lilFloor_div d
    have hint_eq_comm :
        ∫ u in Set.Ioi (0 : ℝ), deriv lilFloor u / (lilThreshold d u + lilFloor u) = d := by
      simpa only [add_comm] using integral_Ioi_deriv_lilFloor_div_eq d
    exact ⟨(integrableOn_deriv_div_comp_iff_of_bijOn hf0_diff hφ_mono hφ_bij hφ_diff).mpr hint_comm,
      (integral_Ioi_deriv_div_comp_of_bijOn hf0_diff hφ_mono hφ_bij hφ_diff).trans hint_eq_comm⟩
  have hlt_surv : Real.exp (-d) < floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 0 := by
    have hk2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ
    have hhalf_gt : (-1 : ℝ) < (1 / 2 : ℝ) / κ ^ 2 :=
      lt_trans (by norm_num) (div_pos (by norm_num) hk2_pos)
    have hder_half : HasDerivAt f (1 / ((1 + (1 / 2 : ℝ) / κ ^ 2) * Real.sqrt (2 * Real.pi)) *
        (1 / κ ^ 2)) (1 / 2) := by
      have hd : HasDerivAt (fun t : ℝ ↦ t / κ ^ 2) (1 / κ ^ 2) (1 / 2) :=
        (hasDerivAt_id (1 / 2 : ℝ)).div_const _
      exact (hasDerivAt_lilFloor hhalf_gt).comp (1 / 2 : ℝ) hd
    have hder_pos : 0 < deriv f (1 / 2) := by
      rw [hder_half.deriv]; positivity
    have hder_ge : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), deriv f (1 / 2) ≤ deriv f t := fun t ht ↦ by
      have ht_nn : 0 ≤ t / κ ^ 2 := div_nonneg ht.1.le hk2_pos.le
      have ht_gt : -1 < t / κ ^ 2 := by linarith
      have hd : HasDerivAt (fun y : ℝ ↦ y / κ ^ 2) (1 / κ ^ 2) t := (hasDerivAt_id t).div_const _
      have h1 : HasDerivAt f (1 / ((1 + t / κ ^ 2) * Real.sqrt (2 * Real.pi)) *
          (1 / κ ^ 2)) t := (hasDerivAt_lilFloor ht_gt).comp t hd
      rw [h1.deriv, hder_half.deriv]
      have hsub : 1 + t / κ ^ 2 ≤ 1 + (1 / 2 : ℝ) / κ ^ 2 := by gcongr; exact ht.2
      have hpos_t : 0 < 1 + t / κ ^ 2 := by linarith
      have hle_div : 1 / ((1 + (1 / 2 : ℝ) / κ ^ 2) * Real.sqrt (2 * Real.pi)) ≤
          1 / ((1 + t / κ ^ 2) * Real.sqrt (2 * Real.pi)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hsub (by positivity))
      exact mul_le_mul_of_nonneg_right hle_div (by positivity)
    have hsurv_lt := exp_neg_integral_Ioi_lt_floorHuggerSurvival_of_step0
      hf_mono hf_diff hg_mono hfg0 hint_sc.1
      (hg_smono (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr zero_le_one) (by norm_num))
      hder_pos hder_ge
    rwa [hint_sc.2] at hsurv_lt
  have h1_exp : 1 - Real.exp (-d) = δ := one_sub_exp_neg_lilCalibratedDelta hδ_lt_1
  have hcross_lt : P.real {ω | ∃ n : ℕ, g n ≤ M n ω} < δ := by
    have hlt' : 1 - floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 0 < δ := by
      rw [← h1_exp]; exact sub_lt_sub_left hlt_surv 1
    exact hdisc.trans_lt hlt'
  let A : Set Ω := {ω | ∃ n : ℕ, g n ≤ M n ω}
  have hA_meas : MeasurableSet A := by
    have heq : A = ⋃ n : ℕ, {ω | g n ≤ M n ω} := by ext ω; simp [A]
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const
        ((hM.stronglyAdapted n).mono ((prefixFiltration X hX).le n)).measurable
  have hcompl : Aᶜ = {ω | ∀ n : ℕ, M n ω < g n} := by ext ω; simp [A]
  have hcomp_gt : 1 - δ < P.real Aᶜ := by
    rw [probReal_compl_eq_one_sub hA_meas]; linarith
  have hsub : Aᶜ ⊆ {ω | ∀ n : ℕ,
      |centeredPartialSum X μ n ω| ≤
        κ * Real.sqrt ((n : ℝ) / κ ^ 2 + 1) *
          (Real.sqrt (2 * Real.log (1 + Real.sqrt 2 *
            lilUpperAux (lilCalibratedDelta δ) (lilFloor ((n : ℝ) / κ ^ 2)))) +
            1 / Real.sqrt 2)} := by
    intro ω hω n
    have hlt : M n ω < g n := by
      have : ω ∈ Aᶜ := hω
      rw [hcompl] at this
      exact this n
    have hle : scaledGaussianMixtureKernel κ (centeredPartialSum X μ n ω) n ≤
        lilUpperAux d (lilFloor ((n : ℝ) / κ ^ 2)) - lilFloor ((n : ℝ) / κ ^ 2) := by
      simpa [M, scaledGaussianMixtureProcess_def, g, lilThreshold_def] using hlt.le
    have hunit : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ,
        gaussianMixtureAux z t 1 ≤ lilUpperAux d (lilFloor t) - lilFloor t →
        |z| ≤ Real.sqrt (t + 1) *
          (Real.sqrt (2 * Real.log (1 + Real.sqrt 2 * lilUpperAux d (lilFloor t))) +
            1 / Real.sqrt 2) := by
      intro t ht z hz
      rw [gaussianMixtureAux_eq z ht zero_lt_one, one_pow, div_one, add_comm 1 t] at hz
      have hτ_pos : 0 < lilUpperAux d (lilFloor t) := lilUpperAux_pos hd₀ (lilFloor_nonneg ht)
      have hI_le : erfPotential (z / Real.sqrt (t + 1)) ≤ lilUpperAux d (lilFloor t) := by
        have hlil : Real.log (t + 1) / Real.sqrt (2 * Real.pi) = lilFloor t := by
          rw [lilFloor_def, add_comm 1 t]
        rw [hlil] at hz; linarith
      have hinv := abs_le_inv_sqrt_two_of_erfPotential_integral_le hτ_pos hI_le
      have hst : 0 < Real.sqrt (t + 1) := Real.sqrt_pos.mpr (by linarith)
      rw [abs_div, abs_of_pos hst, div_le_iff₀ hst] at hinv
      rwa [mul_comm] at hinv
    have hsc := scaledGaussianMixture_abs_bound_of_unit_bound hκ hunit
      (s := centeredPartialSum X μ n ω) (n := n) hle
    simpa [d, mul_assoc] using hsc
  exact lt_of_lt_of_le hcomp_gt (measureReal_mono hsub)

/-- Concrete intended-domain non-vacuity witness instantiating `simpler_lil_of_gaussianReal` on
the canonical infinite product of standard normal distributions
`Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` at `δ = 1 / 2`. -/
theorem simpler_lil_gaussianReal_infinitePi_witness :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    1 / 2 < P.real {ω | ∀ n : ℕ,
      |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
        Real.sqrt (2 * Real.log (1 +
          (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
            lilCalibratedDelta (1 / 2) *
          Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
            Real.exp 1) ^ 2)) +
          1 / Real.sqrt 2} := by
  intro P X
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i ↦
    { aemeasurable := (hX i).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ ↦ gaussianReal 0 1) i }
  have h := simpler_lil_of_gaussianReal hX hindep hLaw (δ := 1 / 2) (by norm_num) (by norm_num)
  linarith

/-! ### Sharpness of `0 < δ` and counterexamples for `δ ≤ 0` -/

/-- On any probability space `(Ω, P)`, no event `E` can have probability strictly exceeding
`1 - δ` when `δ ≤ 0`, because `P.real E ≤ 1 ≤ 1 - δ`. -/
theorem not_one_sub_lt_measureReal_of_nonpos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ≤ 0) (E : Set Ω) :
    ¬ (1 - δ < P.real E) := by
  have hle : P.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  linarith

/-- Concrete counterexample on `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` confirming that
`0 < δ` cannot be omitted in Lemmas 4.1, B.1, and B.3: the coordinate projections
`X i ω = ω i` form an i.i.d. `gaussianReal 0 1` sequence, yet for every `δ ≤ 0` (all of which
satisfy `δ ≤ 3 / 5`), none of the implicit, explicit, or simplified finite-time LIL events has
probability strictly greater than `1 - δ`. -/
theorem not_lil_gaussianReal_of_nonpos_delta :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
      (∀ i, HasLaw (X i) (gaussianReal 0 1) P) ∧
      ∀ δ ≤ (0 : ℝ), δ ≤ 3 / 5 ∧
        ¬ (1 - δ < P.real {ω | ∀ n : ℕ,
          erfPotential (centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)) ≤
            lilTau δ n}) ∧
        ¬ (1 - δ < P.real {ω | ∀ n : ℕ,
          |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
            Real.sqrt (2 * Real.log (1 +
              (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
                lilCalibratedDelta δ *
              Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
                Real.exp 1) ^ 2)) +
              explicit_lil_printed_remainder δ n}) ∧
        ¬ (1 - δ < P.real {ω | ∀ n : ℕ,
          |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
            Real.sqrt (2 * Real.log (1 +
              (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
                lilCalibratedDelta δ *
              Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
                Real.exp 1) ^ 2)) +
              1 / Real.sqrt 2}) := by
  intro P X
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i ↦
    { aemeasurable := (hX i).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ ↦ gaussianReal 0 1) i }
  refine ⟨hX, hindep, hLaw, fun δ hδ ↦ ⟨by linarith,
    not_one_sub_lt_measureReal_of_nonpos P hδ _,
    not_one_sub_lt_measureReal_of_nonpos P hδ _,
    not_one_sub_lt_measureReal_of_nonpos P hδ _⟩⟩

/-- Direct refutation of the unguarded `∀ δ ≤ 3 / 5` quantification (without `0 < δ`) in
Lemmas B.3, B.1, and 4.1 on `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`. -/
theorem not_forall_le_three_fifths_lil_gaussianReal :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    (¬ ∀ δ ≤ (3 / 5 : ℝ), 1 - δ < P.real {ω | ∀ n : ℕ,
        erfPotential (centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)) ≤
          lilTau δ n}) ∧
      (¬ ∀ δ ≤ (3 / 5 : ℝ), 1 - δ < P.real {ω | ∀ n : ℕ,
        |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
          Real.sqrt (2 * Real.log (1 +
            (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
              lilCalibratedDelta δ *
            Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
              Real.exp 1) ^ 2)) +
            explicit_lil_remainder δ n}) ∧
      (¬ ∀ δ ≤ (3 / 5 : ℝ), 1 - δ < P.real {ω | ∀ n : ℕ,
        |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
          Real.sqrt (2 * Real.log (1 +
            (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
              lilCalibratedDelta δ *
            Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
              Real.exp 1) ^ 2)) +
            explicit_lil_printed_remainder δ n}) ∧
      (¬ ∀ δ ≤ (3 / 5 : ℝ), 1 - δ < P.real {ω | ∀ n : ℕ,
        |centeredPartialSum X 0 n ω / Real.sqrt ((n : ℝ) + 1)| ≤
          Real.sqrt (2 * Real.log (1 +
            (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
              lilCalibratedDelta δ *
            Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) +
              Real.exp 1) ^ 2)) +
            1 / Real.sqrt 2}) := by
  intro P X
  have h0 : (0 : ℝ) ≤ 3 / 5 := by norm_num
  exact ⟨fun h ↦ not_one_sub_lt_measureReal_of_nonpos P le_rfl _ (h 0 h0),
    fun h ↦ not_one_sub_lt_measureReal_of_nonpos P le_rfl _ (h 0 h0),
    fun h ↦ not_one_sub_lt_measureReal_of_nonpos P le_rfl _ (h 0 h0),
    fun h ↦ not_one_sub_lt_measureReal_of_nonpos P le_rfl _ (h 0 h0)⟩

end Papers.arxiv_2502_16019
