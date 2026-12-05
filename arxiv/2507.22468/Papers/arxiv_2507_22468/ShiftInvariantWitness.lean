module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.ShiftInvariantBasic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Joint `V²(hatGenerator)` Sampling-Set and Non-Collinear Signal Witnesses

This module constructs concrete joint intended-domain non-vacuity witnesses for conjugate phase
retrieval in the shift-invariant space `V²(hatGenerator)` (Section 4 `\label{cpr.sis.sec}`) of
Cheng, Wu, and Xian (`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.isSamplingSet_hatGenerator_two`: proof that the shifted integer lattice
  `x n = n + 1` is an `L²` sampling set for `V²(hatGenerator)`.
* `Papers.arxiv_2507_22468.exists_hatGenerator_adj_witness`: explicit continuous signal
  `f ∈ V²(hatGenerator)` whose samples at `n + 1` satisfy consecutive non-collinearity for all
  `n ∈ ℤ`.

## Source correspondence

* Section 4, non-vacuity witnesses for Theorem 4.2 and Theorem 4.3 in `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2507_22468

private lemma hatGenerator_eval_unit (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hatGenerator t = t := by
  simp only [hatGenerator_apply]
  have habs : |t - 1| = 1 - t := by rw [abs_of_nonpos (by linarith)]; ring
  rw [habs, sub_sub_cancel, max_eq_left ht0]

private lemma hatGenerator_eval_unit_shift (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hatGenerator (t + 1) = 1 - t := by
  simp only [hatGenerator_apply, add_sub_cancel_right, abs_of_nonneg ht0,
    max_eq_left (sub_nonneg.mpr ht1)]

private lemma hatGenerator_eval_shift_eq_zero {n m : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hm1 : m ≠ n) (hm2 : m ≠ n - 1) :
    hatGenerator ((n : ℝ) + t - (m : ℝ)) = 0 := by
  by_cases hlt : n < m
  · have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by
      have : n + 1 ≤ m := by omega
      exact_mod_cast this
    exact hatGenerator_eq_zero_of_le_zero (by linarith)
  · have hm_le : (m : ℝ) ≤ (n : ℝ) - 2 := by
      have : m ≤ n - 2 := by omega
      exact_mod_cast this
    exact hatGenerator_eq_zero_of_two_le (by linarith)

private lemma hat_expansion_on_Ico {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, f x = ∑' m : ℤ, c m * (hatGenerator (x - (m : ℝ)) : ℂ))
    (n : ℤ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    f ((n : ℝ) + t) = ((1 - t : ℝ) : ℂ) * c (n - 1) + (t : ℂ) * c n := by
  rw [hf ((n : ℝ) + t), tsum_eq_sum (s := ({n - 1, n} : Finset ℤ))]
  · have hne : n - 1 ≠ n := by omega
    rw [Finset.sum_pair hne]
    have h1 : (n : ℝ) + t - ((n - 1 : ℤ) : ℝ) = t + 1 := by push_cast; ring
    have h2 : (n : ℝ) + t - (n : ℝ) = t := by ring
    rw [h1, h2, hatGenerator_eval_unit_shift t ht0 ht1.le, hatGenerator_eval_unit t ht0 ht1.le]
    ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [hatGenerator_eval_shift_eq_zero ht0 ht1 hm.2 hm.1]
    simp

private lemma hat_sample_at_int_add_one {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, f x = ∑' m : ℤ, c m * (hatGenerator (x - (m : ℝ)) : ℂ)) (n : ℤ) :
    f ((n : ℝ) + 1) = c n := by
  have h := hat_expansion_on_Ico hf (n + 1) (t := 0) le_rfl zero_lt_one
  push_cast at h
  simpa using h

private lemma integral_linear_interp_norm_sq (a b : ℂ) :
    ∫ t in (0 : ℝ)..1, ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ^ 2 =
      (‖a‖ ^ 2 + (a.re * b.re + a.im * b.im) + ‖b‖ ^ 2) / 3 := by
  have hfn : ∀ t : ℝ,
      ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ^ 2 =
        ‖a‖ ^ 2 * (1 - 2 * t + t ^ 2) +
          2 * (a.re * b.re + a.im * b.im) * (t - t ^ 2) +
          ‖b‖ ^ 2 * t ^ 2 := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hfn]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖a‖ ^ 2 * (1 - 2 * t + t ^ 2)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (a.re * b.re + a.im * b.im) * (t - t ^ 2)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ ‖b‖ ^ 2 * t ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hI1 : ∫ t in (0 : ℝ)..1, (1 - 2 * t + t ^ 2) = 1 / 3 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 + x ^ 3 / 3) (1 - 2 * t + t ^ 2) t := by
      intro t _
      refine (((hasDerivAt_id' t).sub (hasDerivAt_pow 2 t)).add
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have hI2 : ∫ t in (0 : ℝ)..1, (t - t ^ 2) = 1 / 6 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 3) (t - t ^ 2) t := by
      intro t _
      convert ((hasDerivAt_pow 2 t).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 3) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have hI3 : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  rw [hI1, hI2, hI3]
  ring

private lemma linear_interp_norm_sq_bounds (a b : ℂ) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) / 6 ≤
      (‖a‖ ^ 2 + (a.re * b.re + a.im * b.im) + ‖b‖ ^ 2) / 3 ∧
    (‖a‖ ^ 2 + (a.re * b.re + a.im * b.im) + ‖b‖ ^ 2) / 3 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [ha, hb]
  constructor
  · nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]
  · nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

private lemma lintegral_Ico_hat_eq {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, f x = ∑' m : ℤ, c m * (hatGenerator (x - (m : ℝ)) : ℂ)) (n : ℤ) :
    ∫⁻ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖f x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 +
        ((c (n - 1)).re * (c n).re + (c (n - 1)).im * (c n).im) + ‖c n‖ ^ 2) / 3) := by
  let g : ℝ → ℝ := fun t ↦ ‖((1 - t : ℝ) : ℂ) * c (n - 1) + (t : ℂ) * c n‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ sq_nonneg _
  have hshift :
      ∫⁻ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖f x‖ₑ ^ (2 : ℝ) =
        ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (g t) := by
    have hpre : (fun t : ℝ ↦ (n : ℝ) + t) ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) = Set.Ico 0 1 := by
      ext t; simp
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (n : ℝ)
    rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft (n : ℝ))
      (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)), hpre]
    refine setLIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
    rw [hat_expansion_on_Ico hf n ht.1 ht.2]
    simp only [g, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
  rw [hshift]
  have hIco_eq :
      ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (g t) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (g t) :=
    setLIntegral_congr Ico_ae_eq_Ioc
  rw [hIco_eq, ← ofReal_integral_eq_lintegral_ofReal
    (hg_cont.integrableOn_Ioc) (Filter.Eventually.of_forall hg_nn),
    ← intervalIntegral.integral_of_le zero_le_one]
  exact congrArg ENNReal.ofReal (integral_linear_interp_norm_sq (c (n - 1)) (c n))

private lemma iUnion_Ico_int :
    (⋃ n : ℤ, Set.Ico (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

/-- The shifted integers `x n = n + 1` form an `L²` sampling set for `V²(hatGenerator)`. -/
theorem isSamplingSet_hatGenerator_two :
    IsSamplingSet hatGenerator 2 (fun n : ℤ ↦ (n : ℝ) + 1) := by
  rw [isSamplingSet_iff_tsum_of_lt_top (by norm_num) ENNReal.ofNat_ne_top, isSeparated_iff]
  refine ⟨⟨1, zero_lt_one, fun n m hnm ↦ ?_⟩, 1, 3, zero_lt_one, by norm_num, fun f hf ↦ ?_⟩
  · have hsub : ((n : ℝ) + 1) - ((m : ℝ) + 1) = ((n - m : ℤ) : ℝ) := by push_cast; ring
    rw [hsub, ← Int.cast_abs]
    have hpos : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.mpr hnm)
    exact_mod_cast hpos
  · have hfc : Continuous f :=
      continuous_of_memShiftInvariantSpace_of_compactSupport
        continuous_hatGenerator hasCompactSupport_hatGenerator hf
    rw [memShiftInvariantSpace_iff] at hf
    rcases hf with ⟨c, _, _, hfeq⟩
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hL2 : eLpNorm f 2 volume ^ (2 : ℝ) = ∑' n : ℤ,
        ∫⁻ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖f x‖ₑ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hfc.aestronglyMeasurable, h2, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
        ENNReal.rpow_one]
      have hdisj :
          Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
        intro n m hnm
        rw [Function.onFun, Set.disjoint_left]
        intro x hxn hxm
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
          linarith [hxn.2, hxm.1]
        · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith [hxn.1, hxm.2]
      rw [← setLIntegral_univ, ← iUnion_Ico_int,
        lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
    have hsample : (∑' n : ℤ, ‖f ((n : ℝ) + 1)‖ₑ ^ (2 : ℝ)) =
        ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) := by
      congr 1; ext n
      rw [hat_sample_at_int_add_one hfeq n, ENNReal.rpow_two,
        ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
    have hshift_sum : (∑' n : ℤ, ENNReal.ofReal (‖c (n - 1)‖ ^ 2)) =
        ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) :=
      (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ ENNReal.ofReal (‖c k‖ ^ 2))
    have hsum_pair :
        (∑' n : ℤ, ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 + ‖c n‖ ^ 2) / 2)) =
          ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) := by
      calc
        ∑' n : ℤ, ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 + ‖c n‖ ^ 2) / 2)
            = ∑' n : ℤ, ENNReal.ofReal (1 / 2) *
                (ENNReal.ofReal (‖c (n - 1)‖ ^ 2) + ENNReal.ofReal (‖c n‖ ^ 2)) := by
              congr 1; ext n
              rw [div_eq_mul_inv, mul_comm, ← one_div,
                ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        _ = ENNReal.ofReal (1 / 2) *
              ((∑' n : ℤ, ENNReal.ofReal (‖c (n - 1)‖ ^ 2)) +
               (∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2))) := by
              rw [ENNReal.tsum_mul_left,
                Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        _ = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal 2 * ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2)) := by
              rw [hshift_sum, ← two_mul]
              congr 1
              rw [ENNReal.ofReal_ofNat]
        _ = ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
              norm_num
    have hsum_sixth :
        (∑' n : ℤ, ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 + ‖c n‖ ^ 2) / 6)) =
          ENNReal.ofReal (1 / 3) * ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) := by
      calc
        ∑' n : ℤ, ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 + ‖c n‖ ^ 2) / 6)
            = ∑' n : ℤ, ENNReal.ofReal (1 / 3) *
                ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 + ‖c n‖ ^ 2) / 2) := by
              congr 1; ext n
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
        _ = ENNReal.ofReal (1 / 3) * ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) := by
              rw [ENNReal.tsum_mul_left, hsum_pair]
    rw [hL2, hsample]
    simp_rw [lintegral_Ico_hat_eq hfeq]
    constructor
    · rw [ENNReal.ofReal_one, one_mul, ← hsum_pair]
      exact tsum_le_tsum (fun n ↦
        ENNReal.ofReal_le_ofReal (linear_interp_norm_sq_bounds (c (n - 1)) (c n)).2)
    · have hlo :
          ENNReal.ofReal (1 / 3) * (∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2)) ≤
            ∑' n : ℤ, ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 +
              ((c (n - 1)).re * (c n).re + (c (n - 1)).im * (c n).im) + ‖c n‖ ^ 2) / 3) := by
        rw [← hsum_sixth]
        exact tsum_le_tsum (fun n ↦
          ENNReal.ofReal_le_ofReal (linear_interp_norm_sq_bounds (c (n - 1)) (c n)).1)
      calc
        ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2)
            = ENNReal.ofReal 3 *
                (ENNReal.ofReal (1 / 3) * ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
              norm_num
        _ ≤ ENNReal.ofReal 3 *
              ∑' n : ℤ, ENNReal.ofReal ((‖c (n - 1)‖ ^ 2 +
                ((c (n - 1)).re * (c n).re + (c (n - 1)).im * (c n).im) + ‖c n‖ ^ 2) / 3) := by
              gcongr

/-- Joint non-vacuity witness for adjacent-order conjugate phase retrieval in `V²(hatGenerator)`:
there exists an explicit continuous signal `f ∈ V²(hatGenerator)` whose consecutive samples on the
`L²` sampling set `x n = n + 1` are all non-collinear. -/
theorem exists_hatGenerator_adj_witness :
    ∃ f : ℝ → ℂ,
      MemShiftInvariantSpace hatGenerator 2 f ∧
      Continuous f ∧
      ∀ n : ℤ, NonCollinear (f (((n + 1 : ℤ) : ℝ) + 1)) (f ((n : ℝ) + 1)) := by
  let c : ℤ → ℂ := fun n ↦ (((1 / 2 : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ))
  let f : ℝ → ℂ := fun x ↦ ∑' n : ℤ, c n * (hatGenerator (x - (n : ℝ)) : ℂ)
  have hmem_c : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hnorm : ∀ n : ℤ, ‖c n‖ ^ (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) ^ n.natAbs := by
      intro n
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2, Real.rpow_two]
      simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
        show ‖Complex.exp (Complex.I * (n : ℂ))‖ = 1 by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (n : ℝ), mul_one]
      rw [← pow_mul, mul_comm n.natAbs 2, pow_mul]
      norm_num
    simp_rw [hnorm]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hgeom, by simpa using hgeom⟩
  have hsumm : ∀ x : ℝ, Summable (fun n : ℤ ↦ c n * (hatGenerator (x - (n : ℝ)) : ℂ)) := by
    intro x
    let N : ℤ := Int.ceil (|x| + 2)
    refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    have hN : |x| + 2 ≤ (N : ℝ) := Int.le_ceil _
    have hzero : hatGenerator (x - (n : ℝ)) = 0 := by
      rcases hn with hneg | hpos
      · have hn_le : (n : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (show n ≤ -N - 1 by omega)
        exact hatGenerator_eq_zero_of_two_le (by linarith [neg_abs_le x])
      · have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ n by omega)
        exact hatGenerator_eq_zero_of_le_zero (by linarith [le_abs_self x])
    rw [hzero, Complex.ofReal_zero, mul_zero]
  have hf_mem : MemShiftInvariantSpace hatGenerator 2 f := by
    rw [memShiftInvariantSpace_iff]
    exact ⟨c, hmem_c, hsumm, fun _ ↦ rfl⟩
  have hf_cont : Continuous f :=
    continuous_of_memShiftInvariantSpace_of_compactSupport
      continuous_hatGenerator hasCompactSupport_hatGenerator hf_mem
  refine ⟨f, hf_mem, hf_cont, fun n ↦ ?_⟩
  rw [nonCollinear_iff]
  have h1 : f (((n + 1 : ℤ) : ℝ) + 1) = c (n + 1) :=
    hat_sample_at_int_add_one (fun _ ↦ rfl) (n + 1)
  have h0 : f ((n : ℝ) + 1) = c n := hat_sample_at_int_add_one (fun _ ↦ rfl) n
  rw [h1, h0]
  have hprod : c (n + 1) * star (c n) =
      (((1 / 2 : ℝ) ^ (n + 1).natAbs * (1 / 2 : ℝ) ^ n.natAbs : ℝ) : ℂ) *
        Complex.exp Complex.I := by
    simp only [c, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_intCast, Complex.ofReal_mul]
    have hexp : Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ)) = Complex.exp Complex.I := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      (((1 / 2 : ℝ) ^ (n + 1).natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ)) *
          ((((1 / 2 : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ)))
          = ((((1 / 2 : ℝ) ^ (n + 1).natAbs : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ n.natAbs : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ)) *
                Complex.exp (-Complex.I * (n : ℂ))) := by ring
      _ = ((((1 / 2 : ℝ) ^ (n + 1).natAbs : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ n.natAbs : ℝ) : ℂ)) *
            Complex.exp Complex.I := by rw [hexp]
  have hprod2 : c n * star (c (n + 1)) = star (c (n + 1) * star (c n)) := by
    simp [mul_comm]
  rw [hprod2, hprod]
  intro heq
  have him := congrArg Complex.im heq
  have him_exp : (Complex.exp Complex.I).im = Real.sin 1 := by
    simpa using Complex.exp_ofReal_mul_I_im 1
  simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, him_exp] at him
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1).natAbs * (1 / 2 : ℝ) ^ n.natAbs :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl
  have hprod_pos :
      0 < (1 / 2 : ℝ) ^ (n + 1).natAbs * (1 / 2 : ℝ) ^ n.natAbs * Real.sin 1 :=
    mul_pos hpos hsin
  linarith

end Papers.arxiv_2507_22468

end
