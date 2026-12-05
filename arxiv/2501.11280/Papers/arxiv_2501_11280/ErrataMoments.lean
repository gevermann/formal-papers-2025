module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11280.Defs
public import Papers.arxiv_2501_11280.Regularizers

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2501_11280.Errata

/-!
# Formal Counterexamples for Prior Moments and Scaling Discrepancies

Formal counterexamples on the canonical carriers of `Defs.lean` and `Regularizers.lean` for the
moment-integrability and `σ_w^2` scaling discrepancies in Yoshida and Watanabe, *Empirical Bayes
Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance Determination*
(`main.tex`):

1. **Lemma 1 (`\label{lemma: p(w) moment}`) and Proposition 5 missing finite-moment hypothesis**:
   The degree-`1` homogeneous regularizer
   `heavyTailHomReg w = ((max (|w_0| |w_1|^3) (|w_1| |w_0|^3)))^(1/4)` on `ℝ²` satisfies
   `IsHomogeneousReg 1 heavyTailHomReg` as well as sign-flip and permutation invariance, yet
   `w ↦ ‖w‖^2 * exp (-heavyTailHomReg w)` is not Lebesgue integrable on `ℝ²`.
2. **Proposition 5 / Eq. (15) `σ_w^2` scaling with `λ`**: For `h = ridgeReg (m := 1)`,
   `priorSecondMoment h 2 = (1/2) • I_1 ≠ 1 • I_1 = priorSecondMoment h 1`, showing that
   `E_{p(w | λ)}[w wᵀ]` is not a `λ`-independent constant matrix `σ_w^2 I_m` unless evaluated at
   `λ = 1`.

## Main declarations

- `Papers.arxiv_2501_11280.heavyTailHomReg`,
  `Papers.arxiv_2501_11280.isHomogeneousReg_heavyTailHomReg`,
  `Papers.arxiv_2501_11280.not_integrable_norm_sq_mul_exp_neg_heavyTailHomReg`: homogeneous
  symmetric regularizer without finite second moment.
- `Papers.arxiv_2501_11280.priorSecondMoment_ridgeReg_two`,
  `Papers.arxiv_2501_11280.proposition5_priorSecondMoment_not_const`: `λ`-dependence of
  `E_{p(w | λ)}[w wᵀ]`.

## Source correspondence (`main.tex`)

- Lemma 1 (`\label{lemma: p(w) moment}`, lines 424–444) and Proposition 5
  (`\label{prop: Z asymptotic expansion}`, lines 394–415, Eq. (15)):
  `isHomogeneousReg_heavyTailHomReg`, `not_integrable_norm_sq_mul_exp_neg_heavyTailHomReg`,
  `proposition5_priorSecondMoment_not_const`.

## Formalization notes

See items 3 and 4 in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Counterexample 4: Lemma 1 & Proposition 5 missing finite-moment hypothesis -/

/-- Degree-`1` homogeneous regularizer `h(w) = (max (|w_0| |w_1|^3) (|w_1| |w_0|^3))^(1/4)` on
`EuclideanSpace ℝ (Fin 2)`: `IsHomogeneousReg 1`, sign-flip invariant, and permutation invariant,
but lacking a finite second moment. -/
def heavyTailHomReg (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (Real.sqrt (max (|w.ofLp 0| * |w.ofLp 1| ^ 3) (|w.ofLp 1| * |w.ofLp 0| ^ 3)))

/-- Unfolding formula for `heavyTailHomReg`. -/
theorem heavyTailHomReg_def (w : EuclideanSpace ℝ (Fin 2)) :
    heavyTailHomReg w =
      Real.sqrt (Real.sqrt (max (|w.ofLp 0| * |w.ofLp 1| ^ 3) (|w.ofLp 1| * |w.ofLp 0| ^ 3))) := by
  rw [heavyTailHomReg]

/-- Nonnegativity of `heavyTailHomReg`. -/
theorem heavyTailHomReg_nonneg (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ heavyTailHomReg w :=
  Real.sqrt_nonneg _

/-- `heavyTailHomReg` is invariant under elementwise sign flips (`signFlip`). -/
theorem heavyTailHomReg_signFlip (s : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    heavyTailHomReg (signFlip s w) = heavyTailHomReg w := by
  simp only [heavyTailHomReg_def, signFlip_apply, abs_mul]
  have h0 : |if s 0 then (1 : ℝ) else -1| = 1 := by cases s 0 <;> simp
  have h1 : |if s 1 then (1 : ℝ) else -1| = 1 := by cases s 1 <;> simp
  rw [h0, h1, one_mul, one_mul]

/-- `heavyTailHomReg` is invariant under coordinate permutations (`permVec`). -/
theorem heavyTailHomReg_permVec (π : Equiv.Perm (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    heavyTailHomReg (permVec π w) = heavyTailHomReg w := by
  simp only [heavyTailHomReg_def, permVec_apply]
  obtain ⟨a, ha⟩ : ∃ a, π.symm 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, π.symm 1 = b := ⟨_, rfl⟩
  rw [ha, hb]
  fin_cases a <;> fin_cases b
  · exact absurd (π.symm.injective (ha.trans hb.symm)) (by decide)
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [max_comm]
  · exact absurd (π.symm.injective (ha.trans hb.symm)) (by decide)

private noncomputable def heavyTailPlanar (x y : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (max (|x| * |y| ^ 3) (|y| * |x| ^ 3)))

private lemma integrable_and_integral_planar_small {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) volume ∧
      (∫ y : ℝ, Real.exp (-heavyTailPlanar x y)) ≤ 26 * |x| ^ (-(1 / 3 : ℝ)) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  set R : ℝ := |x| ^ (-(1 / 3 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hx_pos _
  have hR_sq_inv : R⁻¹ ^ 2 = |x| ^ (2 / 3 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_neg hx_pos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    congr 1
    norm_num
  have hR_mul : |x|⁻¹ * R⁻¹ ^ 2 = R := by
    rw [hR_sq_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
    dsimp only [R]
    congr 1
    norm_num
  let f1 : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ))
  let f2 : ℝ → ℝ := (Ioi R).indicator (fun t ↦ 24 / (|x| * t ^ 3))
  let f3 : ℝ → ℝ := (Iio (-R)).indicator (fun t ↦ 24 / (|x| * (-t) ^ 3))
  have h1 : Integrable f1 volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hp : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 : ℝ))) (Ioi R) volume :=
    (integrableOn_Ioi_rpow_iff hR_pos).mpr (by norm_num)
  have hp' : IntegrableOn (fun t : ℝ ↦ 24 / (|x| * t ^ 3)) (Ioi R) volume := by
    refine IntegrableOn.congr_fun (hp.const_mul (24 / |x|)) (fun t ht ↦ ?_)
      measurableSet_Ioi
    have ht_pos : 0 < t := hR_pos.trans (mem_Ioi.mp ht)
    have ht3 : (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le]
      norm_num
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ht3]
    ring
  have h2 : Integrable f2 volume := IntegrableOn.integrable_indicator hp' measurableSet_Ioi
  have h3 : Integrable f3 volume := by
    refine h2.comp_neg.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f2, f3, Function.comp_apply]
    simp only [Set.indicator_apply, mem_Ioi, mem_Iio, lt_neg]
  have hsum_int : Integrable ((f1 + f2) + f3) volume := (h1.add h2).add h3
  have hle_pt : ∀ y : ℝ, Real.exp (-heavyTailPlanar x y) ≤ ((f1 + f2) + f3) y := by
    intro y
    dsimp only [Pi.add_apply, f1, f2, f3]
    rcases le_or_gt |y| R with hle | hgt
    · rw [Set.indicator_of_mem (abs_le.mp hle)]
      have hexp1 : Real.exp (-heavyTailPlanar x y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
      have hnn2 : 0 ≤ (Ioi R).indicator (fun t ↦ 24 / (|x| * t ^ 3)) y :=
        (Set.indicator_nonneg fun t ht ↦
          div_nonneg (by norm_num)
            (mul_nonneg (abs_nonneg _) (pow_nonneg (hR_pos.trans (mem_Ioi.mp ht)).le 3))) y
      have hnn3 : 0 ≤ (Iio (-R)).indicator (fun t ↦ 24 / (|x| * (-t) ^ 3)) y :=
        (Set.indicator_nonneg fun t ht ↦
          div_nonneg (by norm_num)
            (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [mem_Iio.mp ht, hR_pos]) 3))) y
      linarith
    · have hy_pos : 0 < |y| := hR_pos.trans hgt
      set r : ℝ := heavyTailPlanar x y
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr4_pos : 0 < |x| * |y| ^ 3 := by positivity
      have hr4 : |x| * |y| ^ 3 ≤ r ^ 4 := by
        have hsq1 : r ^ 2 = Real.sqrt (max (|x| * |y| ^ 3) (|y| * |x| ^ 3)) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        have hsq2 : r ^ 4 = max (|x| * |y| ^ 3) (|y| * |x| ^ 3) := by
          calc
            r ^ 4 = (r ^ 2) ^ 2 := by ring
            _ = max (|x| * |y| ^ 3) (|y| * |x| ^ 3) := by
                rw [hsq1, Real.sq_sqrt (le_max_of_le_left hr4_pos.le)]
        rw [hsq2]
        exact le_max_left _ _
      have hr_pos : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := le_antisymm (not_lt.mp hr0) hr_nn
        rw [hr_eq, zero_pow (by norm_num)] at hr4
        linarith
      have hpow := Real.pow_div_factorial_le_exp r hr_nn 4
      have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
      rw [hfac] at hpow
      have hexp_le : Real.exp (-r) ≤ 24 / (|x| * |y| ^ 3) := by
        have h1' : Real.exp (-r) ≤ 24 / r ^ 4 := by
          calc
            Real.exp (-r) = (Real.exp r)⁻¹ := Real.exp_neg r
            _ ≤ (r ^ 4 / 24)⁻¹ := inv_anti₀ (div_pos (pow_pos hr_pos 4) (by norm_num)) hpow
            _ = 24 / r ^ 4 := inv_div _ _
        exact h1'.trans (div_le_div_of_nonneg_left (by norm_num) hr4_pos hr4)
      rcases lt_or_ge y 0 with hy_neg | hy_nonneg
      · have hy_lt : y < -R := by rw [abs_of_neg hy_neg] at hgt; linarith
        have hmem : y ∈ Iio (-R) := hy_lt
        have hnot1 : y ∉ Icc (-R) R := fun h ↦ by linarith [h.1]
        have hnot2 : y ∉ Ioi R := fun h ↦ by linarith [mem_Ioi.mp h, hR_pos]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot2, zero_add, zero_add]
        rwa [abs_of_neg hy_neg] at hexp_le
      · have hy_gt : R < y := by rw [abs_of_nonneg hy_nonneg] at hgt; exact hgt
        have hmem : y ∈ Ioi R := hy_gt
        have hnot1 : y ∉ Icc (-R) R := fun h ↦ by linarith [h.2]
        have hnot3 : y ∉ Iio (-R) := fun h ↦ by linarith [mem_Iio.mp h, hR_pos]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot3, zero_add, add_zero]
        rwa [abs_of_nonneg hy_nonneg] at hexp_le
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) volume := by
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) := by
      dsimp only [heavyTailPlanar]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) volume := by
    refine hsum_int.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle_pt y
  refine ⟨hint_exp, ?_⟩
  have hint_mono := MeasureTheory.integral_mono hint_exp hsum_int hle_pt
  have h_split : (∫ y : ℝ, ((f1 + f2) + f3) y) =
      (∫ y : ℝ, f1 y) + (∫ y : ℝ, f2 y) + (∫ y : ℝ, f3 y) :=
    (MeasureTheory.integral_add (h1.add h2) h3).trans
      (congrArg (· + ∫ y : ℝ, f3 y) (MeasureTheory.integral_add h1 h2))
  rw [h_split] at hint_mono
  dsimp only [f1, f2, f3] at hint_mono
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.integral_indicator measurableSet_Iio] at hint_mono
  have hint1 : (∫ _ in Icc (-R) R, (1 : ℝ)) = 2 * R := by
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hint_rpow := integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR_pos
  have hint2 : (∫ t in Ioi R, 24 / (|x| * t ^ 3)) = 12 * R := by
    have heq : (∫ t in Ioi R, 24 / (|x| * t ^ 3)) =
        (24 / |x|) * ∫ t in Ioi R, t ^ (-3 : ℝ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := hR_pos.trans (mem_Ioi.mp ht)
      have ht3 : (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_neg ht_pos.le]
        norm_num
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ht3]
      ring
    rw [heq, hint_rpow]
    calc
      (24 / |x|) * (-R ^ (-3 + 1 : ℝ) / (-3 + 1 : ℝ))
          = 12 * (|x|⁻¹ * R⁻¹ ^ 2) := by
            have hnum : (-3 : ℝ) + 1 = -2 := by norm_num
            rw [hnum, Real.rpow_neg hR_pos.le, Real.rpow_two]
            ring
      _ = 12 * R := by rw [hR_mul]
  have hint3 : (∫ t in Iio (-R), 24 / (|x| * (-t) ^ 3)) = 12 * R := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have heq : (fun t : ℝ ↦ (Iio (-R)).indicator (fun u ↦ 24 / (|x| * (-u) ^ 3)) (-t)) =
        (Ioi R).indicator (fun u ↦ 24 / (|x| * u ^ 3)) := by
      ext t
      simp [Set.indicator_apply, mem_Iio, mem_Ioi, neg_lt_neg_iff]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi, hint2]
  linarith [hint1, hint2, hint3]

private lemma integrable_and_integral_planar_large {x : ℝ} (hx : 1 < |x|) :
    Integrable (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) volume ∧
      (∫ y : ℝ, Real.exp (-heavyTailPlanar x y)) ≤ 80642 * |x|⁻¹ ^ 3 := by
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  set R : ℝ := |x|⁻¹ ^ 3
  have hR_pos : 0 < R := by positivity
  let f1 : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ))
  let f2 : ℝ → ℝ := (Ioi R).indicator (fun t ↦ 40320 / (|x| ^ 6 * t ^ 2))
  let f3 : ℝ → ℝ := (Iio (-R)).indicator (fun t ↦ 40320 / (|x| ^ 6 * (-t) ^ 2))
  have h1 : Integrable f1 volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hp : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ))) (Ioi R) volume :=
    (integrableOn_Ioi_rpow_iff hR_pos).mpr (by norm_num)
  have hp' : IntegrableOn (fun t : ℝ ↦ 40320 / (|x| ^ 6 * t ^ 2)) (Ioi R) volume := by
    refine IntegrableOn.congr_fun (hp.const_mul (40320 / |x| ^ 6)) (fun t ht ↦ ?_)
      measurableSet_Ioi
    have ht_pos : 0 < t := hR_pos.trans (mem_Ioi.mp ht)
    have ht2 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht_pos.le]
      norm_num
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ht2]
    ring
  have h2 : Integrable f2 volume := IntegrableOn.integrable_indicator hp' measurableSet_Ioi
  have h3 : Integrable f3 volume := by
    refine h2.comp_neg.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f2, f3, Function.comp_apply]
    simp only [Set.indicator_apply, mem_Ioi, mem_Iio, lt_neg]
  have hsum_int : Integrable ((f1 + f2) + f3) volume := (h1.add h2).add h3
  have hle_pt : ∀ y : ℝ, Real.exp (-heavyTailPlanar x y) ≤ ((f1 + f2) + f3) y := by
    intro y
    dsimp only [Pi.add_apply, f1, f2, f3]
    rcases le_or_gt |y| R with hle | hgt
    · rw [Set.indicator_of_mem (abs_le.mp hle)]
      have hexp1 : Real.exp (-heavyTailPlanar x y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
      have hnn2 : 0 ≤ (Ioi R).indicator (fun t ↦ 40320 / (|x| ^ 6 * t ^ 2)) y :=
        (Set.indicator_nonneg fun t ht ↦
          div_nonneg (by norm_num)
            (mul_nonneg (by positivity) (pow_nonneg (hR_pos.trans (mem_Ioi.mp ht)).le 2))) y
      have hnn3 : 0 ≤ (Iio (-R)).indicator (fun t ↦ 40320 / (|x| ^ 6 * (-t) ^ 2)) y :=
        (Set.indicator_nonneg fun t ht ↦
          div_nonneg (by norm_num)
            (mul_nonneg (by positivity) (pow_nonneg (by linarith [mem_Iio.mp ht, hR_pos]) 2))) y
      linarith
    · have hy_pos : 0 < |y| := hR_pos.trans hgt
      set r : ℝ := heavyTailPlanar x y
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr4_pos : 0 < |y| * |x| ^ 3 := by positivity
      have hr4 : |y| * |x| ^ 3 ≤ r ^ 4 := by
        have hsq1 : r ^ 2 = Real.sqrt (max (|x| * |y| ^ 3) (|y| * |x| ^ 3)) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        have hsq2 : r ^ 4 = max (|x| * |y| ^ 3) (|y| * |x| ^ 3) := by
          calc
            r ^ 4 = (r ^ 2) ^ 2 := by ring
            _ = max (|x| * |y| ^ 3) (|y| * |x| ^ 3) := by
                rw [hsq1, Real.sq_sqrt (le_max_of_le_right hr4_pos.le)]
        rw [hsq2]
        exact le_max_right _ _
      have hr8 : |x| ^ 6 * |y| ^ 2 ≤ r ^ 8 := by
        calc
          |x| ^ 6 * |y| ^ 2 = (|y| * |x| ^ 3) ^ 2 := by ring
          _ ≤ (r ^ 4) ^ 2 := pow_le_pow_left₀ hr4_pos.le hr4 2
          _ = r ^ 8 := by ring
      have hr_pos : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := le_antisymm (not_lt.mp hr0) hr_nn
        rw [hr_eq, zero_pow (by norm_num)] at hr8
        linarith [show 0 < |x| ^ 6 * |y| ^ 2 by positivity]
      have hpow := Real.pow_div_factorial_le_exp r hr_nn 8
      have hfac : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num
      rw [hfac] at hpow
      have hexp_le : Real.exp (-r) ≤ 40320 / (|x| ^ 6 * |y| ^ 2) := by
        have h1' : Real.exp (-r) ≤ 40320 / r ^ 8 := by
          calc
            Real.exp (-r) = (Real.exp r)⁻¹ := Real.exp_neg r
            _ ≤ (r ^ 8 / 40320)⁻¹ := inv_anti₀ (div_pos (pow_pos hr_pos 8) (by norm_num)) hpow
            _ = 40320 / r ^ 8 := inv_div _ _
        exact h1'.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr8)
      rcases lt_or_ge y 0 with hy_neg | hy_nonneg
      · have hy_lt : y < -R := by rw [abs_of_neg hy_neg] at hgt; linarith
        have hmem : y ∈ Iio (-R) := hy_lt
        have hnot1 : y ∉ Icc (-R) R := fun h ↦ by linarith [h.1]
        have hnot2 : y ∉ Ioi R := fun h ↦ by linarith [mem_Ioi.mp h, hR_pos]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot2, zero_add, zero_add]
        rwa [abs_of_neg hy_neg] at hexp_le
      · have hy_gt : R < y := by rw [abs_of_nonneg hy_nonneg] at hgt; exact hgt
        have hmem : y ∈ Ioi R := hy_gt
        have hnot1 : y ∉ Icc (-R) R := fun h ↦ by linarith [h.2]
        have hnot3 : y ∉ Iio (-R) := fun h ↦ by linarith [mem_Iio.mp h, hR_pos]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot3, zero_add, add_zero]
        rwa [abs_of_nonneg hy_nonneg] at hexp_le
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) volume := by
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) := by
      dsimp only [heavyTailPlanar]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-heavyTailPlanar x y)) volume := by
    refine hsum_int.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle_pt y
  refine ⟨hint_exp, ?_⟩
  have hint_mono := MeasureTheory.integral_mono hint_exp hsum_int hle_pt
  have h_split : (∫ y : ℝ, ((f1 + f2) + f3) y) =
      (∫ y : ℝ, f1 y) + (∫ y : ℝ, f2 y) + (∫ y : ℝ, f3 y) :=
    (MeasureTheory.integral_add (h1.add h2) h3).trans
      (congrArg (· + ∫ y : ℝ, f3 y) (MeasureTheory.integral_add h1 h2))
  rw [h_split] at hint_mono
  dsimp only [f1, f2, f3] at hint_mono
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.integral_indicator measurableSet_Iio] at hint_mono
  have hint1 : (∫ _ in Icc (-R) R, (1 : ℝ)) = 2 * R := by
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hint_rpow := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos
  have hint2 : (∫ t in Ioi R, 40320 / (|x| ^ 6 * t ^ 2)) = 40320 * R := by
    have heq : (∫ t in Ioi R, 40320 / (|x| ^ 6 * t ^ 2)) =
        (40320 / |x| ^ 6) * ∫ t in Ioi R, t ^ (-2 : ℝ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := hR_pos.trans (mem_Ioi.mp ht)
      have ht2 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht_pos.le]
        norm_num
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ht2]
      ring
    rw [heq, hint_rpow]
    have hnum : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hnum, Real.rpow_neg_one]
    dsimp only [R]
    field_simp [hx_pos.ne']
  have hint3 : (∫ t in Iio (-R), 40320 / (|x| ^ 6 * (-t) ^ 2)) = 40320 * R := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have heq : (fun t : ℝ ↦ (Iio (-R)).indicator (fun u ↦ 40320 / (|x| ^ 6 * (-u) ^ 2)) (-t)) =
        (Ioi R).indicator (fun u ↦ 40320 / (|x| ^ 6 * u ^ 2)) := by
      ext t
      simp [Set.indicator_apply, mem_Iio, mem_Ioi, neg_lt_neg_iff]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi, hint2]
  linarith [hint1, hint2, hint3]

/-- `heavyTailHomReg` is a homogeneous regularization function of degree `κ = 1`. -/
theorem isHomogeneousReg_heavyTailHomReg : IsHomogeneousReg 1 heavyTailHomReg := by
  rw [isHomogeneousReg_iff, isAbsHomogeneous_iff]
  refine ⟨⟨one_pos, fun a w ↦ ?_⟩, ?_, ?_⟩
  · simp only [heavyTailHomReg_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Real.rpow_one]
    have h4 : 0 ≤ |a| ^ 4 := by positivity
    have ha2 : 0 ≤ |a| ^ 2 := by positivity
    have hmax : max ((|a| * |w.ofLp 0|) * (|a| * |w.ofLp 1|) ^ 3)
        ((|a| * |w.ofLp 1|) * (|a| * |w.ofLp 0|) ^ 3) =
        |a| ^ 4 * max (|w.ofLp 0| * |w.ofLp 1| ^ 3) (|w.ofLp 1| * |w.ofLp 0| ^ 3) := by
      rw [mul_max_of_nonneg _ _ h4]
      congr 1 <;> ring
    rw [hmax, show |a| ^ 4 = (|a| ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq ha2, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (abs_nonneg _)]
  · have hcont : Continuous heavyTailHomReg := by
      have heq : heavyTailHomReg = fun w : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (Real.sqrt (max (|w.ofLp 0| * |w.ofLp 1| ^ 3)
            (|w.ofLp 1| * |w.ofLp 0| ^ 3))) := funext heavyTailHomReg_def
      rw [heq]
      fun_prop
    exact hcont.measurable
  · have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have hprod : Integrable
        (fun p : ℝ × ℝ ↦ Real.exp (-heavyTailPlanar p.1 p.2)) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ Real.exp (-heavyTailPlanar p.1 p.2)) (volume.prod volume) := by
        have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-heavyTailPlanar p.1 p.2)) := by
          dsimp only [heavyTailPlanar]
          fun_prop
        exact hcont.aestronglyMeasurable
      rw [MeasureTheory.integrable_prod_iff hmeas]
      refine ⟨?_, ?_⟩
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
        rcases le_or_gt |x| 1 with hle | hgt
        · exact (integrable_and_integral_planar_small hx).1
        · exact (integrable_and_integral_planar_large hgt).1
      · have hp_small : IntegrableOn (fun t : ℝ ↦ 26 * t ^ (-(1 / 3 : ℝ))) (Ioo 0 1) volume := by
          have hg := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2 / 3)).mono_set
            (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ (mem_Ioo.mp hx).1)
          have hmeas_sm : AEStronglyMeasurable
              (fun t : ℝ ↦ 26 * t ^ (-(1 / 3 : ℝ))) (volume.restrict (Ioo 0 1)) := by
            refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo).const_mul 26
            exact fun t ht ↦ (Real.continuousAt_rpow_const t (-(1 / 3 : ℝ))
              (Or.inl (mem_Ioo.mp ht).1.ne')).continuousWithinAt
          refine (hg.const_mul (26 * Real.exp 1)).mono' hmeas_sm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rcases mem_Ioo.mp ht with ⟨ht0, ht1⟩
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            linarith
          have hexp_eq : (2 : ℝ) / 3 - 1 = -(1 / 3 : ℝ) := by norm_num
          rw [hexp_eq]
          calc
            26 * t ^ (-(1 / 3 : ℝ))
                = 26 * 1 * t ^ (-(1 / 3 : ℝ)) := by ring
            _ ≤ 26 * (Real.exp 1 * Real.exp (-t)) * t ^ (-(1 / 3 : ℝ)) := by gcongr
            _ = 26 * Real.exp 1 * (Real.exp (-t) * t ^ (-(1 / 3 : ℝ))) := by ring
        have ho1 : Integrable
            (fun x : ℝ ↦ (Ioo 0 1).indicator (fun t ↦ 26 * t ^ (-(1 / 3 : ℝ))) x) volume :=
          IntegrableOn.integrable_indicator hp_small measurableSet_Ioo
        have ho2 : Integrable
            (fun x : ℝ ↦ (Ioo (-1) 0).indicator (fun t ↦ 26 * (-t) ^ (-(1 / 3 : ℝ))) x) volume := by
          refine ho1.comp_neg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [Function.comp_apply]
          simp only [Set.indicator_apply, mem_Ioo, neg_pos]
          congr 1
          ext
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        have hp_large : IntegrableOn (fun t : ℝ ↦ 80642 * t⁻¹ ^ 3) (Ioi 1) volume := by
          have hp := (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num : (-3 : ℝ) < -1)
          refine IntegrableOn.congr_fun (hp.const_mul (80642 : ℝ)) (fun t ht ↦ ?_)
            measurableSet_Ioi
          have ht_pos : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
          rw [← Real.rpow_natCast t⁻¹ 3, ← Real.rpow_neg_one, ← Real.rpow_mul ht_pos.le]
          congr 2
          norm_num
        have ho3 : Integrable
            (fun x : ℝ ↦ (Ioi 1).indicator (fun t ↦ 80642 * t⁻¹ ^ 3) x) volume :=
          IntegrableOn.integrable_indicator hp_large measurableSet_Ioi
        have ho4 : Integrable
            (fun x : ℝ ↦ (Iio (-1)).indicator (fun t ↦ 80642 * (-t)⁻¹ ^ 3) x) volume := by
          refine ho3.comp_neg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [Function.comp_apply]
          simp only [Set.indicator_apply, mem_Ioi, mem_Iio, lt_neg]
        have hmeas_outer : AEStronglyMeasurable
            (fun x : ℝ ↦ ∫ y : ℝ, ‖Real.exp (-heavyTailPlanar x y)‖) volume := by
          simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hmeas.integral_prod_right'
        refine (((ho1.add ho2).add ho3).add ho4).mono' hmeas_outer ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ))] with x hx0 hx1 hxm1
        simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hnn_int : 0 ≤ ∫ y : ℝ, Real.exp (-heavyTailPlanar x y) :=
          MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
        rw [Real.norm_of_nonneg hnn_int]
        dsimp only [Pi.add_apply]
        rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
        · rcases lt_trichotomy x (-1) with hx_lt | rfl | hx_gt
          · have hmem : x ∈ Iio (-1) := hx_lt
            have hn1 : x ∉ Ioo 0 1 := fun h ↦ by linarith [h.1]
            have hn2 : x ∉ Ioo (-1) 0 := fun h ↦ by linarith [h.1]
            have hn3 : x ∉ Ioi 1 := fun h ↦ by linarith [mem_Ioi.mp h]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hn1,
              Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3,
              zero_add, zero_add, zero_add]
            have hle := (integrable_and_integral_planar_large
              (by rw [abs_of_neg hx_neg]; linarith : 1 < |x|)).2
            rwa [abs_of_neg hx_neg] at hle
          · exact (hxm1 rfl).elim
          · have hmem : x ∈ Ioo (-1) 0 := ⟨hx_gt, hx_neg⟩
            have hn1 : x ∉ Ioo 0 1 := fun h ↦ by linarith [h.1]
            have hn3 : x ∉ Ioi 1 := fun h ↦ by linarith [mem_Ioi.mp h]
            have hn4 : x ∉ Iio (-1) := fun h ↦ by linarith [mem_Iio.mp h]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hn1,
              Set.indicator_of_notMem hn3, Set.indicator_of_notMem hn4,
              zero_add, add_zero, add_zero]
            have hle := (integrable_and_integral_planar_small hx0).2
            rwa [abs_of_neg hx_neg] at hle
        · exact (hx0 rfl).elim
        · rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
          · have hmem : x ∈ Ioo 0 1 := ⟨hx_pos, hx_lt⟩
            have hn2 : x ∉ Ioo (-1) 0 := fun h ↦ by linarith [h.2]
            have hn3 : x ∉ Ioi 1 := fun h ↦ by linarith [mem_Ioi.mp h]
            have hn4 : x ∉ Iio (-1) := fun h ↦ by linarith [mem_Iio.mp h]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hn2,
              Set.indicator_of_notMem hn3, Set.indicator_of_notMem hn4,
              add_zero, add_zero, add_zero]
            have hle := (integrable_and_integral_planar_small hx0).2
            rwa [abs_of_pos hx_pos] at hle
          · exact (hx1 rfl).elim
          · have hmem : x ∈ Ioi 1 := hx_gt
            have hn1 : x ∉ Ioo 0 1 := fun h ↦ by linarith [h.2]
            have hn2 : x ∉ Ioo (-1) 0 := fun h ↦ by linarith [h.2]
            have hn4 : x ∉ Iio (-1) := fun h ↦ by linarith [mem_Iio.mp h]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hn1,
              Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn4,
              zero_add, zero_add, add_zero]
            have hle := (integrable_and_integral_planar_large
              (by rw [abs_of_pos hx_pos]; exact hx_gt)).2
            rwa [abs_of_pos hx_pos] at hle
    have harrow := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hprod2 := (harrow.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow).measurableEmbedding).mpr hprod
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-heavyTailHomReg w)) ∘
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) =
        (fun p : ℝ × ℝ ↦ Real.exp (-heavyTailPlanar p.1 p.2)) ∘
          (MeasurableEquiv.finTwoArrow) := by
      ext z
      simp [heavyTailHomReg_def, heavyTailPlanar]
    exact (hmp.symm.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mp (heq ▸ hprod2)

/-- **Counterexample 4 (Lemma 1 & Proposition 5 missing finite-moment hypothesis)**:
`heavyTailHomReg` satisfies `IsHomogeneousReg 1` as well as elementwise sign-flip and coordinate
permutation invariance, yet `w ↦ ‖w‖^2 * exp (-heavyTailHomReg w)` is NOT Lebesgue integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_integrable_norm_sq_mul_exp_neg_heavyTailHomReg :
    ¬ Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2 * Real.exp (-heavyTailHomReg w))
      volume := by
  intro hint
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have h1 := (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mpr hint
  have harrow := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 := (harrow.integrable_comp_emb
    (MeasurableEquiv.finTwoArrow.symm).measurableEmbedding).mpr h1
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2) * Real.exp (-heavyTailPlanar p.1 p.2)
  have hF_int : Integrable F (volume.prod volume) := by
    refine h2.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.symm_symm,
      MeasurableEquiv.finTwoArrow_symm_apply, heavyTailHomReg_def, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, MeasurableEquiv.coe_toLp, Fin.cons_zero, Fin.cons_one, Real.norm_eq_abs,
      sq_abs]
    rfl
  have hae_inner : ∀ᵐ y ∂volume, Integrable (fun x : ℝ ↦ F (x, y)) volume :=
    (MeasureTheory.integrable_prod_iff' hF_int.aestronglyMeasurable).mp hF_int |>.1
  have houter : Integrable (fun y : ℝ ↦ ∫ x : ℝ, F (x, y)) volume := hF_int.integral_prod_right
  have houter_Ioi : IntegrableOn (fun y : ℝ ↦ ∫ x : ℝ, F (x, y)) (Ioi (1 : ℝ)) volume :=
    houter.integrableOn
  have hinv_scaled : IntegrableOn (fun y : ℝ ↦ Real.exp (-1) * y⁻¹) (Ioi (1 : ℝ)) volume := by
    refine houter_Ioi.mono' (AEStronglyMeasurable.const_mul
      ((continuousOn_inv₀.mono fun _ hy ↦
        (zero_lt_one.trans (mem_Ioi.mp hy)).ne').aestronglyMeasurable measurableSet_Ioi) _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae hae_inner] with y hy hinner_int
    have hy1 : 1 < y := mem_Ioi.mp hy
    have hy_pos : 0 < y := zero_lt_one.trans hy1
    set δ : ℝ := y⁻¹ ^ 3
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := by
      dsimp only [δ]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hy1) (by norm_num)
    have hF_nn : ∀ x : ℝ, 0 ≤ F (x, y) := fun x ↦ by dsimp only [F]; positivity
    have h_le_all : (∫ x in Ioo 0 δ, F (x, y)) ≤ ∫ x : ℝ, F (x, y) :=
      MeasureTheory.setIntegral_le_integral hinner_int (Filter.Eventually.of_forall hF_nn)
    have h_low_pt : ∀ x ∈ Ioo (0 : ℝ) δ, y ^ 2 * Real.exp (-1) ≤ F (x, y) := by
      intro x hx
      rcases mem_Ioo.mp hx with ⟨hx_pos, hx_lt⟩
      have h1 : |x| * |y| ^ 3 ≤ 1 := by
        rw [abs_of_pos hx_pos, abs_of_pos hy_pos]
        calc
          x * y ^ 3 ≤ δ * y ^ 3 := mul_le_mul_of_nonneg_right hx_lt.le (by positivity)
          _ = 1 := by
              dsimp only [δ]
              field_simp [hy_pos.ne']
      have h2 : |y| * |x| ^ 3 ≤ 1 := by
        rw [abs_of_pos hx_pos, abs_of_pos hy_pos]
        have hx3 : x ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ hx_pos.le hx_lt.le 3
        have hδ3 : y * δ ^ 3 ≤ 1 := by
          dsimp only [δ]
          have heq : y * (y⁻¹ ^ 3) ^ 3 = y⁻¹ ^ 8 := by
            field_simp [hy_pos.ne']
          rw [heq]
          exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hy1.le)
        exact (mul_le_mul_of_nonneg_left hx3 hy_pos.le).trans hδ3
      have hplan_le : heavyTailPlanar x y ≤ 1 := by
        dsimp only [heavyTailPlanar]
        have hmax_le : max (|x| * |y| ^ 3) (|y| * |x| ^ 3) ≤ 1 := max_le h1 h2
        have hsq1 : Real.sqrt (max (|x| * |y| ^ 3) (|y| * |x| ^ 3)) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt hmax_le
        simpa using Real.sqrt_le_sqrt hsq1
      dsimp only [F]
      have hsq_le : y ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x]
      exact mul_le_mul hsq_le (Real.exp_le_exp.mpr (neg_le_neg hplan_le))
        (Real.exp_pos _).le (by positivity)
    have h_low_int : (∫ _ in Ioo (0 : ℝ) δ, y ^ 2 * Real.exp (-1)) ≤
        ∫ x in Ioo (0 : ℝ) δ, F (x, y) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hinner_int.integrableOn) measurableSet_Ioo h_low_pt
    have h_const_val : (∫ _ in Ioo (0 : ℝ) δ, y ^ 2 * Real.exp (-1)) = Real.exp (-1) * y⁻¹ := by
      rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hδ_pos.le]
      dsimp only [δ]
      field_simp [hy_pos.ne']
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [h_const_val, h_low_int, h_le_all]
  have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioi (1 : ℝ)) volume := by
    have heq : (fun y : ℝ ↦ y⁻¹) = fun y : ℝ ↦ (Real.exp (-1))⁻¹ * (Real.exp (-1) * y⁻¹) := by
      ext y
      field_simp [(Real.exp_pos (-1)).ne']
    rw [heq]
    exact hinv_scaled.const_mul _
  set M : ℝ := ∫ y in Ioi (1 : ℝ), y⁻¹
  set b : ℝ := max 2 (Real.exp (M + 1))
  have hb2 : 2 ≤ b := le_max_left _ _
  have hb1 : 1 < b := by linarith
  have hlog_ge : M + 1 ≤ Real.log b :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hb1)).mpr (le_max_right _ _)
  have hIoc_le : (∫ y in Ioc (1 : ℝ) b, y⁻¹) ≤ M := by
    refine setIntegral_mono_set hinv
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        inv_nonneg.mpr (zero_lt_one.trans hy).le)
      Ioc_subset_Ioi_self.eventuallySubset
  have hIoc_eq : (∫ y in Ioc (1 : ℝ) b, y⁻¹) = Real.log b := by
    rw [← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ b),
      integral_inv_of_pos zero_lt_one (by linarith : (0 : ℝ) < b), div_one]
  linarith

/-! ### Counterexample 5: Proposition 5 / Eq. (15) `σ_w^2` scaling with `λ` -/

/-- For `h = ridgeReg (m := 1)` at `λ = 2`, `priorSecondMoment h 2 = (1 / 2 : ℝ) • I_1`. -/
theorem priorSecondMoment_ridgeReg_two :
    priorSecondMoment (ridgeReg (m := 1)) 2 = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [priorSecondMoment_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    priorDensity_def, priorNormConst_eq_rpow_mul (isHomogeneousReg_ridgeReg 1)
      (by norm_num : (0 : ℝ) < 2), priorNormConst_ridgeReg_one, Nat.cast_one]
  set c : ℝ := Real.sqrt 2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hvol := Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (fun w : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-2 * ridgeReg w) / ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2)) *
        (w.ofLp 0 * w.ofLp 0)) hc_pos.le
  rw [finrank_euclideanSpace_fin, pow_one, smul_eq_mul] at hvol
  have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-2 * ridgeReg (c⁻¹ • u)) /
        ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2)) *
        ((c⁻¹ • u).ofLp 0 * (c⁻¹ • u).ofLp 0)) =
      fun u : EuclideanSpace ℝ (Fin 1) ↦
        c⁻¹ * (priorDensity (ridgeReg (m := 1)) 1 u * (u.ofLp 0 * u.ofLp 0)) := by
    ext u
    have hsmul : ridgeReg (c⁻¹ • u) = (1 / 2 : ℝ) * ridgeReg u := by
      rw [(isHomogeneousReg_ridgeReg 1).hom.map_smul, abs_of_pos (inv_pos.mpr hc_pos),
        Real.inv_rpow hc_pos.le, Real.rpow_two, hc_sq]
      ring
    have h2rpow : (2 : ℝ) ^ (-(1 : ℝ) / 2) = c⁻¹ := by
      dsimp only [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
      congr 1
      ring
    have hexp_eq : -2 * ((1 / 2 : ℝ) * ridgeReg u) = -1 * ridgeReg u := by ring
    rw [hsmul, hexp_eq, h2rpow, priorDensity_def, priorNormConst_ridgeReg_one, Nat.cast_one]
    simp only [PiLp.smul_apply, smul_eq_mul, neg_one_mul]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hpi_ne : (2 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hc_ne, hpi_ne]
  rw [heq, MeasureTheory.integral_const_mul] at hvol
  have h1 : (∫ u : EuclideanSpace ℝ (Fin 1),
      priorDensity (ridgeReg (m := 1)) 1 u * (u.ofLp 0 * u.ofLp 0)) = 1 := by
    have hmat := congr_fun (congr_fun priorSecondMoment_ridgeReg_one 0) 0
    simpa [priorSecondMoment_apply] using hmat
  rw [h1, mul_one] at hvol
  have hvol' : c *
      (∫ w : EuclideanSpace ℝ (Fin 1),
        Real.exp (-2 * ridgeReg w) / ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2)) *
          (w.ofLp 0 * w.ofLp 0)) = c⁻¹ := hvol.symm
  have hc_ne : c ≠ 0 := hc_pos.ne'
  calc
    (∫ w : EuclideanSpace ℝ (Fin 1),
        Real.exp (-2 * ridgeReg w) / ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2)) *
          (w.ofLp 0 * w.ofLp 0))
        = c⁻¹ * (c * ∫ w : EuclideanSpace ℝ (Fin 1),
            Real.exp (-2 * ridgeReg w) /
              ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2)) *
              (w.ofLp 0 * w.ofLp 0)) := by field_simp [hc_ne]
    _ = c⁻¹ * c⁻¹ := by rw [hvol']
    _ = 1 / 2 := by rw [← mul_inv, ← sq, hc_sq]; norm_num

/-- **Counterexample 5 (Proposition 5 / Eq. (15) `σ_w^2` scaling)**: `priorSecondMoment` depends
nontrivially on `λ` (`priorSecondMoment (ridgeReg (m := 1)) 2 ≠
priorSecondMoment (ridgeReg (m := 1)) 1`). -/
theorem proposition5_priorSecondMoment_not_const :
    priorSecondMoment (ridgeReg (m := 1)) 2 ≠ priorSecondMoment (ridgeReg (m := 1)) 1 := by
  rw [priorSecondMoment_ridgeReg_two, priorSecondMoment_ridgeReg_one]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00


end Papers.arxiv_2501_11280

end
