module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21286.Foundations
public import PaperLib.Statistics.Survival.LikelihoodRatio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Copula Families C: Rodriguez–Lallena–Úbeda Flores and Linear Spearman

This module formalizes Sections 3.10 and 3.11 of `arXiv:2503.21286` (compiled `main.tex` lines
522–566 and Table 1 entries for `C_{11}` and Linear Spearman):

- **Section 3.10 (`C_{11}`, Extended Rodriguez–Lallena–Úbeda Flores)**: genuine `d`-copula
  `rodriguezLallenaCopula` (`d ≥ 2`, `α ∈ [-1, 1]`, `a_i, b_i ≥ 1`), specialization to `fgm`
  at `a = b = 1` (`rodriguezLallenaCopula_one_one`), closed-form survival copula
  `survival_rodriguezLallenaCopula`, piecewise monotonicity and antitonicity of
  `parallelCopulaRatio` and `seriesSurvivalCopulaRatio` (including parity-dependent signs for
  `d` even vs. odd), and a non-monotonicity witness on `expMeasure 1`.
- **Section 3.11 (Linear Spearman, Theorem 3.15 & Theorem 3.16)**: genuine bivariate
  `linearSpearmanCopula` (`θ ∈ [-1, 1]`) realized as a convex mixture of `Copula.frechetUpper`,
  `Copula.indep`, and `Copula.frechetLower`, matching all four piecewise branches, boundary
  identifications (`θ = 0`, `1`, `-1`), radial symmetry (`survival_linearSpearmanCopula`),
  parallel RHR/ST ordering (`θ ∈ [0, 1]`, Theorem 3.15), proportional RHR on `{u₁ + u₂ ≤ 1}`
  and global RHR/ST ordering (`θ ∈ [-1, 0]`, Theorem 3.15), repaired likelihood-ratio ordering
  `theorem_3_12_repaired_identical_lr` (Theorem 3.16) on identical smooth marginals, and
  disproofs of unguarded Theorem 3.16 (`Exp(1)` vs `Exp(2)` at `θ = 1/2`), the Section 3.11 MRL
  claim (`Exp(1)` vs `Exp(10)` at `θ = 1`), and the branch-range overlap when `θ > 0` in
  equation `(linear)`.

## Main declarations

- `Papers.«arxiv-2503.21286».rodriguezLallenaFun`,
  `Papers.«arxiv-2503.21286».rodriguezLallenaCopula`,
  `Papers.«arxiv-2503.21286».rodriguezLallenaCopula_one_one`,
  `Papers.«arxiv-2503.21286».survival_rodriguezLallenaCopula`,
  `Papers.«arxiv-2503.21286».theorem_3_10_parallel_piecewise`,
  `Papers.«arxiv-2503.21286».theorem_3_10_series_piecewise_even`,
  `Papers.«arxiv-2503.21286».theorem_3_10_series_piecewise_odd`,
  `Papers.«arxiv-2503.21286».theorem_3_10_nonmonotonic_witness`.
- `Papers.«arxiv-2503.21286».linearSpearmanCopula`,
  `Papers.«arxiv-2503.21286».linearSpearmanCopula_zero`,
  `Papers.«arxiv-2503.21286».linearSpearmanCopula_one`,
  `Papers.«arxiv-2503.21286».linearSpearmanCopula_neg_one`,
  `Papers.«arxiv-2503.21286».survival_linearSpearmanCopula`,
  `Papers.«arxiv-2503.21286».theorem_3_11_i_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_11_ii_nonpos_prhr`,
  `Papers.«arxiv-2503.21286».theorem_3_11_iii_nonpos`,
  `Papers.«arxiv-2503.21286».theorem_3_12_repaired_identical_lr`,
  `Papers.«arxiv-2503.21286».not_theorem_3_12_exp_one_two`,
  `Papers.«arxiv-2503.21286».not_mrlOrderLe_linearSpearman_exp_one_ten`,
  `Papers.«arxiv-2503.21286».linearSpearman_pos_branch_inconsistent`.

## Source correspondence

- Section 3.10 (Theorems 3.13–3.14, `main.tex` lines 522–528, Table 1 lines 622–623):
  `rodriguezLallenaCopula`–`theorem_3_10_nonmonotonic_witness`.
- Section 3.11 (Theorems 3.15–3.16, `\label{linear}`, lines 529–566, Table 1 lines 624–626):
  `linearSpearmanCopula`–`linearSpearman_pos_branch_inconsistent`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

/-! ### 0. Shared Hyperrectangle Volume, Exponential, and Density Helpers -/

section SharedHelpers

private lemma hyperrectVol_add {d : ℕ} (f g : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ f u + g u) a b = hyperrectVol f a b + hyperrectVol g a b := by
  simp only [hyperrectVol_def, mul_add, Finset.sum_add_distrib]

private lemma hyperrectVol_smul {d : ℕ} (c : ℝ) (f : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ c * f u) a b = c * hyperrectVol f a b := by
  simp only [hyperrectVol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by ring

private lemma hyperrectVol_prod {d : ℕ} (g : Fin d → unitInterval → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ ∏ i : Fin d, g i (u i)) a b =
      ∏ i : Fin d, (g i (b i) - g i (a i)) := by
  rw [hyperrectVol_def]
  have hterm : ∀ S : Finset (Fin d),
      (-1 : ℝ) ^ S.card * (∏ i : Fin d, g i (boxVertex a b S i)) =
        (∏ i ∈ S, -g i (a i)) * (∏ i ∈ Finset.univ \ S, g i (b i)) := fun S ↦ by
    have hsplit : ∏ i : Fin d, g i (boxVertex a b S i) =
        (∏ i ∈ S, g i (a i)) * (∏ i ∈ Finset.univ \ S, g i (b i)) := by
      have hite : ∏ i : Fin d, g i (boxVertex a b S i) =
          ∏ i : Fin d, if i ∈ S then g i (a i) else g i (b i) :=
        Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi]
      rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1; exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hsplit, ← mul_assoc, Finset.prod_neg, mul_comm ((-1 : ℝ) ^ S.card)]
  simp_rw [hterm]
  rw [show (∏ i : Fin d, (g i (b i) - g i (a i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin d)), (-g i (a i) + g i (b i)) from
    Finset.prod_congr rfl fun _ _ ↦ by ring, Finset.prod_add]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma prod_pos_iff_mem {d : ℕ} {f : Fin d → ℝ} (hnn : ∀ i, 0 ≤ f i) :
    0 < ∏ i : Fin d, f i ↔ ∀ i, 0 < f i := by
  refine ⟨fun hp i ↦ ?_, fun h ↦ Finset.prod_pos fun i _ ↦ h i⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at hp
  exact pos_of_mul_pos_left hp (Finset.prod_nonneg fun j _ ↦ hnn j)

private lemma prod_le_prod_nonneg {d : ℕ} {f g : Fin d → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin d, f i ≤ ∏ i : Fin d, g i :=
  Finset.prod_le_prod₀ (fun i _ ↦ hf i) (fun i _ ↦ hfg i)

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (-c * Real.exp (-c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c)).exp

private lemma expMeasure_Iio_zero {r : ℝ} : expMeasure r (Set.Iio 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
    (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

private lemma cdf_expMeasure_of_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    cdf (expMeasure r) t = 1 - Real.exp (-r * t) := by
  have _ := isProbabilityMeasure_expMeasure hr
  have h := survivalFun_expMeasure_of_nonneg hr ht; rw [survivalFun_def] at h; linarith

private lemma measure_eq_withDensity_of_hasDerivAt_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hν0 : ν (Set.Iic 0) = 0)
    (hderiv : ∀ x > 0, HasDerivAt (cdf ν) (f x) x) :
    ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  refine Measure.ext_of_Iic _ _ fun b ↦ ?_
  have hwd0 : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (Set.Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic, lintegral_eq_zero_iff hf_meas.ennreal_ofReal]
    exact ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ by simp [hf_zero x hx]
  rcases le_or_gt b 0 with hb | hb
  · rw [measure_mono_null (Set.Iic_subset_Iic.mpr hb) hν0,
      measure_mono_null (Set.Iic_subset_Iic.mpr hb) hwd0]
  · have hIoc_eq : ∀ ε : ℝ, 0 < ε → ε ≤ b →
        (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (Set.Ioc ε b) = ν (Set.Ioc ε b) :=
      fun ε hε hεb ↦ by
        have hint : IntervalIntegrable f volume ε b :=
          ContinuousOn.intervalIntegrable_of_Icc hεb (hf_cont.mono fun x hx ↦ hε.trans_le hx.1)
        have hftc : ∫ x in ε..b, f x = cdf ν b - cdf ν ε :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx ↦ hderiv x (hε.trans_le (Set.uIcc_of_le hεb ▸ hx).1)) hint
        rw [withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_of_all _ hf_nn),
          ← intervalIntegral.integral_of_le hεb, hftc, ← ofReal_measureReal,
          Measure.measureReal_Ioc_eq_cdf_sub ν hεb]
    have hseq : Set.Ioc (0 : ℝ) b = ⋃ n : ℕ, Set.Ioc (b / ((n : ℝ) + 2)) b := by
      ext x; simp only [Set.mem_Ioc, Set.mem_iUnion]
      refine ⟨fun ⟨hx0, hxb⟩ ↦ ?_, fun ⟨n, hn1, hn2⟩ ↦ ⟨lt_of_le_of_lt (by positivity) hn1, hn2⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hx0 hb)
      have hdiv : b / ((n : ℝ) + 2) < b * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div]; exact div_lt_div_of_pos_left hb (by positivity) (by linarith)
      exact ⟨n, by linarith [mul_lt_mul_of_pos_left hn hb, mul_div_cancel₀ x hb.ne'], hxb⟩
    have hmono : Monotone fun n : ℕ ↦ Set.Ioc (b / ((n : ℝ) + 2)) b := fun m n hmn ↦
      Set.Ioc_subset_Ioc_left (div_le_div_of_nonneg_left hb.le (by positivity) (by gcongr))
    have hIoc0 : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (Set.Ioc 0 b) =
        ν (Set.Ioc 0 b) := by
      rw [hseq, hmono.measure_iUnion, hmono.measure_iUnion]
      exact iSup_congr fun n ↦ hIoc_eq _ (by positivity) (div_le_self hb.le (by linarith))
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 b) := Set.Iic_disjoint_Ioc le_rfl
    rw [← Set.Iic_union_Ioc_eq_Iic hb.le, measure_union hdisj measurableSet_Ioc,
      measure_union hdisj measurableSet_Ioc, hν0, hwd0, zero_add, zero_add, hIoc0]

end SharedHelpers

/-! ### 1. Section 3.10: Extended Rodriguez–Lallena–Úbeda Flores Copula (`C_{11}`) -/

section RodriguezLallena

/-- Underlying formula for the `d`-variate extended Rodriguez–Lallena–Úbeda Flores copula:
`∏ u_i + α ∏ (u_i^{a_i} (1 - u_i)^{b_i})`. -/
@[expose] def rodriguezLallenaFun (d : ℕ) (α : ℝ) (a b : Fin d → ℝ)
    (u : Fin d → unitInterval) : ℝ :=
  ∏ i : Fin d, (u i : ℝ) + α * ∏ i : Fin d, ((u i : ℝ) ^ a i * (1 - (u i : ℝ)) ^ b i)

/-- Definitional unfolding of `rodriguezLallenaFun`. -/
theorem rodriguezLallenaFun_def (d : ℕ) (α : ℝ) (a b : Fin d → ℝ) (u : Fin d → unitInterval) :
    rodriguezLallenaFun d α a b u =
      ∏ i : Fin d, (u i : ℝ) + α * ∏ i : Fin d, ((u i : ℝ) ^ a i * (1 - (u i : ℝ)) ^ b i) := rfl

/-- Pointwise evaluation of `rodriguezLallenaFun`. -/
@[simp, grind =]
theorem rodriguezLallenaFun_apply (d : ℕ) (α : ℝ) (a b : Fin d → ℝ) (u : Fin d → unitInterval) :
    rodriguezLallenaFun d α a b u =
      ∏ i : Fin d, (u i : ℝ) + α * ∏ i : Fin d, ((u i : ℝ) ^ a i * (1 - (u i : ℝ)) ^ b i) := rfl

private lemma rl_term_le_one {p x : ℝ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx1 : x < 1) :
    p * x ^ (p - 1) * (1 - x) ≤ 1 := by
  set q : ℝ := p - 1; set s : ℝ := 1 - x
  have h1 : x ^ q ≤ Real.exp (-(q * s)) := by
    have hrp := Real.rpow_le_rpow hx0.le (by linarith [Real.add_one_le_exp (-s)] :
      x ≤ Real.exp (-s)) (sub_nonneg.mpr hp)
    rwa [← Real.exp_mul, show (-s) * q = -(q * s) by ring] at hrp
  have hprod : x ^ q * (1 + q * s) ≤ 1 := calc
    x ^ q * (1 + q * s) ≤ Real.exp (-(q * s)) * Real.exp (q * s) :=
      mul_le_mul h1 (by linarith [Real.add_one_le_exp (q * s)]) (by positivity) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show p = 1 + q by dsimp only [q]; ring]
  have hmul : (1 + q) * x ^ q * s = x ^ q * ((1 + q) * s) := by ring
  linarith [hmul, mul_le_mul_of_nonneg_left (by linarith : (1 + q) * s ≤ 1 + q * s)
    (Real.rpow_nonneg hx0.le q), hprod]

private lemma rl_factor_abs_deriv_le_one {a b t : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ x ^ a * (1 - x) ^ b)
        (a * t ^ (a - 1) * (1 - t) ^ b - b * t ^ a * (1 - t) ^ (b - 1)) t ∧
      |a * t ^ (a - 1) * (1 - t) ^ b - b * t ^ a * (1 - t) ^ (b - 1)| ≤ 1 := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * t ^ (a - 1)) t := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := a)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ b) (-b * (1 - t) ^ (b - 1)) t :=
    (((hasDerivAt_id t).const_sub 1).rpow_const (p := b)
      (Or.inl (sub_pos.mpr ht1).ne')).congr_deriv (by dsimp only [id_eq]; ring)
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ a * (1 - x) ^ b)
      (a * t ^ (a - 1) * (1 - t) ^ b - b * t ^ a * (1 - t) ^ (b - 1)) t :=
    (hd1.mul hd2).congr_deriv (by ring)
  have hpow_b : (1 - t) ^ b ≤ 1 - t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht1) (by linarith) hb
  have hA1 : a * t ^ (a - 1) * (1 - t) ^ b ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpow_b (by positivity)).trans (rl_term_le_one ha ht0 ht1)
  have hpow_a : t ^ a ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le ha
  have hB1 : b * t ^ a * (1 - t) ^ (b - 1) ≤ 1 := by
    have hstep : b * t ^ a * (1 - t) ^ (b - 1) ≤ b * (1 - t) ^ (b - 1) * (1 - (1 - t)) := by
      calc b * t ^ a * (1 - t) ^ (b - 1) = b * (1 - t) ^ (b - 1) * t ^ a := by ring
        _ ≤ b * (1 - t) ^ (b - 1) * t := mul_le_mul_of_nonneg_left hpow_a (by positivity)
        _ = b * (1 - t) ^ (b - 1) * (1 - (1 - t)) := by ring
    exact hstep.trans (rl_term_le_one hb (sub_pos.mpr ht1) (by linarith))
  exact ⟨hd, abs_le.mpr ⟨by linarith [show 0 ≤ a * t ^ (a - 1) * (1 - t) ^ b by positivity],
    by linarith [show 0 ≤ b * t ^ a * (1 - t) ^ (b - 1) by positivity]⟩⟩

private lemma rl_factor_lipschitz {a b x y : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    |y ^ a * (1 - y) ^ b - x ^ a * (1 - x) ^ b| ≤ y - x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun t ↦ t ^ a * (1 - t) ^ b
  have hcont : ContinuousOn g (Set.Icc x y) :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)).mul
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr (by linarith))).mono (Set.Icc_subset_Icc hx0 hy1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ a * t ^ (a - 1) * (1 - t) ^ b - b * t ^ a * (1 - t) ^ (b - 1)) hlt hcont
    fun t ht ↦ (rl_factor_abs_deriv_le_one ha hb (hx0.trans_lt ht.1) (ht.2.trans_le hy1)).1
  have hbd := (rl_factor_abs_deriv_le_one ha hb (hx0.trans_lt hc.1) (hc.2.trans_le hy1)).2
  have hdiff : y ^ a * (1 - y) ^ b - x ^ a * (1 - x) ^ b =
      (a * c ^ (a - 1) * (1 - c) ^ b - b * c ^ a * (1 - c) ^ (b - 1)) * (y - x) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact (mul_le_mul_of_nonneg_right hbd (sub_nonneg.mpr hxy)).trans_eq (one_mul _)

/-- Bundled `d`-variate **extended Rodriguez–Lallena–Úbeda Flores copula** `C_{11}` (`d ≥ 2`,
`α ∈ [-1, 1]`, `a_i, b_i ≥ 1`). -/
def rodriguezLallenaCopula (d : ℕ) [d.AtLeastTwo] (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (a b : Fin d → ℝ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) : MultivariateCopula d where
  toFun := rodriguezLallenaFun d α a b
  grounded' := by
    rintro u ⟨i, hi⟩
    rw [rodriguezLallenaFun_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [hi, Real.zero_rpow (by linarith [ha i] : a i ≠ 0)]),
      mul_zero, add_zero]
  uniform_margin' i t := by
    rw [rodriguezLallenaFun_apply]
    have h1 : ∏ j : Fin d, ((Function.update (1 : Fin d → unitInterval) i t j : unitInterval) :
        ℝ) = t := by
      rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi' ↦ (hi' (Finset.mem_univ i)).elim), Function.update_self]
    obtain ⟨j, hji⟩ := @exists_ne _ (Fin.nontrivial_iff_two_le.mpr Nat.AtLeastTwo.prop) i
    have h2 : ∏ k : Fin d, ((Function.update (1 : Fin d → unitInterval) i t k : unitInterval) :
        ℝ) ^ a k * (1 - ((Function.update (1 : Fin d → unitInterval) i t k : unitInterval) :
        ℝ)) ^ b k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp [hji, Real.zero_rpow (by linarith [hb j] : b j ≠ 0)])
    rw [h1, h2, mul_zero, add_zero]
  hyperrectVol_nonneg' x y hxy := by
    have hfn : rodriguezLallenaFun d α a b = fun u ↦
        (∏ i : Fin d, (u i : ℝ)) + α * ∏ i : Fin d, ((u i : ℝ) ^ a i * (1 - (u i : ℝ)) ^ b i) :=
      rfl
    have hvol : hyperrectVol (rodriguezLallenaFun d α a b) x y =
        (∏ i : Fin d, ((y i : ℝ) - x i)) +
          α * ∏ i : Fin d, (((y i : ℝ) ^ a i * (1 - (y i : ℝ)) ^ b i) -
            ((x i : ℝ) ^ a i * (1 - (x i : ℝ)) ^ b i)) := by
      rw [hfn, hyperrectVol_add, hyperrectVol_smul, hyperrectVol_prod (fun _ t ↦ (t : ℝ)) x y,
        hyperrectVol_prod (fun i t ↦ (t : ℝ) ^ a i * (1 - (t : ℝ)) ^ b i) x y]
    rw [hvol]
    have hprod_abs : ∏ i : Fin d, |((y i : ℝ) ^ a i * (1 - (y i : ℝ)) ^ b i) -
          ((x i : ℝ) ^ a i * (1 - (x i : ℝ)) ^ b i)| ≤ ∏ i : Fin d, ((y i : ℝ) - x i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
        rl_factor_lipschitz (ha i) (hb i) (unitInterval.nonneg (x i)) (hxy i)
          (unitInterval.le_one (y i))
    have habs : |α * ∏ i : Fin d, (((y i : ℝ) ^ a i * (1 - (y i : ℝ)) ^ b i) -
          ((x i : ℝ) ^ a i * (1 - (x i : ℝ)) ^ b i))| ≤ ∏ i : Fin d, ((y i : ℝ) - x i) := by
      rw [abs_mul, Finset.abs_prod]
      exact (mul_le_mul (abs_le.mpr hα) hprod_abs (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    linarith [(abs_le.mp habs).1]

/-- Definitional unfolding of `rodriguezLallenaCopula`. -/
theorem rodriguezLallenaCopula_def (d : ℕ) [d.AtLeastTwo] (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (a b : Fin d → ℝ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) (u : Fin d → unitInterval) :
    rodriguezLallenaCopula d α hα a b ha hb u = rodriguezLallenaFun d α a b u := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- Pointwise evaluation of `rodriguezLallenaCopula`. -/
@[simp, grind =]
theorem rodriguezLallenaCopula_apply (d : ℕ) [d.AtLeastTwo] (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (a b : Fin d → ℝ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) (u : Fin d → unitInterval) :
    rodriguezLallenaCopula d α hα a b ha hb u =
      ∏ i : Fin d, (u i : ℝ) + α * ∏ i : Fin d, ((u i : ℝ) ^ a i * (1 - (u i : ℝ)) ^ b i) := by
  rw [rodriguezLallenaCopula_def, rodriguezLallenaFun_apply]

/-- When `a_i = b_i = 1` for all `i`, `rodriguezLallenaCopula` reduces to
`MultivariateCopula.fgm`. -/
@[simp]
theorem rodriguezLallenaCopula_one_one (d : ℕ) [d.AtLeastTwo] (α : ℝ)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    rodriguezLallenaCopula d α hα (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      MultivariateCopula.fgm α hα := by
  ext u
  rw [rodriguezLallenaCopula_apply, MultivariateCopula.fgm_apply]
  simp only [Real.rpow_one, Finset.prod_mul_distrib]
  ring

/-- Exact closed-form evaluation of the survival copula of `rodriguezLallenaCopula`:
`Ĉ_{11}(v) = ∏ v_i + (-1)^d α ∏ v_i^{b_i} (1 - v_i)^{a_i}`. -/
theorem survival_rodriguezLallenaCopula (d : ℕ) [d.AtLeastTwo] (α : ℝ)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (a b : Fin d → ℝ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (v : Fin d → unitInterval) :
    (rodriguezLallenaCopula d α hα a b ha hb).survival v =
      ∏ i : Fin d, (v i : ℝ) +
        (-1 : ℝ) ^ d * α * ∏ i : Fin d, ((v i : ℝ) ^ b i * (1 - (v i : ℝ)) ^ a i) := by
  rw [MultivariateCopula.survival_apply]
  have hfn : (rodriguezLallenaCopula d α hα a b ha hb : (Fin d → unitInterval) → ℝ) = fun u ↦
      (∏ i : Fin d, (u i : ℝ)) + α * ∏ i : Fin d, ((u i : ℝ) ^ a i * (1 - (u i : ℝ)) ^ b i) :=
    funext fun u ↦ rodriguezLallenaCopula_apply d α hα a b ha hb u
  rw [hfn, hyperrectVol_add, hyperrectVol_smul, hyperrectVol_prod (fun _ t ↦ (t : ℝ)),
    hyperrectVol_prod (fun i t ↦ (t : ℝ) ^ a i * (1 - (t : ℝ)) ^ b i)]
  have h1 : ∏ i : Fin d, (((1 : Fin d → unitInterval) i : ℝ) -
      ((fun j ↦ unitInterval.symm (v j)) i : ℝ)) = ∏ i : Fin d, (v i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [unitInterval.coe_symm_eq]
  have h2 : ∏ i : Fin d, ((((1 : Fin d → unitInterval) i : ℝ) ^ a i *
      (1 - ((1 : Fin d → unitInterval) i : ℝ)) ^ b i) -
      ((((fun j ↦ unitInterval.symm (v j)) i : ℝ) ^ a i *
        (1 - ((fun j ↦ unitInterval.symm (v j)) i : ℝ)) ^ b i))) =
      (-1 : ℝ) ^ d * ∏ i : Fin d, ((v i : ℝ) ^ b i * (1 - (v i : ℝ)) ^ a i) := by
    have hstep : ∏ i : Fin d, ((((1 : Fin d → unitInterval) i : ℝ) ^ a i *
        (1 - ((1 : Fin d → unitInterval) i : ℝ)) ^ b i) -
        ((((fun j ↦ unitInterval.symm (v j)) i : ℝ) ^ a i *
          (1 - ((fun j ↦ unitInterval.symm (v j)) i : ℝ)) ^ b i))) =
        ∏ i : Fin d, (-1 : ℝ) * ((v i : ℝ) ^ b i * (1 - (v i : ℝ)) ^ a i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp [unitInterval.coe_symm_eq, Real.zero_rpow (by linarith [hb i] : b i ≠ 0), mul_comm]
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [h1, h2]; ring

private def rlRatioFactor (p q u : ℝ) : ℝ := u ^ p * (1 - u) ^ q

private lemma rlRatioFactor_nonneg {p q u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ rlRatioFactor p q u :=
  mul_nonneg (Real.rpow_nonneg hu0 p) (Real.rpow_nonneg (sub_nonneg.mpr hu1) q)

private lemma rlRatioFactor_hasDerivAt {p q x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (rlRatioFactor p q)
      (x ^ (p - 1) * (1 - x) ^ (q - 1) * (p - (p + q) * x)) x := by
  have hd1 : HasDerivAt (fun t ↦ t ^ p) (p * x ^ (p - 1)) x := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := p)
  have hd2 : HasDerivAt (fun t ↦ (1 - t) ^ q) (-q * (1 - x) ^ (q - 1)) x :=
    (((hasDerivAt_id x).const_sub 1).rpow_const (p := q)
      (Or.inl (sub_pos.mpr hx1).ne')).congr_deriv (by dsimp only [id_eq]; ring)
  refine (hd1.mul hd2).congr_deriv ?_
  have hp_pow : x ^ p = x ^ (p - 1) * x := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
  have hq_pow : (1 - x) ^ q = (1 - x) ^ (q - 1) * (1 - x) := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add (sub_pos.mpr hx1), Real.rpow_one]
  rw [hp_pow, hq_pow]; ring

private lemma rlRatioFactor_monotoneOn {p q : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) :
    MonotoneOn (rlRatioFactor p q) (Set.Ioc 0 (p / (p + q))) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · intro x hx; simp only [Set.mem_Ioc, zero_div] at hx; linarith [hx.1, hx.2]
  · have hk_lt : p / (p + q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcont : ContinuousOn (rlRatioFactor p q) (Set.Icc 0 (p / (p + q))) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp_pos.le).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr (by linarith))
    refine (monotoneOn_of_deriv_nonneg (convex_Icc 0 (p / (p + q))) hcont
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (rlRatioFactor_hasDerivAt hx.1
          (hx.2.trans hk_lt)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(rlRatioFactor_hasDerivAt hx.1 (hx.2.trans hk_lt)).deriv]
        have := mul_le_mul_of_nonneg_left hx.2.le (by linarith : 0 ≤ p + q)
        rw [mul_div_cancel₀ _ (by linarith : p + q ≠ 0)] at this
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hk_lt).le) _)) (by linarith))).mono
      Set.Ioc_subset_Icc_self

private lemma rlRatioFactor_antitoneOn {p q : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) :
    AntitoneOn (rlRatioFactor p q) (Set.Icc (p / (p + q)) 1) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · intro x hx y hy hxy
    simp only [rlRatioFactor, zero_div] at hx hy ⊢; simp only [Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) (by linarith)
  · have hk_nn : 0 ≤ p / (p + q) := div_nonneg hp_pos.le (by linarith)
    have hcont : ContinuousOn (rlRatioFactor p q) (Set.Icc (p / (p + q)) 1) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp_pos.le).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr (by linarith))
    exact antitoneOn_of_deriv_nonpos (convex_Icc (p / (p + q)) 1) hcont
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (rlRatioFactor_hasDerivAt (hk_nn.trans_lt hx.1)
          hx.2).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(rlRatioFactor_hasDerivAt (hk_nn.trans_lt hx.1) hx.2).deriv]
        have := mul_le_mul_of_nonneg_left hx.1.le (by linarith : 0 ≤ p + q)
        rw [mul_div_cancel₀ _ (by linarith : p + q ≠ 0)] at this
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.rpow_nonneg (hk_nn.trans_lt hx.1).le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)) (by linarith))

private lemma rl_parallel_ratio_eq {d : ℕ} [d.AtLeastTwo] (M : DependentComponentModel d)
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) {a b : Fin d → ℝ}
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : M.copula = rodriguezLallenaCopula d α hα a b ha hb)
    {t : ℝ} (ht : 0 < ∏ i : Fin d, cdf (M.marginal i) t) :
    M.parallelCopulaRatio t =
      1 + α * ∏ i : Fin d, rlRatioFactor (a i - 1) (b i) (cdf (M.marginal i) t) := by
  have hpos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) t).mp ht
  rw [DependentComponentModel.parallelCopulaRatio_apply, hc, rodriguezLallenaCopula_apply]
  simp only [coe_cdfUnit, rlRatioFactor]
  have hnum : ∏ i : Fin d, cdf (M.marginal i) t ^ a i * (1 - cdf (M.marginal i) t) ^ b i =
      (∏ i : Fin d, cdf (M.marginal i) t) *
        ∏ i : Fin d, cdf (M.marginal i) t ^ (a i - 1) * (1 - cdf (M.marginal i) t) ^ b i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp : cdf (M.marginal i) t ^ a i =
        cdf (M.marginal i) t * cdf (M.marginal i) t ^ (a i - 1) := by
      conv_lhs => rw [show a i = 1 + (a i - 1) by ring, Real.rpow_add (hpos i), Real.rpow_one]
    rw [hp]; ring
  rw [hnum, add_div, div_self ht.ne', ← mul_assoc, mul_comm α _, mul_assoc,
    mul_div_cancel_left₀ _ ht.ne']

private lemma rl_series_ratio_eq {d : ℕ} [d.AtLeastTwo] (M : DependentComponentModel d)
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) {a b : Fin d → ℝ}
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : M.copula = rodriguezLallenaCopula d α hα a b ha hb)
    {t : ℝ} (ht : 0 < ∏ i : Fin d, survivalFun (M.marginal i) t) :
    M.seriesSurvivalCopulaRatio t =
      1 + (-1 : ℝ) ^ d * α *
        ∏ i : Fin d, rlRatioFactor (b i - 1) (a i) (survivalFun (M.marginal i) t) := by
  have hpos := (prod_pos_iff_mem fun i ↦ survivalFun_nonneg (M.marginal i) t).mp ht
  rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hc, survival_rodriguezLallenaCopula]
  simp only [M.coe_symm_cdfUnit, rlRatioFactor]
  have hnum : ∏ i : Fin d, survivalFun (M.marginal i) t ^ b i *
        (1 - survivalFun (M.marginal i) t) ^ a i =
      (∏ i : Fin d, survivalFun (M.marginal i) t) *
        ∏ i : Fin d, survivalFun (M.marginal i) t ^ (b i - 1) *
          (1 - survivalFun (M.marginal i) t) ^ a i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp : survivalFun (M.marginal i) t ^ b i =
        survivalFun (M.marginal i) t * survivalFun (M.marginal i) t ^ (b i - 1) := by
      conv_lhs => rw [show b i = 1 + (b i - 1) by ring, Real.rpow_add (hpos i), Real.rpow_one]
    rw [hp]; ring
  rw [hnum, add_div, div_self ht.ne', ← mul_assoc, mul_comm ((-1 : ℝ) ^ d * α) _, mul_assoc,
    mul_div_cancel_left₀ _ ht.ne']

/-- **Theorem 3.13 (Section 3.10), parallel piecewise monotonicity**: for `C_{11}` with `α ∈ [0,
1]`,
`a_i, b_i ≥ 1`, and `k_i = (a_i - 1) / (a_i + b_i - 1)`, `M.parallelCopulaRatio` is
nondecreasing where `0 < ∏ u_i(t)` and `u_i(t) ≤ k_i` for all `i`, and nonincreasing where
`0 < ∏ u_i(t)` and `k_i ≤ u_i(t)` for all `i`. -/
theorem theorem_3_10_parallel_piecewise {d : ℕ} [d.AtLeastTwo] (M : DependentComponentModel d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_mem : α ∈ Set.Icc (-1 : ℝ) 1)
    {a b : Fin d → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : M.copula = rodriguezLallenaCopula d α hα_mem a b ha hb) :
    let k : Fin d → ℝ := fun i ↦ (a i - 1) / (a i + b i - 1)
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t ∧
          ∀ i, cdf (M.marginal i) t ≤ k i} ∧
      AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t ∧
          ∀ i, k i ≤ cdf (M.marginal i) t} := by
  intro k
  have hk_eq : ∀ i, k i = (a i - 1) / ((a i - 1) + b i) := fun i ↦ by dsimp only [k]; ring_nf
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hs ht
    rw [rl_parallel_ratio_eq M hα_mem ha hb hc hs.2.1,
      rl_parallel_ratio_eq M hα_mem ha hb hc ht.2.1]
    have hs_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) s).mp hs.2.1
    have ht_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) t).mp ht.2.1
    have hprod := prod_le_prod_nonneg
      (fun i ↦ rlRatioFactor_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)) fun i ↦
      rlRatioFactor_monotoneOn (sub_nonneg.mpr (ha i)) (hb i)
        ⟨hs_pos i, (hk_eq i).symm ▸ hs.2.2 i⟩ ⟨ht_pos i, (hk_eq i).symm ▸ ht.2.2 i⟩
        (monotone_cdf (M.marginal i) hst)
    linarith [mul_le_mul_of_nonneg_left hprod hα.1]
  · simp only [Set.mem_ofPred_eq] at hs ht
    rw [rl_parallel_ratio_eq M hα_mem ha hb hc hs.2.1,
      rl_parallel_ratio_eq M hα_mem ha hb hc ht.2.1]
    have hprod := prod_le_prod_nonneg
      (fun i ↦ rlRatioFactor_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)) fun i ↦
      rlRatioFactor_antitoneOn (sub_nonneg.mpr (ha i)) (hb i)
        ⟨(hk_eq i).symm ▸ hs.2.2 i, cdf_le_one _ _⟩ ⟨(hk_eq i).symm ▸ ht.2.2 i, cdf_le_one _ _⟩
        (monotone_cdf (M.marginal i) hst)
    linarith [mul_le_mul_of_nonneg_left hprod hα.1]

private lemma rl_series_prod_mono_anti {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    {a b : Fin d → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) :
    let l : Fin d → ℝ := fun i ↦ (b i - 1) / (a i + b i - 1)
    MonotoneOn
        (fun t ↦ ∏ i : Fin d, rlRatioFactor (b i - 1) (a i) (survivalFun (M.marginal i) t))
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t ∧
          ∀ i, l i ≤ survivalFun (M.marginal i) t} ∧
      AntitoneOn
        (fun t ↦ ∏ i : Fin d, rlRatioFactor (b i - 1) (a i) (survivalFun (M.marginal i) t))
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t ∧
          ∀ i, survivalFun (M.marginal i) t ≤ l i} := by
  intro l
  have hl_eq : ∀ i, l i = (b i - 1) / ((b i - 1) + a i) := fun i ↦ by dsimp only [l]; ring_nf
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hs ht
    exact prod_le_prod_nonneg
      (fun i ↦ rlRatioFactor_nonneg (survivalFun_nonneg _ _) (survivalFun_le_one _ _)) fun i ↦
      rlRatioFactor_antitoneOn (sub_nonneg.mpr (hb i)) (ha i)
        ⟨(hl_eq i).symm ▸ ht.2.2 i, survivalFun_le_one _ _⟩
        ⟨(hl_eq i).symm ▸ hs.2.2 i, survivalFun_le_one _ _⟩
        (antitone_survivalFun (M.marginal i) hst)
  · simp only [Set.mem_ofPred_eq] at hs ht
    have hs_pos := (prod_pos_iff_mem fun i ↦ survivalFun_nonneg (M.marginal i) s).mp hs.2.1
    have ht_pos := (prod_pos_iff_mem fun i ↦ survivalFun_nonneg (M.marginal i) t).mp ht.2.1
    exact prod_le_prod_nonneg
      (fun i ↦ rlRatioFactor_nonneg (survivalFun_nonneg _ _) (survivalFun_le_one _ _)) fun i ↦
      rlRatioFactor_monotoneOn (sub_nonneg.mpr (hb i)) (ha i)
        ⟨ht_pos i, (hl_eq i).symm ▸ ht.2.2 i⟩ ⟨hs_pos i, (hl_eq i).symm ▸ hs.2.2 i⟩
        (antitone_survivalFun (M.marginal i) hst)

/-- **Theorem 3.14 (Section 3.10), even-dimension survival ratio piecewise monotonicity**: for even
`d ≥ 2`, `C_{11}` with `α ∈ [0, 1]`, and `l_i = (b_i - 1) / (a_i + b_i - 1)`,
`M.seriesSurvivalCopulaRatio` is nondecreasing where `0 < ∏ û_i(t)` and `l_i ≤ û_i(t)` for all
`i`, and nonincreasing where `0 < ∏ û_i(t)` and `û_i(t) ≤ l_i` for all `i`. -/
theorem theorem_3_10_series_piecewise_even {d : ℕ} [d.AtLeastTwo] (hd : Even d)
    (M : DependentComponentModel d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_mem : α ∈ Set.Icc (-1 : ℝ) 1)
    {a b : Fin d → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : M.copula = rodriguezLallenaCopula d α hα_mem a b ha hb) :
    let l : Fin d → ℝ := fun i ↦ (b i - 1) / (a i + b i - 1)
    MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t ∧
          ∀ i, l i ≤ survivalFun (M.marginal i) t} ∧
      AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t ∧
          ∀ i, survivalFun (M.marginal i) t ≤ l i} := by
  obtain ⟨hm, ha'⟩ := rl_series_prod_mono_anti M ha hb
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · rw [rl_series_ratio_eq M hα_mem ha hb hc hs.2.1, rl_series_ratio_eq M hα_mem ha hb hc ht.2.1,
      hd.neg_one_pow, one_mul]; linarith [mul_le_mul_of_nonneg_left (hm hs ht hst) hα.1]
  · rw [rl_series_ratio_eq M hα_mem ha hb hc hs.2.1, rl_series_ratio_eq M hα_mem ha hb hc ht.2.1,
      hd.neg_one_pow, one_mul]; linarith [mul_le_mul_of_nonneg_left (ha' hs ht hst) hα.1]

/-- **Theorem 3.14 (Section 3.10), odd-dimension survival ratio piecewise monotonicity**: for odd
`d ≥ 3`, `(-1)^d = -1` reverses the sign in `Ĉ_{11}(û) / ∏ û_i`, so `M.seriesSurvivalCopulaRatio`
is nonincreasing where `l_i ≤ û_i(t)` and nondecreasing where `û_i(t) ≤ l_i`. -/
theorem theorem_3_10_series_piecewise_odd {d : ℕ} [d.AtLeastTwo] (hd : Odd d)
    (M : DependentComponentModel d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_mem : α ∈ Set.Icc (-1 : ℝ) 1)
    {a b : Fin d → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : M.copula = rodriguezLallenaCopula d α hα_mem a b ha hb) :
    let l : Fin d → ℝ := fun i ↦ (b i - 1) / (a i + b i - 1)
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t ∧
          ∀ i, l i ≤ survivalFun (M.marginal i) t} ∧
      MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t ∧
          ∀ i, survivalFun (M.marginal i) t ≤ l i} := by
  obtain ⟨hm, ha'⟩ := rl_series_prod_mono_anti M ha hb
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · rw [rl_series_ratio_eq M hα_mem ha hb hc hs.2.1, rl_series_ratio_eq M hα_mem ha hb hc ht.2.1,
      hd.neg_one_pow]; linarith [mul_le_mul_of_nonneg_left (hm hs ht hst) hα.1]
  · rw [rl_series_ratio_eq M hα_mem ha hb hc hs.2.1, rl_series_ratio_eq M hα_mem ha hb hc ht.2.1,
      hd.neg_one_pow]; linarith [mul_le_mul_of_nonneg_left (ha' hs ht hst) hα.1]

/-- Non-monotonicity witness for Section 3.10: for `d = 2`, `α = 1`, `a = b = 2`, and `Exp(1)`
marginals, both `M.parallelCopulaRatio` and `M.seriesSurvivalCopulaRatio` are strictly
non-monotonic (neither monotone nor antitone). -/
theorem theorem_3_10_nonmonotonic_witness :
    ∃ (M : DependentComponentModel 2),
      M.copula = rodriguezLallenaCopula 2 1 (by norm_num) (fun _ ↦ 2) (fun _ ↦ 2)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ∧
      ¬ MonotoneOn M.parallelCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      ¬ AntitoneOn M.parallelCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      ¬ MonotoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      ¬ AntitoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  have hprob := isProbabilityMeasure_expMeasure one_pos
  let C := rodriguezLallenaCopula 2 1 (by norm_num) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  let M : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ expMeasure_Iio_zero, C⟩
  let t1 : ℝ := Real.log (10 / 9); let t2 : ℝ := Real.log (3 / 2)
  let t3 : ℝ := Real.log 3; let t4 : ℝ := Real.log 10
  have ht1 : 0 ≤ t1 := Real.log_nonneg (by norm_num)
  have ht12 : t1 ≤ t2 := Real.log_le_log (by norm_num) (by norm_num)
  have ht23 : t2 ≤ t3 := Real.log_le_log (by norm_num) (by norm_num)
  have ht34 : t3 ≤ t4 := Real.log_le_log (by norm_num) (by norm_num)
  have hpt (t x : ℝ) (ht : 0 ≤ t) (hx : Real.exp (-t) = x) (hx0 : 0 < 1 - x) (hx1 : 0 < x) :
      M.parallelCopulaRatio t = 1 + ((1 - x) * x ^ 2) ^ 2 ∧
        M.seriesSurvivalCopulaRatio t = 1 + (x * (1 - x) ^ 2) ^ 2 ∧
        0 < ∏ i : Fin 2, cdf (M.marginal i) t ∧
        0 < ∏ i : Fin 2, survivalFun (M.marginal i) t := by
    have hs : survivalFun (expMeasure 1) t = x := by
      rw [← hx]; simpa [one_mul] using survivalFun_expMeasure_of_nonneg one_pos ht
    have hc : cdf (expMeasure 1) t = 1 - x := by rw [← hs, survivalFun_def]; ring
    have hp : 0 < ∏ i : Fin 2, cdf (M.marginal i) t := by
      simp only [M, Fin.prod_univ_two, hc]; exact mul_pos hx0 hx0
    have hsp : 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t := by
      simp only [M, Fin.prod_univ_two, hs]; exact mul_pos hx1 hx1
    refine ⟨?_, ?_, hp, hsp⟩
    · rw [rl_parallel_ratio_eq M (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) rfl hp]
      simp only [M, rlRatioFactor, hc, Fin.prod_univ_two]; norm_num; ring
    · rw [rl_series_ratio_eq M (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) rfl hsp]
      simp only [M, rlRatioFactor, hs, Fin.prod_univ_two]; norm_num; ring
  have p1 := hpt t1 (9 / 10) ht1 (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
    (by norm_num) (by norm_num)
  have p2 := hpt t2 (2 / 3) (ht1.trans ht12)
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num) (by norm_num)
  have p3 := hpt t3 (1 / 3) (ht1.trans (ht12.trans ht23))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num) (by norm_num)
  have p4 := hpt t4 (1 / 10) (ht1.trans (ht12.trans (ht23.trans ht34)))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num) (by norm_num)
  refine ⟨M, rfl, fun hm ↦ ?_, fun ha ↦ ?_, fun hm ↦ ?_, fun ha ↦ ?_⟩
  · have h := hm ⟨ht1.trans ht12, p2.2.2.1⟩ ⟨ht1.trans (ht12.trans ht23), p3.2.2.1⟩ ht23
    rw [p2.1, p3.1] at h; norm_num at h
  · have h := ha ⟨ht1, p1.2.2.1⟩ ⟨ht1.trans ht12, p2.2.2.1⟩ ht12
    rw [p1.1, p2.1] at h; norm_num at h
  · have h := hm ⟨ht1.trans (ht12.trans ht23), p3.2.2.2⟩
      ⟨ht1.trans (ht12.trans (ht23.trans ht34)), p4.2.2.2⟩ ht34
    rw [p3.2.1, p4.2.1] at h; norm_num at h
  · have h := ha ⟨ht1.trans ht12, p2.2.2.2⟩ ⟨ht1.trans (ht12.trans ht23), p3.2.2.2⟩ ht23
    rw [p2.2.1, p3.2.1] at h; norm_num at h

end RodriguezLallena

/-! ### 2. Section 3.11: Linear Spearman Copula and Theorems 3.15–3.16 -/

section LinearSpearman

/-- Joe's bivariate **Linear Spearman copula** (`\label{linear}`) for `θ ∈ [-1, 1]`, realized as a
convex mixture of `Copula.frechetUpper` and `Copula.indep` for `θ ∈ [0, 1]` and of `Copula.indep`
and `Copula.frechetLower` for `θ ∈ [-1, 0]`. -/
@[expose] def linearSpearmanCopula (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  if h : 0 ≤ θ then
    Copula.mix ⟨1 - θ, sub_nonneg.mpr hθ.2, by linarith⟩ Copula.frechetUpper Copula.indep
  else
    Copula.mix ⟨-θ, by linarith, by linarith [hθ.1]⟩ Copula.indep Copula.frechetLower

/-- Definitional unfolding of `linearSpearmanCopula`. -/
theorem linearSpearmanCopula_def (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    linearSpearmanCopula θ hθ =
      if h : 0 ≤ θ then
        Copula.mix ⟨1 - θ, sub_nonneg.mpr hθ.2, by linarith⟩ Copula.frechetUpper Copula.indep
      else
        Copula.mix ⟨-θ, by linarith, by linarith [hθ.1]⟩ Copula.indep Copula.frechetLower := rfl

/-- Unified evaluation for `0 ≤ θ ≤ 1`: `(1 - θ) u₁ u₂ + θ min u₁ u₂`. -/
theorem linearSpearmanCopula_apply_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1) (u₁ u₂ : unitInterval) :
    linearSpearmanCopula θ hθ_mem u₁ u₂ =
      (1 - θ) * ((u₁ : ℝ) * u₂) + θ * min (u₁ : ℝ) u₂ := by
  rw [linearSpearmanCopula_def]
  split_ifs with h
  · rw [Copula.mix_apply, Copula.frechetUpper_apply, Copula.indep_apply]
    change (1 - (1 - θ)) * min (u₁ : ℝ) u₂ + (1 - θ) * ((u₁ : ℝ) * u₂) = _; ring
  · exact (h hθ.1).elim

/-- Piecewise evaluation for `0 ≤ θ ≤ 1` and `u₂ ≤ u₁`: `u₁ u₂ + θ u₂ (1 - u₁)`. -/
theorem linearSpearmanCopula_apply_nonneg_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1) {u₁ u₂ : unitInterval} (hle : u₂ ≤ u₁) :
    linearSpearmanCopula θ hθ_mem u₁ u₂ =
      (u₁ : ℝ) * u₂ + θ * (u₂ : ℝ) * (1 - (u₁ : ℝ)) := by
  rw [linearSpearmanCopula_apply_nonneg hθ hθ_mem, min_eq_right (Subtype.coe_le_coe.mpr hle)]; ring

/-- Piecewise evaluation for `0 ≤ θ ≤ 1` and `u₁ ≤ u₂`: `u₁ u₂ + θ u₁ (1 - u₂)`. -/
theorem linearSpearmanCopula_apply_nonneg_lt {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1) {u₁ u₂ : unitInterval} (hlt : u₁ ≤ u₂) :
    linearSpearmanCopula θ hθ_mem u₁ u₂ =
      (u₁ : ℝ) * u₂ + θ * (u₁ : ℝ) * (1 - (u₂ : ℝ)) := by
  rw [linearSpearmanCopula_apply_nonneg hθ hθ_mem, min_eq_left (Subtype.coe_le_coe.mpr hlt)]; ring

/-- Piecewise evaluation for `-1 ≤ θ ≤ 0` and `u₁ + u₂ ≤ 1`: `(1 + θ) u₁ u₂`. -/
theorem linearSpearmanCopula_apply_nonpos_le_one {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0)
    (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1) {u₁ u₂ : unitInterval} (hle : (u₁ : ℝ) + u₂ ≤ 1) :
    linearSpearmanCopula θ hθ_mem u₁ u₂ = (1 + θ) * ((u₁ : ℝ) * u₂) := by
  rw [linearSpearmanCopula_def]; split_ifs with hp
  · have h0 : θ = 0 := le_antisymm hθ.2 hp
    subst h0; simp [Copula.mix_apply, Copula.frechetUpper_apply, Copula.indep_apply]
  · rw [Copula.mix_apply, Copula.indep_apply, Copula.frechetLower_apply, max_eq_right (by linarith)]
    change (1 - (-θ)) * ((u₁ : ℝ) * u₂) + (-θ) * 0 = _; ring

/-- Piecewise evaluation for `-1 ≤ θ ≤ 0` and `1 ≤ u₁ + u₂`: `u₁ u₂ + θ (1 - u₁)(1 - u₂)`. -/
theorem linearSpearmanCopula_apply_nonpos_one_le {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0)
    (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1) {u₁ u₂ : unitInterval} (hge : 1 ≤ (u₁ : ℝ) + u₂) :
    linearSpearmanCopula θ hθ_mem u₁ u₂ =
      (u₁ : ℝ) * u₂ + θ * (1 - (u₁ : ℝ)) * (1 - (u₂ : ℝ)) := by
  rw [linearSpearmanCopula_def]; split_ifs with hp
  · have h0 : θ = 0 := le_antisymm hθ.2 hp
    subst h0; simp [Copula.mix_apply, Copula.frechetUpper_apply, Copula.indep_apply]
  · rw [Copula.mix_apply, Copula.indep_apply, Copula.frechetLower_apply, max_eq_left (by linarith)]
    change (1 - (-θ)) * ((u₁ : ℝ) * u₂) + (-θ) * ((u₁ : ℝ) + u₂ - 1) = _; ring

/-- Boundary identification at `θ = 0`: `linearSpearmanCopula 0 = Copula.indep`. -/
@[simp]
theorem linearSpearmanCopula_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    linearSpearmanCopula 0 h0 = Copula.indep := by
  ext u v; simp [linearSpearmanCopula_apply_nonneg (θ := 0) (by norm_num) h0]

/-- Boundary identification at `θ = 1`: `linearSpearmanCopula 1 = Copula.frechetUpper`. -/
@[simp]
theorem linearSpearmanCopula_one (h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    linearSpearmanCopula 1 h1 = Copula.frechetUpper := by
  ext u v; simp [linearSpearmanCopula_apply_nonneg (θ := 1) (by norm_num) h1]

/-- Boundary identification at `θ = -1`: `linearSpearmanCopula (-1) = Copula.frechetLower`. -/
@[simp]
theorem linearSpearmanCopula_neg_one (hneg : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    linearSpearmanCopula (-1) hneg = Copula.frechetLower := by
  ext u v
  rcases le_total ((u : ℝ) + v) 1 with hle | hge
  · rw [linearSpearmanCopula_apply_nonpos_le_one (θ := -1) (by norm_num) hneg hle,
      Copula.frechetLower_apply, max_eq_right (by linarith)]; ring
  · rw [linearSpearmanCopula_apply_nonpos_one_le (θ := -1) (by norm_num) hneg hge,
      Copula.frechetLower_apply, max_eq_left (by linarith)]; ring

/-- Every `linearSpearmanCopula θ` is radially symmetric (`C.survival = C`). -/
@[simp]
theorem survival_linearSpearmanCopula (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (linearSpearmanCopula θ hθ).survival = linearSpearmanCopula θ hθ := by
  ext u v
  rw [Copula.survival_apply]
  rcases le_or_gt 0 θ with hp | hn
  · rw [linearSpearmanCopula_apply_nonneg ⟨hp, hθ.2⟩ hθ,
      linearSpearmanCopula_apply_nonneg ⟨hp, hθ.2⟩ hθ,
      unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    rcases le_total (u : ℝ) v with h | h
    · rw [min_eq_left h, min_eq_right (by linarith : 1 - (v : ℝ) ≤ 1 - u)]; ring
    · rw [min_eq_right h, min_eq_left (by linarith : 1 - (u : ℝ) ≤ 1 - v)]; ring
  · rcases le_total ((u : ℝ) + v) 1 with hle | hge
    · have hge' : 1 ≤ ((unitInterval.symm u : unitInterval) : ℝ) + unitInterval.symm v := by
        simp only [unitInterval.coe_symm_eq]; linarith
      rw [linearSpearmanCopula_apply_nonpos_le_one ⟨hθ.1, hn.le⟩ hθ hle,
        linearSpearmanCopula_apply_nonpos_one_le ⟨hθ.1, hn.le⟩ hθ hge',
        unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      ring
    · have hle' : ((unitInterval.symm u : unitInterval) : ℝ) + unitInterval.symm v ≤ 1 := by
        simp only [unitInterval.coe_symm_eq]; linarith
      rw [linearSpearmanCopula_apply_nonpos_one_le ⟨hθ.1, hn.le⟩ hθ hge,
        linearSpearmanCopula_apply_nonpos_le_one ⟨hθ.1, hn.le⟩ hθ hle',
        unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      ring

/-- **Theorem 3.15 (i) (Section 3.11), `θ ∈ [0, 1]`**: `M.parallelCopulaRatio` is antitone on
`{t ≥ 0 | 0 < ∏ u_i(t)}`, hence `T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_11_i_nonneg (M : DependentComponentModel 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (linearSpearmanCopula θ hθ_mem)) :
    AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  have heq : ∀ t, 0 < ∏ i : Fin 2, cdf (M.marginal i) t →
      M.parallelCopulaRatio t =
        (1 - θ) + θ * (1 / max (cdf (M.marginal 0) t) (cdf (M.marginal 1) t)) := fun t ht ↦ by
    rw [Fin.prod_univ_two] at ht
    have hx0 := pos_of_mul_pos_left ht (cdf_nonneg _ _)
    have hx1 := pos_of_mul_pos_right ht (cdf_nonneg _ _)
    rw [DependentComponentModel.parallelCopulaRatio_apply, hcop,
      MultivariateCopula.equivBivariate_symm_apply, linearSpearmanCopula_apply_nonneg hθ hθ_mem,
      coe_cdfUnit, coe_cdfUnit, Fin.prod_univ_two, add_div, mul_div_cancel_right₀ _ ht.ne',
      mul_div_assoc]
    rcases le_total (cdf (M.marginal 0) t) (cdf (M.marginal 1) t) with h | h
    · rw [min_eq_left h, max_eq_right h, div_mul_eq_div_div, div_self hx0.ne']
    · rw [min_eq_right h, max_eq_left h, mul_comm (cdf (M.marginal 0) t), div_mul_eq_div_div,
        div_self hx1.ne']
  have hanti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := fun s hs t ht hst ↦ by
    simp only [Set.mem_ofPred_eq] at hs ht; rw [heq s hs.2, heq t ht.2]
    have hs_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) s).mp hs.2
    have hinv : 1 / max (cdf (M.marginal 0) t) (cdf (M.marginal 1) t) ≤
        1 / max (cdf (M.marginal 0) s) (cdf (M.marginal 1) s) :=
      one_div_le_one_div_of_le (lt_max_of_lt_left (hs_pos 0))
        (max_le_max (monotone_cdf _ hst) (monotone_cdf _ hst))
    linarith [mul_le_mul_of_nonneg_left hinv hθ.1]
  exact ⟨hanti, theorem_2_2_parallel_rhr_decr M hanti⟩

/-- **Theorem 3.15 (ii) (Section 3.11), `-1 ≤ θ ≤ 0`, `u₁ + u₂ ≤ 1`**: on `{t | u₁(t) + u₂(t) ≤ 1}`,
`cdf M.parallelLaw t = (1 + θ) * cdf M.parallelIndepLaw t` (proportional reversed hazard rate,
with `M.parallelCopulaRatio t = 1 + θ` whenever `0 < u₁(t) u₂(t)`). -/
theorem theorem_3_11_ii_nonpos_prhr (M : DependentComponentModel 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (linearSpearmanCopula θ hθ_mem))
    {t : ℝ} (hle : cdf (M.marginal 0) t + cdf (M.marginal 1) t ≤ 1) :
    cdf M.parallelLaw t = (1 + θ) * cdf M.parallelIndepLaw t ∧
      (0 < ∏ i : Fin 2, cdf (M.marginal i) t → M.parallelCopulaRatio t = 1 + θ) := by
  have hcdf : cdf M.parallelLaw t = (1 + θ) * cdf M.parallelIndepLaw t := by
    rw [M.cdf_parallelLaw, M.cdf_parallelIndepLaw, hcop,
      MultivariateCopula.equivBivariate_symm_apply, linearSpearmanCopula_apply_nonpos_le_one hθ
      hθ_mem (by simpa [coe_cdfUnit] using hle), coe_cdfUnit, coe_cdfUnit, Fin.prod_univ_two]
  refine ⟨hcdf, fun ht ↦ ?_⟩
  rw [DependentComponentModel.parallelCopulaRatio_apply, ← M.cdf_parallelLaw,
    ← M.cdf_parallelIndepLaw, hcdf, mul_div_assoc,
    div_self (by simpa [M.cdf_parallelIndepLaw] using ht.ne'), mul_one]

/-- **Theorem 3.15 (iii) (Section 3.11), `-1 ≤ θ ≤ 0`**: `M.parallelCopulaRatio` is globally
monotone on
`{t ≥ 0 | 0 < ∏ u_i(t)}` (covering both `u₁ + u₂ ≤ 1` and `1 ≤ u₁ + u₂`), hence
`T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_11_iii_nonpos (M : DependentComponentModel 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (linearSpearmanCopula θ hθ_mem)) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have heq : ∀ t, 0 < ∏ i : Fin 2, cdf (M.marginal i) t →
      M.parallelCopulaRatio t =
        1 + θ * min 1 ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) /
          (cdf (M.marginal 0) t * cdf (M.marginal 1) t)) := fun t ht ↦ by
    rw [Fin.prod_univ_two] at ht
    rcases le_or_gt (cdf (M.marginal 0) t + cdf (M.marginal 1) t) 1 with hsum | hsum
    · rw [min_eq_left ((one_le_div ht).mpr (by linarith)), mul_one,
        (theorem_3_11_ii_nonpos_prhr M hθ hθ_mem hcop hsum).2 (by simpa [Fin.prod_univ_two])]
    · rw [min_eq_right ((div_le_one ht).mpr (by linarith)),
        DependentComponentModel.parallelCopulaRatio_apply, hcop,
        MultivariateCopula.equivBivariate_symm_apply, linearSpearmanCopula_apply_nonpos_one_le hθ
        hθ_mem (by simpa [coe_cdfUnit] using hsum.le), coe_cdfUnit, coe_cdfUnit,
        Fin.prod_univ_two, add_div, div_self ht.ne', mul_assoc, mul_div_assoc]
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := fun s hs t ht hst ↦ by
    simp only [Set.mem_ofPred_eq] at hs ht; rw [heq s hs.2, heq t ht.2]
    have hs_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) s).mp hs.2
    have ht_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) t).mp ht.2
    have hdiv_anti (i : Fin 2) :
        (1 - cdf (M.marginal i) t) / cdf (M.marginal i) t ≤
          (1 - cdf (M.marginal i) s) / cdf (M.marginal i) s := by
      rw [sub_div, div_self (ht_pos i).ne', sub_div, div_self (hs_pos i).ne']
      linarith [one_div_le_one_div_of_le (hs_pos i) (monotone_cdf (M.marginal i) hst)]
    have hratio : (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) /
          (cdf (M.marginal 0) t * cdf (M.marginal 1) t) ≤
        (1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s) /
          (cdf (M.marginal 0) s * cdf (M.marginal 1) s) := by
      simpa only [div_mul_div_comm] using mul_le_mul (hdiv_anti 0) (hdiv_anti 1)
        (div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (ht_pos 1).le)
        (div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (hs_pos 0).le)
    linarith [mul_le_mul_of_nonpos_left (min_le_min_left 1 hratio) hθ.2]
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

/-- **Repaired Theorem 3.16 (`T_P^D ≤_lr T_P^I`)**: for the bivariate Linear Spearman copula with
`θ ∈ [0, 1]` and identical marginals `μ` having a continuous nonnegative Lebesgue density `f` on
`(0, ∞)` (`μ = volume.withDensity (ENNReal.ofReal ∘ f)`), `M.parallelLaw` and
`M.parallelIndepLaw` have explicit Lebesgue densities `fPD` and `fPI` satisfying
`IsLikelihoodRatioDominated fPD fPI`. -/
theorem theorem_3_12_repaired_identical_lr (M : DependentComponentModel 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (linearSpearmanCopula θ hθ_mem))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmarg : ∀ i, M.marginal i = μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    let fPD : ℝ → ℝ := fun x ↦ if 0 < x then (2 * (1 - θ) * cdf μ x + θ) * f x else 0
    let fPI : ℝ → ℝ := fun x ↦ if 0 < x then (2 * cdf μ x) * f x else 0
    M.parallelLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPD x)) ∧
      M.parallelIndepLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPI x)) ∧
      IsLikelihoodRatioDominated fPD fPI := by
  intro fPD fPI
  have hcdf_par : ∀ x, cdf M.parallelLaw x = (1 - θ) * (cdf μ x) ^ 2 + θ * cdf μ x := fun x ↦ by
    rw [M.cdf_parallelLaw, hcop, MultivariateCopula.equivBivariate_symm_apply,
      linearSpearmanCopula_apply_nonneg hθ hθ_mem, coe_cdfUnit, coe_cdfUnit, hmarg, hmarg,
      min_self, sq]
  have hcdf_indep : ∀ x, cdf M.parallelIndepLaw x = (cdf μ x) ^ 2 := fun x ↦ by
    rw [M.cdf_parallelIndepLaw, Fin.prod_univ_two, hmarg, hmarg, sq]
  have hμ_zero : μ (Set.Iic 0) = 0 := by
    have hlt : μ (Set.Iio 0) = 0 := by rw [← hmarg 0]; exact M.nonneg_support 0
    have h0 : μ {0} = 0 := (hμ ▸ withDensity_absolutelyContinuous _ _) Real.volume_singleton
    rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq],
      measure_union (by simp) (measurableSet_singleton 0), hlt, h0, add_zero]
  have hcdf0 : cdf μ 0 = 0 := by rw [cdf_eq_real, measureReal_def, hμ_zero, ENNReal.toReal_zero]
  have hpar0 : M.parallelLaw (Set.Iic 0) = 0 := by
    have hr : M.parallelLaw.real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, hcdf_par 0, hcdf0]; norm_num
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right (measure_ne_top _ _)
  have hindep0 : M.parallelIndepLaw (Set.Iic 0) = 0 := by
    have hr : M.parallelIndepLaw.real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, hcdf_indep 0, hcdf0]; norm_num
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right (measure_ne_top _ _)
  have hf_nn' : ∀ x, 0 ≤ fPD x := fun x ↦ by
    dsimp only [fPD]; split_ifs
    · exact mul_nonneg (by nlinarith [hθ.1, hθ.2, cdf_nonneg μ x]) (hf_nn x)
    · exact le_rfl
  have hg_nn' : ∀ x, 0 ≤ fPI x := fun x ↦ by
    dsimp only [fPI]; split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (cdf_nonneg μ x)) (hf_nn x)
    · exact le_rfl
  have hderiv_cdf : ∀ x > 0, HasDerivAt (cdf μ) (f x) x := fun x hx ↦
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hf_meas.aemeasurable
      (ae_of_all _ hf_nn) (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have hcont_cdf : ContinuousOn (cdf μ) (Set.Ioi 0) := fun x hx ↦
    (hderiv_cdf x hx).continuousAt.continuousWithinAt
  have hpar_eq : M.parallelLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPD x)) := by
    refine measure_eq_withDensity_of_hasDerivAt_cdf
      (Measurable.ite measurableSet_Ioi
        (((measurable_const.mul (monotone_cdf μ).measurable).add measurable_const).mul hf_meas)
        measurable_const) hf_nn' (fun x hx ↦ by simp only [fPD, not_lt.mpr hx, ↓reduceIte])
      (((ContinuousOn.mul continuousOn_const hcont_cdf).add continuousOn_const).mul hf_cont |>.congr
        fun x hx ↦ by simp only [fPD, Set.mem_Ioi.mp hx, ↓reduceIte]; rfl) hpar0 fun x hx ↦ ?_
    have hd := (((hderiv_cdf x hx).pow 2).const_mul (1 - θ)).add ((hderiv_cdf x hx).const_mul θ)
    rw [show (cdf M.parallelLaw : ℝ → ℝ) = fun y ↦ (1 - θ) * cdf μ y ^ 2 + θ * cdf μ y from
      funext hcdf_par]
    exact hd.congr_deriv (by simp only [fPD, hx, ↓reduceIte]; ring)
  have hindep_eq : M.parallelIndepLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPI x)) := by
    refine measure_eq_withDensity_of_hasDerivAt_cdf
      (Measurable.ite measurableSet_Ioi
        ((measurable_const.mul (monotone_cdf μ).measurable).mul hf_meas) measurable_const)
      hg_nn' (fun x hx ↦ by simp only [fPI, not_lt.mpr hx, ↓reduceIte])
      ((continuousOn_const.mul hcont_cdf).mul hf_cont |>.congr
        fun x hx ↦ by simp only [fPI, Set.mem_Ioi.mp hx, ↓reduceIte]; rfl) hindep0 fun x hx ↦ ?_
    rw [show (cdf M.parallelIndepLaw : ℝ → ℝ) = fun y ↦ cdf μ y ^ 2 from funext hcdf_indep]
    exact ((hderiv_cdf x hx).pow 2).congr_deriv (by simp only [fPI, hx, ↓reduceIte]; ring)
  refine ⟨hpar_eq, hindep_eq, isLikelihoodRatioDominated_iff.mpr ⟨hf_nn', hg_nn', fun x y hxy ↦ ?_⟩⟩
  dsimp only [fPD, fPI]
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp only [hx, hy, ↓reduceIte, mul_zero,
    zero_mul, le_rfl]
  · have hdiff : (2 * (1 - θ) * cdf μ x + θ) * f x * (2 * cdf μ y * f y) -
        (2 * (1 - θ) * cdf μ y + θ) * f y * (2 * cdf μ x * f x) =
        2 * θ * (cdf μ y - cdf μ x) * f x * f y := by ring
    have hnn : 0 ≤ 2 * θ * (cdf μ y - cdf μ x) * f x * f y :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hθ.1)
        (sub_nonneg.mpr (monotone_cdf μ hxy))) (hf_nn x)) (hf_nn y)
    linarith

/-- **Counterexample to unguarded Theorem 3.16 (`main.tex` lines 552–566)**: for the Linear
Spearman copula with `θ = 1/2` and exponential marginals `X₁ ~ Exp(1)`, `X₂ ~ Exp(2)`, both
reversed hazard rates `μ₁` and `μ₂` are strictly antitone on `(0, ∞)`, yet `f_P^D / f_P^I`
strictly increases from `7/8` at `t = log 3` to `9/10` at `t = log 6`, so
`¬ IsLikelihoodRatioDominated f_P^D f_P^I`. -/
theorem not_theorem_3_12_exp_one_two :
    ∃ (M : DependentComponentModel 2) (fPD fPI : ℝ → ℝ),
      M.marginal 0 = expMeasure 1 ∧ M.marginal 1 = expMeasure 2 ∧
      M.copula = MultivariateCopula.equivBivariate.symm
        (linearSpearmanCopula (1 / 2) (by norm_num)) ∧
      StrictAntiOn (reversedHazardRate (M.marginal 0)) (Set.Ioi 0) ∧
      StrictAntiOn (reversedHazardRate (M.marginal 1)) (Set.Ioi 0) ∧
      M.parallelLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPD x)) ∧
      M.parallelIndepLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPI x)) ∧
      ¬ IsLikelihoodRatioDominated fPD fPI := by
  have hprob1 := isProbabilityMeasure_expMeasure one_pos
  have hprob2 := isProbabilityMeasure_expMeasure two_pos
  let M : DependentComponentModel 2 := ⟨![expMeasure 1, expMeasure 2],
    fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> exact expMeasure_Iio_zero,
    MultivariateCopula.equivBivariate.symm (linearSpearmanCopula (1 / 2) (by norm_num))⟩
  let fPD : ℝ → ℝ := fun x ↦
    if 0 < x then (1 / 2 : ℝ) * Real.exp (-x) * (2 + 2 * Real.exp (-x) - 3 * Real.exp (-2 * x))
    else 0
  let fPI : ℝ → ℝ := fun x ↦
    if 0 < x then Real.exp (-x) * (1 + 2 * Real.exp (-x) - 3 * Real.exp (-2 * x)) else 0
  have hrhr_exp (r : ℝ) (hr : 0 < r) :
      StrictAntiOn (reversedHazardRate (expMeasure r)) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have hval (z : ℝ) (hz : 0 < z) :
        reversedHazardRate (expMeasure r) z = r / (Real.exp (r * z) - 1) := by
      have hd : HasDerivAt (cdf (expMeasure r)) (r * Real.exp (-r * z)) z :=
        ((hasDerivAt_exp_neg_mul r z).const_sub 1).congr_deriv (by ring) |>.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
              exact cdf_expMeasure_of_nonneg hr (Set.mem_Ioi.mp ht).le)
      rw [reversedHazardRate_def, hd.deriv, cdf_expMeasure_of_nonneg hr hz.le,
        div_eq_div_iff (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne')
          (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hz)).ne')]
      have he : Real.exp (-r * z) * Real.exp (r * z) = 1 := by rw [← Real.exp_add]; simp
      calc r * Real.exp (-r * z) * (Real.exp (r * z) - 1)
          = r * (Real.exp (-r * z) * Real.exp (r * z)) - r * Real.exp (-r * z) := by ring
        _ = r * (1 - Real.exp (-r * z)) := by rw [he]; ring
    rw [hval x hx, hval y hy]
    exact div_lt_div_of_pos_left hr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hx)))
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hr)) 1)
  have hpar_cdf (x : ℝ) (hx : 0 ≤ x) : cdf M.parallelLaw x =
      (1 / 2 : ℝ) * (1 - Real.exp (-x)) * (1 - Real.exp (-2 * x)) +
        (1 / 2 : ℝ) * (1 - Real.exp (-x)) := by
    have hle : cdf (expMeasure 1) x ≤ cdf (expMeasure 2) x := by
      rw [cdf_expMeasure_of_nonneg one_pos hx, cdf_expMeasure_of_nonneg two_pos hx]
      linarith [Real.exp_le_exp.mpr (by linarith : -2 * x ≤ -1 * x)]
    rw [M.cdf_parallelLaw, MultivariateCopula.equivBivariate_symm_apply]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [linearSpearmanCopula_apply_nonneg_lt (θ := 1 / 2) (by norm_num) (by norm_num)
      (Subtype.coe_le_coe.mp (by simpa [coe_cdfUnit] using hle)), coe_cdfUnit, coe_cdfUnit,
      cdf_expMeasure_of_nonneg one_pos hx, cdf_expMeasure_of_nonneg two_pos hx]
    simp only [neg_one_mul]; ring
  have hindep_cdf (x : ℝ) (hx : 0 ≤ x) :
      cdf M.parallelIndepLaw x = (1 - Real.exp (-x)) * (1 - Real.exp (-2 * x)) := by
    rw [M.cdf_parallelIndepLaw, Fin.prod_univ_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one,
      cdf_expMeasure_of_nonneg one_pos hx, cdf_expMeasure_of_nonneg two_pos hx, neg_one_mul]
  have hfPD_nn (x : ℝ) : 0 ≤ fPD x := by
    dsimp only [fPD]; split_ifs with hx
    · have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp2 : Real.exp (-2 * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by nlinarith [Real.exp_pos (-2 * x)])
    · exact le_rfl
  have hfPI_nn (x : ℝ) : 0 ≤ fPI x := by
    dsimp only [fPI]; split_ifs with hx
    · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact mul_nonneg (Real.exp_pos _).le (by
        rw [hsq]
        nlinarith [Real.exp_pos (-x), mul_nonneg (Real.exp_pos (-x)).le (sub_nonneg.mpr h1)])
    · exact le_rfl
  have hpar0 : M.parallelLaw (Set.Iic 0) = 0 := by
    have hr : M.parallelLaw.real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, hpar_cdf 0 le_rfl]; norm_num
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right (measure_ne_top _ _)
  have hindep0 : M.parallelIndepLaw (Set.Iic 0) = 0 := by
    have hr : M.parallelIndepLaw.real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, hindep_cdf 0 le_rfl]; norm_num
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right (measure_ne_top _ _)
  have hpar_eq : M.parallelLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPD x)) := by
    refine measure_eq_withDensity_of_hasDerivAt_cdf
      (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const) hfPD_nn
      (fun x hx ↦ by simp only [fPD, not_lt.mpr hx, ↓reduceIte])
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x) *
        (2 + 2 * Real.exp (-x) - 3 * Real.exp (-2 * x))).continuousOn.congr
        fun x hx ↦ by simp only [fPD, Set.mem_Ioi.mp hx, ↓reduceIte]) hpar0 fun x hx ↦ ?_
    have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using hasDerivAt_exp_neg_mul 1 x
    have hsq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    refine ((((he1.const_sub 1).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_exp_neg_mul 2 x).const_sub 1)).add
      ((he1.const_sub 1).const_mul (1 / 2 : ℝ))).congr_deriv
      (by simp only [fPD, hx, ↓reduceIte]; linarith [hsq]) |>.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
          exact hpar_cdf t (Set.mem_Ioi.mp ht).le)
  have hindep_eq : M.parallelIndepLaw = volume.withDensity (fun x ↦ ENNReal.ofReal (fPI x)) := by
    refine measure_eq_withDensity_of_hasDerivAt_cdf
      (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const) hfPI_nn
      (fun x hx ↦ by simp only [fPI, not_lt.mpr hx, ↓reduceIte])
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x) *
        (1 + 2 * Real.exp (-x) - 3 * Real.exp (-2 * x))).continuousOn.congr
        fun x hx ↦ by simp only [fPI, Set.mem_Ioi.mp hx, ↓reduceIte]) hindep0 fun x hx ↦ ?_
    have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using hasDerivAt_exp_neg_mul 1 x
    have hsq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    refine ((he1.const_sub 1).mul ((hasDerivAt_exp_neg_mul 2 x).const_sub 1)).congr_deriv
      (by simp only [fPI, hx, ↓reduceIte]; linarith [hsq]) |>.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
          exact hindep_cdf t (Set.mem_Ioi.mp ht).le)
  refine ⟨M, fPD, fPI, rfl, rfl, rfl, by simpa [M] using hrhr_exp 1 one_pos,
    by simpa [M] using hrhr_exp 2 two_pos, hpar_eq, hindep_eq, fun hlr ↦ ?_⟩
  let x₀ : ℝ := Real.log 3; let y₀ : ℝ := Real.log 6
  have hx1 : Real.exp (-x₀) = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hx2 : Real.exp (-2 * x₀) = 1 / 9 := by
    rw [show -2 * x₀ = (-x₀) + (-x₀) by ring, Real.exp_add, hx1]; norm_num
  have hy1 : Real.exp (-y₀) = 1 / 6 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hy2 : Real.exp (-2 * y₀) = 1 / 36 := by
    rw [show -2 * y₀ = (-y₀) + (-y₀) by ring, Real.exp_add, hy1]; norm_num
  have hx2' : Real.exp (-2 * Real.log 3) = 1 / 9 := by simpa [x₀] using hx2
  have hy2' : Real.exp (-2 * Real.log 6) = 1 / 36 := by simpa [y₀] using hy2
  have hbad := hlr.mul_le_mul
    (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 6))
  simp only [fPD, fPI, Real.log_pos (by norm_num : (1 : ℝ) < 3),
    Real.log_pos (by norm_num : (1 : ℝ) < 6), ↓reduceIte] at hbad
  rw [show -Real.log 3 = -x₀ from rfl, show -Real.log 6 = -y₀ from rfl,
    hx1, hy1, hx2', hy2'] at hbad
  norm_num at hbad

/-- **Counterexample to the Section 3.11 MRL claim (`main.tex` line 550)**: for `θ = 1`
(comonotonic `linearSpearmanCopula 1 = frechetUpper`) with `X₁ ~ Exp(1)` and `X₂ ~ Exp(10)`,
`T_P^D` has law `Exp(1)` so `mrl T_P^D 1 = 1 > mrl T_P^I 1`, contradicting `T_P^D ≤_mrl T_P^I`. -/
theorem not_mrlOrderLe_linearSpearman_exp_one_ten :
    ∃ (M : DependentComponentModel 2),
      M.marginal 0 = expMeasure 1 ∧ M.marginal 1 = expMeasure 10 ∧
      M.copula = MultivariateCopula.equivBivariate.symm
        (linearSpearmanCopula 1 (by norm_num)) ∧
      ¬ MrlOrderLe M.parallelLaw M.parallelIndepLaw := by
  have hprob1 := isProbabilityMeasure_expMeasure one_pos
  have hprob10 := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 10)
  let M : DependentComponentModel 2 := ⟨![expMeasure 1, expMeasure 10],
    fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> exact expMeasure_Iio_zero,
    MultivariateCopula.equivBivariate.symm (linearSpearmanCopula 1 (by norm_num))⟩
  have hlaw_par : M.parallelLaw = expMeasure 1 := by
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    have hr : M.parallelLaw.real (Set.Iic t) = (expMeasure 1).real (Set.Iic t) := by
      rw [← cdf_eq_real, ← cdf_eq_real, M.cdf_parallelLaw,
        MultivariateCopula.equivBivariate_symm_apply,
        linearSpearmanCopula_apply_nonneg (θ := 1) (by norm_num) (by norm_num),
        sub_self, zero_mul, zero_add, one_mul, coe_cdfUnit, coe_cdfUnit]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hle : cdf (expMeasure 1) t ≤ cdf (expMeasure 10) t := by
        rcases le_or_gt 0 t with ht | ht
        · rw [cdf_expMeasure_of_nonneg one_pos ht, cdf_expMeasure_of_nonneg (by norm_num) ht]
          simp only [neg_mul, one_mul]
          linarith [Real.exp_le_exp.mpr (by linarith : -(10 * t) ≤ -t)]
        · have h1 := survivalFun_expMeasure_of_neg one_pos ht
          have h10 := survivalFun_expMeasure_of_neg (by norm_num : (0 : ℝ) < 10) ht
          rw [survivalFun_def] at h1 h10; linarith
      exact min_eq_left hle
    rw [← ofReal_measureReal, hr, ofReal_measureReal]
  have hsurv_indep : ∀ t ≥ 0,
      survivalFun M.parallelIndepLaw t =
        Real.exp (-t) + Real.exp (-10 * t) - Real.exp (-11 * t) := fun t ht ↦ by
    rw [M.survivalFun_parallelIndepLaw, Fin.prod_univ_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one,
      cdf_expMeasure_of_nonneg one_pos ht,
      cdf_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 10) ht, neg_one_mul]
    have hprod : Real.exp (-t) * Real.exp (-10 * t) = Real.exp (-11 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [hprod]
  refine ⟨M, rfl, rfl, rfl, fun hmrl ↦ ?_⟩
  rw [mrlOrderLe_iff] at hmrl
  have hpar_pos : 0 < survivalFun M.parallelLaw 1 := by
    rw [hlaw_par, survivalFun_expMeasure_of_nonneg one_pos zero_le_one]; exact Real.exp_pos _
  have hsurv_pos : 0 < survivalFun M.parallelIndepLaw 1 := by
    rw [hsurv_indep 1 zero_le_one]
    linarith [Real.exp_pos (-1 : ℝ), Real.exp_lt_exp.mpr (by norm_num : (-11 : ℝ) * 1 < -10 * 1)]
  have hle_mrl := (hmrl 1 zero_le_one hpar_pos).2
  have hmrl_par : meanResidualLife M.parallelLaw 1 = 1 := by
    rw [hlaw_par, meanResidualLife_expMeasure one_pos zero_le_one, inv_one]
  have hint_eq : ∫ t in Set.Ioi (1 : ℝ), survivalFun M.parallelIndepLaw t =
      Real.exp (-1) + Real.exp (-10) / 10 - Real.exp (-11) / 11 := by
    have hcongr : Set.EqOn (survivalFun M.parallelIndepLaw)
        (fun t ↦ Real.exp (-1 * t) + Real.exp (-10 * t) - Real.exp (-11 * t)) (Set.Ioi 1) :=
      fun t ht ↦ by
        simpa [neg_one_mul] using hsurv_indep t (zero_le_one.trans (Set.mem_Ioi.mp ht).le)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hI1 := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
    have hI10 := integrableOn_exp_mul_Ioi (by norm_num : (-10 : ℝ) < 0) 1
    have hI11 := integrableOn_exp_mul_Ioi (by norm_num : (-11 : ℝ) < 0) 1
    have hsub :
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-1 * t) + Real.exp (-10 * t) - Real.exp (-11 * t) =
          (∫ t in Set.Ioi (1 : ℝ), Real.exp (-1 * t) + Real.exp (-10 * t)) -
            ∫ t in Set.Ioi (1 : ℝ), Real.exp (-11 * t) := integral_sub (hI1.add hI10) hI11
    have hadd : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-1 * t) + Real.exp (-10 * t) =
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-1 * t)) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-10 * t) := integral_add hI1 hI10
    rw [hsub, hadd, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1,
      integral_exp_mul_Ioi (by norm_num : (-10 : ℝ) < 0) 1,
      integral_exp_mul_Ioi (by norm_num : (-11 : ℝ) < 0) 1]
    simp only [mul_one]; ring
  have hmrl_indep_lt : meanResidualLife M.parallelIndepLaw 1 < 1 := by
    rw [meanResidualLife_def, hint_eq, hsurv_indep 1 zero_le_one]; simp only [mul_one]
    rw [div_lt_one (by simpa [hsurv_indep 1 zero_le_one, mul_one] using hsurv_pos)]
    have h11 : Real.exp (-11 : ℝ) = Real.exp (-10 : ℝ) * Real.exp (-1 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
    nlinarith [Real.exp_pos (-10 : ℝ)]
  linarith

/-- **Branch-range discrepancy in equation `(linear)` (`main.tex` line 535)**: the paper prints
`-1 ≤ θ ≤ 1` (instead of `-1 ≤ θ ≤ 0`) on the `(1 + θ) u₁ u₂` branch (`u₁ + u₂ < 1`), which
conflicts with the `0 ≤ θ ≤ 1` branch (`u₁ u₂ + θ u₂ (1 - u₁)`) at `θ = 1/2`, `u₁ = u₂ = 1/4`. -/
theorem linearSpearman_pos_branch_inconsistent :
    let u₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let u₂ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    (u₁ : ℝ) + u₂ < 1 ∧
      linearSpearmanCopula (1 / 2) (by norm_num) u₁ u₂ ≠
        (1 + (1 / 2 : ℝ)) * ((u₁ : ℝ) * u₂) := by
  refine ⟨by norm_num, ?_⟩
  rw [linearSpearmanCopula_apply_nonneg (θ := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

end LinearSpearman

end Papers.arxiv_2503_21286
