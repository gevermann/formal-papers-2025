module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2502_15984.SpecialFunctions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gamma Ratio Asymptotics, Tail Expansions, and AM–GM Parameter Optimization

Establishes the asymptotic special-function lemmas from Section 2, Section 5, and Appendix B of
`arXiv:2502.15984`:
1. **Gamma ratio asymptotics**: $\lim_{n \to \infty} \frac{\Gamma(n+a)}{\Gamma(n+b)\,n^{a-b}} = 1$
   for all $a, b \in \mathbb{R}$, together with $(-1)^m \binom{1/2}{m} \sim -\frac{1}{2\sqrt{\pi}}
   m^{-3/2}$ as $m \to \infty$.
2. **Asymptotic tail expansions**: for every $0 < \alpha < 2$
   and $d \ge 0$, explicit $\mathcal{O}(M^{-(1+\alpha/2)})$ and $\mathcal{O}(M^{-(1+(d+\alpha)/2)})$
   expansions for $\sum_{m=2M}^\infty \frac{-(-\alpha/2)_m}{m!}$ and
   $\sum_{r=M}^\infty \frac{-(-\alpha/2)_{2r}}{(2r)!}\,\frac{(1/2)_r}{((d+1)/2)_r}$.
3. **Strict parameter optimization**: $c \mapsto (c - \beta)\,c^{-(1+\gamma)}$ on $[\beta, \infty)$
   attains its unique global maximum at $c^* = \beta(1 + 1/\gamma)$.

## Main declarations

* `Papers.arxiv_2502_15984.tendsto_gamma_add_div_gamma_add`,
  `Papers.arxiv_2502_15984.tendsto_binomCoeff_one_asymp`.
* `Papers.arxiv_2502_15984.sum_asymptotics_alpha_first`,
  `Papers.arxiv_2502_15984.sum_asymptotics_alpha_second`.
* `Papers.arxiv_2502_15984.sub_div_rpow_le_max`,
  `Papers.arxiv_2502_15984.sub_div_rpow_eq_max_iff`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  `\label{eq:coef}`,
  Appendix `\label{app:proof.lem:sum.asymptotics.alpha}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open Set Filter Asymptotics
open scoped Nat Topology

/-! ### Section 1: Gamma ratio asymptotics -/

private lemma tendsto_gamma_add_div_gamma_succ_of_pos {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + 1) * (n : ℝ) ^ (a - 1)))
      atTop (𝓝 1) := by
  have hGseq := Real.GammaSeq_tendsto_Gamma a
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hprod : ∀ n : ℕ, ∏ j ∈ Finset.range (n + 1), (a + (j : ℝ)) =
      ((n : ℝ) + a) * Real.Gamma ((n : ℝ) + a) / Real.Gamma a := by
    intro n
    have hp : ∏ j ∈ Finset.range (n + 1), (a + (j : ℝ)) = pochhammer a (n + 1) := by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, ih, pochhammer_succ a (k + 1), mul_comm]
    rw [hp, pochhammer_eq_gamma_div_gamma (n + 1) (fun k _ ↦ by positivity) hGa,
      Nat.cast_succ, show a + ((n : ℝ) + 1) = ((n : ℝ) + a) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  have hratio : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + a)) * Real.Gamma a / Real.GammaSeq a n)
      atTop (𝓝 1) := by
    have hn_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + a)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 + a / (n : ℝ))⁻¹) atTop (𝓝 ((1 + 0 : ℝ)⁻¹)) :=
        (tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hnum := hn_div.mul_const (Real.Gamma a)
    rw [one_mul] at hnum
    have hq := hnum.div hGseq hGa
    rwa [div_self hGa] at hq
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hna_pos : 0 < (n : ℝ) + a := by positivity
  have hGna : Real.Gamma ((n : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos hna_pos).ne'
  dsimp only [Real.GammaSeq]
  rw [hprod n, Real.Gamma_nat_eq_factorial,
    show (n : ℝ) ^ a = (n : ℝ) * (n : ℝ) ^ (a - 1) by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hn_pos, Real.rpow_one]]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrp : (n : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hGa, hGna, hfac, hrp, hn_pos.ne', hna_pos.ne']

private lemma gamma_add_nat_eq_prod_mul {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = (∏ j ∈ Finset.range k, (x + (j : ℝ))) * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [Nat.cast_succ, show x + ((m : ℝ) + 1) = (x + (m : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by positivity), ihm, Finset.prod_range_succ]
    ring

private lemma tendsto_prod_one_add_div (a : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range k, (1 + (a + (j : ℝ)) / (n : ℝ))) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ m ihm =>
    simp_rw [Finset.prod_range_succ]
    have hfactor : Tendsto (fun n : ℕ ↦ 1 + (a + (m : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (a + (m : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    simpa using ihm.mul hfactor

private lemma tendsto_gamma_add_div_gamma_succ (a : ℝ) :
    Tendsto
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + 1) * (n : ℝ) ^ (a - 1)))
      atTop (𝓝 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  have hak : 0 < a + (k : ℝ) := by linarith
  have hbase := tendsto_gamma_add_div_gamma_succ_of_pos hak
  have hpoly := tendsto_prod_one_add_div a k
  have hquot := hbase.div hpoly one_ne_zero
  rw [div_one] at hquot
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (-a))
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  dsimp only [Pi.div_apply]
  have hn_gt : max 1 (-a) < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_of_max_le_left hn_gt.le)
  have hlt_a : -a < (n : ℝ) := lt_of_le_of_lt (le_max_right 1 (-a)) hn_gt
  have hna_pos : 0 < (n : ℝ) + a := by linarith
  have hstep : Real.Gamma ((n : ℝ) + (a + (k : ℝ))) =
      (∏ j ∈ Finset.range k, ((n : ℝ) + a + (j : ℝ))) * Real.Gamma ((n : ℝ) + a) := by
    rw [← add_assoc]
    exact gamma_add_nat_eq_prod_mul hna_pos k
  have hp_scale : ∏ j ∈ Finset.range k, (1 + (a + (j : ℝ)) / (n : ℝ)) =
      (∏ j ∈ Finset.range k, ((n : ℝ) + a + (j : ℝ))) / (n : ℝ) ^ k := by
    have hpow : (n : ℝ) ^ k = ∏ _j ∈ Finset.range k, (n : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hn_pos.ne']
    ring
  have hpow_ne : ∏ j ∈ Finset.range k, ((n : ℝ) + a + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hrp : (n : ℝ) ^ (a + (k : ℝ) - 1) = (n : ℝ) ^ (a - 1) * (n : ℝ) ^ k := by
    rw [show a + (k : ℝ) - 1 = (a - 1) + (k : ℝ) by ring, Real.rpow_add hn_pos,
      Real.rpow_natCast]
  have hGn1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hnk : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ hn_pos.ne'
  have hna1 : (n : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [hstep, hp_scale, hrp]
  field_simp [hpow_ne, hGn1, hnk, hna1]

/-- Asymptotic behavior of a ratio of Gamma functions:
$$\lim_{n \to \infty} \frac{\Gamma(n + a)}{\Gamma(n + b)\,n^{a - b}} = 1.$$ -/
theorem tendsto_gamma_add_div_gamma_add (a b : ℝ) :
    Tendsto
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + b) * (n : ℝ) ^ (a - b)))
      atTop (𝓝 1) := by
  have hquot := (tendsto_gamma_add_div_gamma_succ a).div
    (tendsto_gamma_add_div_gamma_succ b) one_ne_zero
  rw [div_one] at hquot
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (-b))
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  dsimp only [Pi.div_apply]
  have hn_gt : max 1 (-b) < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_of_max_le_left hn_gt.le)
  have hlt_b : -b < (n : ℝ) := lt_of_le_of_lt (le_max_right 1 (-b)) hn_gt
  have hnb_pos : 0 < (n : ℝ) + b := by linarith
  have hGnb : Real.Gamma ((n : ℝ) + b) ≠ 0 := (Real.Gamma_pos_of_pos hnb_pos).ne'
  have hGn1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hrpa : (n : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hrpb : (n : ℝ) ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hrpab : (n : ℝ) ^ (a - b) = (n : ℝ) ^ (a - 1) / (n : ℝ) ^ (b - 1) := by
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  rw [hrpab]
  field_simp [hGnb, hGn1, hrpa, hrpb]

/-- Asymptotic coefficient law $(-1)^m \binom{1/2}{m} \sim -\frac{1}{2\sqrt{\pi}} m^{-3/2}$ as
$m \to \infty$. -/
theorem tendsto_binomCoeff_one_asymp :
    Tendsto
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * Ring.choose (1 / 2 : ℝ) m) /
          (-(1 / (2 * Real.sqrt Real.pi)) * (1 / (m : ℝ) ^ ((3 : ℝ) / 2))))
      atTop (𝓝 1) := by
  have hg := tendsto_gamma_add_div_gamma_add (-1 / 2 : ℝ) 1
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [neg_one_pow_mul_choose_half_eq_neg_binomCoeff, binomCoeff_one_eq_gamma hm,
    show (m : ℝ) - 1 / 2 = (m : ℝ) + (-1 / 2 : ℝ) by ring,
    show (-1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hm_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGm1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hrp : (m : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  field_simp [hpi, hGm1, hrp]

/-! ### Section 2: Quantitative tail expansions -/

private lemma one_add_rpow_le_one_add_mul {β u : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hu : -1 < u) :
    (1 + u) ^ β ≤ 1 + β * u := by
  have h := Real.geom_mean_le_arith_mean2_weighted hβ0 (by linarith : 0 ≤ 1 - β)
    (by linarith : 0 ≤ 1 + u) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at h
  linarith

private lemma exists_gamma_sub_div_gamma_approx {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      |Real.Gamma ((K : ℝ) - β) / Real.Gamma (K : ℝ) - (K : ℝ) ^ (-β)| ≤
        C / (K : ℝ) ^ (1 + β) := by
  let q : ℕ → ℝ := fun K ↦ (K : ℝ) ^ β * (Real.Gamma ((K : ℝ) - β) / Real.Gamma (K : ℝ))
  have hq_pos : ∀ K : ℕ, 1 ≤ K → 0 < q K := by
    intro K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  have hq_tendsto : Tendsto q atTop (𝓝 1) := by
    have hg := tendsto_gamma_add_div_gamma_add (-β) 0
    refine hg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    dsimp only [q]
    rw [add_zero, show (K : ℝ) + -β = (K : ℝ) - β by ring, sub_zero, Real.rpow_neg hK_pos.le]
    have hGK : Real.Gamma (K : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hK_pos).ne'
    have hrp : (K : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
    field_simp [hGK, hrp]
  have hq_step : ∀ K : ℕ, 1 ≤ K →
      q (K + 1) = (1 + 1 / (K : ℝ)) ^ β * (1 - β / (K : ℝ)) * q K := by
    intro K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_pos : 0 < (K : ℝ) := by linarith
    dsimp only [q]
    rw [Nat.cast_succ, show (K : ℝ) + 1 - β = ((K : ℝ) - β) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one hK_pos.ne',
      show ((K : ℝ) + 1) ^ β = ((K : ℝ) * (1 + 1 / (K : ℝ))) ^ β by
        congr 1; field_simp [hK_pos.ne'],
      Real.mul_rpow hK_pos.le (by positivity)]
    have hGK : Real.Gamma (K : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hK_pos).ne'
    field_simp [hGK, hK_pos.ne']
  have hq_anti : ∀ K : ℕ, 1 ≤ K → q (K + 1) ≤ q K := by
    intro K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_pos : 0 < (K : ℝ) := by linarith
    have hu_gt : (-1 : ℝ) < 1 / (K : ℝ) := lt_trans (by norm_num : (-1 : ℝ) < 0) (by positivity)
    rw [hq_step K hK]
    have hub := one_add_rpow_le_one_add_mul hβ0.le hβ1.le hu_gt
    have h1sub : 0 ≤ 1 - β / (K : ℝ) := by
      rw [sub_nonneg, div_le_one hK_pos]; linarith
    have hprod : (1 + 1 / (K : ℝ)) ^ β * (1 - β / (K : ℝ)) ≤ 1 := by
      calc (1 + 1 / (K : ℝ)) ^ β * (1 - β / (K : ℝ))
          ≤ (1 + β * (1 / (K : ℝ))) * (1 - β / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hub h1sub
        _ = 1 - (β / (K : ℝ)) ^ 2 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg (β / (K : ℝ))]
    exact mul_le_of_le_one_left (hq_pos K hK).le hprod
  have hq_le_q1 : ∀ K : ℕ, 1 ≤ K → q K ≤ q 1 := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hq_anti m hm).trans ih
  have hq_ge_one : ∀ K : ℕ, 1 ≤ K → 1 ≤ q K := by
    intro K hK
    refine le_of_tendsto' (hq_tendsto.comp (tendsto_add_atTop_nat K)) fun n ↦ ?_
    dsimp only [Function.comp_apply]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + K = m + K + 1 by omega]
      exact (hq_anti (m + K) (by omega)).trans ih
  have hq_diff : ∀ K : ℕ, 2 ≤ K →
      q K - q (K + 1) ≤ β * q 1 * (1 / ((K : ℝ) - 1) - 1 / (K : ℝ)) := by
    intro K hK
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_pos : 0 < (K : ℝ) := by linarith
    set u : ℝ := 1 / (K : ℝ)
    have hu_pos : 0 < u := div_pos one_pos hK_pos
    have hv_lt : -(u / (1 + u)) > -1 := by
      rw [gt_iff_lt, neg_lt_neg_iff, div_lt_one (by positivity)]; linarith
    have hinv_ub := one_add_rpow_le_one_add_mul hβ0.le hβ1.le hv_lt
    have h1v : 1 + -(u / (1 + u)) = (1 + u)⁻¹ := by
      field_simp [(by positivity : 1 + u ≠ 0)]; ring
    rw [h1v, Real.inv_rpow (by positivity)] at hinv_ub
    have hlb : (1 + u) / (1 + (1 - β) * u) ≤ (1 + u) ^ β := by
      have h1 : ((1 + u) ^ β)⁻¹ ≤ (1 + (1 - β) * u) / (1 + u) := by
        convert hinv_ub using 1
        field_simp [(by positivity : 1 + u ≠ 0)]; ring
      have hp1 : 0 < (1 + u) ^ β := Real.rpow_pos_of_pos (by positivity) _
      rw [div_le_iff₀ (by positivity)]
      rw [inv_eq_one_div, div_le_div_iff₀ hp1 (by positivity), one_mul] at h1
      linarith
    have h1bu : 0 ≤ 1 - β * u := by
      dsimp only [u]; rw [sub_nonneg, mul_one_div, div_le_one hK_pos]; linarith
    have hprod_lb : 1 - β * u ^ 2 ≤ (1 + u) ^ β * (1 - β * u) := by
      calc 1 - β * u ^ 2
          ≤ ((1 + u) * (1 - β * u)) / (1 + (1 - β) * u) := by
            rw [le_div_iff₀ (by positivity)]
            have hnn : 0 ≤ (1 - β) * β * u ^ 3 := by positivity
            nlinarith
        _ = ((1 + u) / (1 + (1 - β) * u)) * (1 - β * u) := by ring
        _ ≤ (1 + u) ^ β * (1 - β * u) := mul_le_mul_of_nonneg_right hlb h1bu
    have hstep := hq_step K (by omega)
    have hqK_pos := hq_pos K (by omega)
    have hd1 : q K - q (K + 1) ≤ β * u ^ 2 * q K := by
      rw [hstep]
      have hmul := mul_le_mul_of_nonneg_right hprod_lb hqK_pos.le
      dsimp only [u] at hmul ⊢
      rw [show β / (K : ℝ) = β * (1 / (K : ℝ)) by ring]
      linarith
    have hu2 : u ^ 2 ≤ 1 / ((K : ℝ) - 1) - 1 / (K : ℝ) := by
      dsimp only [u]
      rw [div_sub_div _ _ (by linarith) hK_pos.ne', one_mul, mul_one,
        show (K : ℝ) - ((K : ℝ) - 1) = 1 by ring, pow_two, one_div_mul_one_div_rev,
        one_div_le_one_div (by positivity) (by nlinarith)]
      nlinarith
    have hq1_pos := hq_pos 1 le_rfl
    calc q K - q (K + 1)
        ≤ β * u ^ 2 * q K := hd1
      _ ≤ β * (1 / ((K : ℝ) - 1) - 1 / (K : ℝ)) * q 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hu2 hβ0.le) (hq_le_q1 K (by omega))
            hqK_pos.le ?_
          exact mul_nonneg hβ0.le (by linarith [sq_nonneg u])
      _ = β * q 1 * (1 / ((K : ℝ) - 1) - 1 / (K : ℝ)) := by ring
  have hq1_pos := hq_pos 1 le_rfl
  have hq_ub2 : ∀ K : ℕ, 2 ≤ K → q K ≤ 1 + 2 * β * q 1 / (K : ℝ) := by
    intro K hK
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have htend_n : Tendsto (fun n : ℕ ↦ q K - q (n + K)) atTop (𝓝 (q K - 1)) :=
      tendsto_const_nhds.sub (hq_tendsto.comp (tendsto_add_atTop_nat K))
    have hle_n : ∀ n : ℕ, q K - q (n + K) ≤ β * q 1 / ((K : ℝ) - 1) := by
      intro n
      have htel : q K - q (n + K) ≤
          β * q 1 * (1 / ((K : ℝ) - 1) - 1 / (((n + K : ℕ) : ℝ) - 1)) := by
        induction n with
        | zero => simp
        | succ m ih =>
          have hd := hq_diff (m + K) (by omega)
          rw [show m + 1 + K = m + K + 1 by omega]
          have hcast : ((m + K + 1 : ℕ) : ℝ) - 1 = ((m + K : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]
          linarith
      have hpos_tail : 0 ≤ β * q 1 * (1 / (((n + K : ℕ) : ℝ) - 1)) := by
        refine mul_nonneg (mul_nonneg hβ0.le hq1_pos.le) (div_nonneg zero_le_one ?_)
        have : (2 : ℝ) ≤ (n + K : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + K)
        linarith
      rw [mul_sub, mul_one_div] at htel
      linarith
    have hlim_le : q K - 1 ≤ β * q 1 / ((K : ℝ) - 1) :=
      le_of_tendsto' htend_n hle_n
    have h2K : β * q 1 / ((K : ℝ) - 1) ≤ 2 * β * q 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hbq : 0 ≤ β * q 1 := mul_nonneg hβ0.le hq1_pos.le
      nlinarith
    linarith
  let C : ℝ := max (q 1) (2 * β * q 1) + 1
  have hC_pos : 0 < C := by
    have : 0 < max (q 1) (2 * β * q 1) := lt_of_lt_of_le hq1_pos (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun K hK ↦ ?_⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hqK_bound : q K - 1 ≤ C / (K : ℝ) := by
    rcases eq_or_lt_of_le hK with rfl | hK2
    · rw [Nat.cast_one, div_one]
      have : q 1 ≤ C := le_trans (le_max_left _ _) (by dsimp only [C]; linarith)
      linarith
    · have hub := hq_ub2 K hK2
      have hle_C : 2 * β * q 1 / (K : ℝ) ≤ C / (K : ℝ) :=
        div_le_div_of_nonneg_right
          (le_trans (le_max_right _ _) (by dsimp only [C]; linarith)) hK_pos.le
      linarith
  have hq_nn : 0 ≤ q K - 1 := sub_nonneg.mpr (hq_ge_one K hK)
  have hid : Real.Gamma ((K : ℝ) - β) / Real.Gamma (K : ℝ) - (K : ℝ) ^ (-β) =
      (q K - 1) * (K : ℝ) ^ (-β) := by
    dsimp only [q]
    rw [sub_mul, one_mul, mul_comm _ ((K : ℝ) ^ (-β)), ← mul_assoc, ← Real.rpow_add hK_pos,
      neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hid, abs_of_nonneg (mul_nonneg hq_nn (Real.rpow_pos_of_pos hK_pos _).le)]
  calc (q K - 1) * (K : ℝ) ^ (-β)
      ≤ (C / (K : ℝ)) * (K : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right hqK_bound (Real.rpow_pos_of_pos hK_pos _).le
    _ = C / (K : ℝ) ^ (1 + β) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hK_pos,
          show (-1 : ℝ) + -β = -(1 + β) by ring, Real.rpow_neg hK_pos.le, ← div_eq_mul_inv]

/-- First asymptotic tail expansion: for $0 < \alpha < 2$,
$$\sum_{m=2M}^\infty \frac{-(-\alpha/2)_m}{m!}
  = \frac{2^{-\alpha/2}}{\Gamma(1 - \alpha/2)} \frac{1}{M^{\alpha/2}}
    + \mathcal{O}\!\left(\frac{1}{M^{1 + \alpha/2}}\right) \quad \text{as } M \to \infty.$$ -/
theorem sum_asymptotics_alpha_first {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (fun M : ℕ ↦
      (∑' k : ℕ, binomCoeff α (2 * M + k)) -
        ((2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)) * (1 / (M : ℝ) ^ (α / 2)))
      =O[atTop] (fun M : ℕ ↦ 1 / (M : ℝ) ^ (1 + α / 2)) := by
  obtain ⟨C, _, hC⟩ := exists_gamma_sub_div_gamma_approx (β := α / 2)
    (by linarith) (by linarith)
  have hG_pos : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [isBigO_iff]
  refine ⟨C / ((2 : ℝ) ^ (1 + α / 2) * Real.Gamma (1 - α / 2)), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [tsum_binomCoeff_from hα0 hα2 (by omega : 1 ≤ 2 * M), binomTailTerm_def]
  have happrox := hC (2 * M) (by omega)
  have h2M_rpow : ((2 * M : ℕ) : ℝ) ^ (-(α / 2)) =
      (2 : ℝ) ^ (-α / 2) * (1 / (M : ℝ) ^ (α / 2)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show -α / 2 = -(α / 2) by ring,
      Real.mul_rpow two_pos.le hM_pos.le, Real.rpow_neg hM_pos.le, one_div]
  have h2M_den : ((2 * M : ℕ) : ℝ) ^ (1 + α / 2) =
      (2 : ℝ) ^ (1 + α / 2) * (M : ℝ) ^ (1 + α / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hM_pos.le]
  have hrew : Real.Gamma (((2 * M : ℕ) : ℝ) - α / 2) /
        (Real.Gamma (1 - α / 2) * Real.Gamma ((2 * M : ℕ) : ℝ)) -
        ((2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)) * (1 / (M : ℝ) ^ (α / 2)) =
      (Real.Gamma (((2 * M : ℕ) : ℝ) - α / 2) / Real.Gamma ((2 * M : ℕ) : ℝ) -
        ((2 * M : ℕ) : ℝ) ^ (-(α / 2))) / Real.Gamma (1 - α / 2) := by
    rw [h2M_rpow]
    field_simp [hG_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew, abs_div, abs_of_pos hG_pos,
    abs_of_pos (div_pos one_pos (Real.rpow_pos_of_pos hM_pos _))]
  calc |Real.Gamma (((2 * M : ℕ) : ℝ) - α / 2) / Real.Gamma ((2 * M : ℕ) : ℝ) -
          ((2 * M : ℕ) : ℝ) ^ (-(α / 2))| / Real.Gamma (1 - α / 2)
      ≤ (C / ((2 * M : ℕ) : ℝ) ^ (1 + α / 2)) / Real.Gamma (1 - α / 2) :=
        div_le_div_of_nonneg_right happrox hG_pos.le
    _ = (C / ((2 : ℝ) ^ (1 + α / 2) * Real.Gamma (1 - α / 2))) *
          (1 / (M : ℝ) ^ (1 + α / 2)) := by
        rw [h2M_den]
        ring

private lemma exists_pochhammer_half_div_approx (d : ℕ) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      |pochhammer (1 / 2) M / pochhammer (((d : ℝ) + 1) / 2) M -
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
            (1 / (M : ℝ) ^ ((d : ℝ) / 2))| ≤
        C / (M : ℝ) ^ (1 + (d : ℝ) / 2) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      refine ⟨1, zero_lt_one, fun M hM ↦ ?_⟩
      have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [Nat.cast_zero, zero_add, div_self (pochhammer_pos (by norm_num) M).ne',
        Real.Gamma_one_half_eq, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne',
        zero_div, Real.rpow_zero, div_one, one_mul, sub_self, abs_zero]
      positivity
    | 1 =>
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_gamma_sub_div_gamma_approx (β := 1 / 2)
        (by norm_num) (by norm_num)
      refine ⟨(C₁ + 1) / Real.sqrt Real.pi, by positivity, fun M hM ↦ ?_⟩
      have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
      have hM1_pos : 0 < (M : ℝ) + 1 := by positivity
      have hpoch : pochhammer (1 / 2) M / pochhammer 1 M =
          (1 / Real.sqrt Real.pi) *
            (Real.Gamma (((M + 1 : ℕ) : ℝ) - 1 / 2) / Real.Gamma ((M + 1 : ℕ) : ℝ)) := by
        rw [pochhammer_eq_gamma_div_gamma M (fun k _ ↦ by positivity)
            (Real.Gamma_pos_of_pos (by norm_num)).ne',
          pochhammer_eq_gamma_div_gamma M (fun k _ ↦ by positivity)
            (Real.Gamma_pos_of_pos zero_lt_one).ne',
          Real.Gamma_one_half_eq, Real.Gamma_one, div_one, Nat.cast_succ,
          show (M : ℝ) + 1 - 1 / 2 = 1 / 2 + (M : ℝ) by ring,
          show 1 + (M : ℝ) = (M : ℝ) + 1 by ring]
        ring
      rw [Nat.cast_one, show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, hpoch]
      have happ := hC₁ (M + 1) (by omega)
      have hdiff_rpow : |((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / (M : ℝ) ^ ((1 : ℝ) / 2)| ≤
          1 / (M : ℝ) ^ (1 + (1 : ℝ) / 2) := by
        rw [Nat.cast_succ, Real.rpow_neg hM1_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          inv_eq_one_div, abs_of_nonpos (sub_nonpos.mpr
            (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hM_pos)
              (Real.sqrt_le_sqrt (by linarith)))), neg_sub]
        have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
        have hsM1 : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr hM1_pos
        have hsum_pos : 0 < Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ) := by positivity
        have hconj : 1 / Real.sqrt (M : ℝ) - 1 / Real.sqrt ((M : ℝ) + 1) =
            1 / ((Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) *
              (Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) + 1))) := by
          have hdiff_sq : (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
              (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) = 1 := by
            calc (Real.sqrt ((M : ℝ) + 1) - Real.sqrt (M : ℝ)) *
                    (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ))
                = Real.sqrt ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) -
                    Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := by ring
              _ = ((M : ℝ) + 1) - (M : ℝ) := by
                    rw [Real.mul_self_sqrt hM1_pos.le, Real.mul_self_sqrt hM_pos.le]
              _ = 1 := by ring
          field_simp [hsM.ne', hsM1.ne', hsum_pos.ne']
          linarith
        rw [hconj, show (M : ℝ) ^ (1 + (1 : ℝ) / 2) = (M : ℝ) * Real.sqrt (M : ℝ) by
          rw [Real.rpow_add hM_pos, Real.rpow_one, Real.sqrt_eq_rpow]]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle_s : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsqM := Real.mul_self_sqrt hM_pos.le
        have hprod_ge : (M : ℝ) ≤ Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) + 1) := by
          calc (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := hsqM.symm
            _ ≤ Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hle_s hsM.le
        calc (M : ℝ) * Real.sqrt (M : ℝ)
            ≤ (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) * (M : ℝ) := by
              nlinarith [hsM1.le, hsM.le, hM_pos.le]
          _ ≤ (Real.sqrt ((M : ℝ) + 1) + Real.sqrt (M : ℝ)) *
                (Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hprod_ge hsum_pos.le
      have hM1_le : C₁ / ((M + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 2) ≤
          C₁ / (M : ℝ) ^ (1 + (1 : ℝ) / 2) := by
        refine div_le_div_of_nonneg_left hC₁_pos.le (Real.rpow_pos_of_pos hM_pos _) ?_
        exact Real.rpow_le_rpow hM_pos.le (by exact_mod_cast Nat.le_succ M) (by norm_num)
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hsplit : (1 / Real.sqrt Real.pi) *
            (Real.Gamma (((M + 1 : ℕ) : ℝ) - 1 / 2) / Real.Gamma ((M + 1 : ℕ) : ℝ)) -
            (1 / Real.sqrt Real.pi) * (1 / (M : ℝ) ^ ((1 : ℝ) / 2)) =
          (1 / Real.sqrt Real.pi) *
            ((Real.Gamma (((M + 1 : ℕ) : ℝ) - 1 / 2) / Real.Gamma ((M + 1 : ℕ) : ℝ) -
                ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) +
              (((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / (M : ℝ) ^ ((1 : ℝ) / 2))) := by
        ring
      rw [hsplit, abs_mul, abs_of_pos (div_pos one_pos hpi)]
      calc (1 / Real.sqrt Real.pi) *
              |(Real.Gamma (((M + 1 : ℕ) : ℝ) - 1 / 2) / Real.Gamma ((M + 1 : ℕ) : ℝ) -
                  ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) +
                (((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / (M : ℝ) ^ ((1 : ℝ) / 2))|
          ≤ (1 / Real.sqrt Real.pi) *
              (C₁ / (M : ℝ) ^ (1 + (1 : ℝ) / 2) + 1 / (M : ℝ) ^ (1 + (1 : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
            exact add_le_add (happ.trans hM1_le) hdiff_rpow
        _ = ((C₁ + 1) / Real.sqrt Real.pi) / (M : ℝ) ^ (1 + (1 : ℝ) / 2) := by ring
    | d' + 2 =>
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := ih d' (by omega)
      set a : ℝ := ((d' : ℝ) + 1) / 2
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      let K : ℝ := a * C₀ + a ^ 2 * (Real.Gamma a / Real.sqrt Real.pi) + 1
      refine ⟨K, by positivity, fun M hM ↦ ?_⟩
      have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
      have hstep_poch : pochhammer (a + 1) M = (((M : ℝ) + a) / a) * pochhammer a M := by
        rw [pochhammer_eq_gamma_div_gamma M (fun k _ ↦ by positivity)
            (Real.Gamma_pos_of_pos (by positivity)).ne',
          pochhammer_eq_gamma_div_gamma M (fun k _ ↦ by positivity)
            (Real.Gamma_pos_of_pos ha_pos).ne',
          Real.Gamma_add_one ha_pos.ne',
          show a + 1 + (M : ℝ) = (a + (M : ℝ)) + 1 by ring,
          Real.Gamma_add_one (by positivity)]
        have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
        field_simp [hGa, ha_pos.ne']
        ring
      have hd2 : (((d' + 2 : ℕ) : ℝ) + 1) / 2 = a + 1 := by
        dsimp only [a]; push_cast; ring
      have hd2_half : ((d' + 2 : ℕ) : ℝ) / 2 = (d' : ℝ) / 2 + 1 := by push_cast; ring
      rw [hd2, hstep_poch, Real.Gamma_add_one ha_pos.ne', hd2_half,
        Real.rpow_add hM_pos, Real.rpow_one]
      set P₀ := pochhammer (1 / 2) M / pochhammer a M
      set G₀ := Real.Gamma a / Real.sqrt Real.pi
      have hdiv_rew : pochhammer (1 / 2) M / ((((M : ℝ) + a) / a) * pochhammer a M) =
          (a / ((M : ℝ) + a)) * P₀ := by
        dsimp only [P₀]
        have hp : pochhammer a M ≠ 0 := (pochhammer_pos ha_pos M).ne'
        field_simp [hp, ha_pos.ne', (by positivity : (M : ℝ) + a ≠ 0)]
      have hG_rew : a * Real.Gamma a / Real.sqrt Real.pi *
          (1 / ((M : ℝ) ^ ((d' : ℝ) / 2) * (M : ℝ))) =
          (a / (M : ℝ)) * (G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2))) := by
        dsimp only [G₀]; ring
      rw [hdiv_rew, hG_rew]
      have hsplit : (a / ((M : ℝ) + a)) * P₀ -
          (a / (M : ℝ)) * (G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2))) =
          (a / ((M : ℝ) + a)) * (P₀ - G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2))) -
            (a ^ 2 / ((M : ℝ) * ((M : ℝ) + a))) * (G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2))) := by
        field_simp [hM_pos.ne', (by positivity : (M : ℝ) + a ≠ 0)]
        ring
      rw [hsplit]
      have hexp1 : (M : ℝ) ^ (1 + ((d' : ℝ) / 2 + 1)) =
          (M : ℝ) * (M : ℝ) ^ (1 + (d' : ℝ) / 2) := by
        rw [show 1 + ((d' : ℝ) / 2 + 1) = 1 + (1 + (d' : ℝ) / 2) by ring,
          Real.rpow_add hM_pos, Real.rpow_one]
      have hexp2 : (M : ℝ) ^ (1 + ((d' : ℝ) / 2 + 1)) =
          (M : ℝ) * (M : ℝ) * (M : ℝ) ^ ((d' : ℝ) / 2) := by
        rw [show 1 + ((d' : ℝ) / 2 + 1) = 1 + 1 + (d' : ℝ) / 2 by ring,
          Real.rpow_add hM_pos, Real.rpow_add hM_pos, Real.rpow_one]
      have h1 : |(a / ((M : ℝ) + a)) * (P₀ - G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2)))| ≤
          (a * C₀) / (M : ℝ) ^ (1 + ((d' : ℝ) / 2 + 1)) := by
        rw [abs_mul, abs_of_pos (div_pos ha_pos (by positivity))]
        have haM : a / ((M : ℝ) + a) ≤ a / (M : ℝ) :=
          div_le_div_of_nonneg_left ha_pos.le hM_pos (by linarith)
        calc (a / ((M : ℝ) + a)) * |P₀ - G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2))|
            ≤ (a / (M : ℝ)) * (C₀ / (M : ℝ) ^ (1 + (d' : ℝ) / 2)) :=
              mul_le_mul haM (hC₀ M hM) (abs_nonneg _) (by positivity)
          _ = (a * C₀) / (M : ℝ) ^ (1 + ((d' : ℝ) / 2 + 1)) := by
              rw [hexp1]; ring
      have h2 : |(a ^ 2 / ((M : ℝ) * ((M : ℝ) + a))) *
            (G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2)))| ≤
          (a ^ 2 * G₀) / (M : ℝ) ^ (1 + ((d' : ℝ) / 2 + 1)) := by
        have hG₀_pos : 0 < G₀ := div_pos (Real.Gamma_pos_of_pos ha_pos)
          (Real.sqrt_pos.mpr Real.pi_pos)
        rw [abs_of_pos (by positivity)]
        have hden : a ^ 2 / ((M : ℝ) * ((M : ℝ) + a)) ≤ a ^ 2 / ((M : ℝ) * (M : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
        calc (a ^ 2 / ((M : ℝ) * ((M : ℝ) + a))) * (G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2)))
            ≤ (a ^ 2 / ((M : ℝ) * (M : ℝ))) * (G₀ * (1 / (M : ℝ) ^ ((d' : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_right hden (by positivity)
          _ = (a ^ 2 * G₀) / (M : ℝ) ^ (1 + ((d' : ℝ) / 2 + 1)) := by
              rw [hexp2]; ring
      refine (abs_sub _ _).trans ?_
      refine (add_le_add h1 h2).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)

/-- Second asymptotic tail expansion: for $0 < \alpha < 2$ and every $d \ge 0$,
$$\sum_{r=M}^\infty \frac{-(-\alpha/2)_{2r}}{(2r)!}\,\frac{(1/2)_r}{((d+1)/2)_r}
  = \frac{1}{M^{d/2}} \left( 2^{-\alpha/2} \frac{\alpha\,\Gamma(\frac{d+1}{2})}
      {2\sqrt{\pi}\,\Gamma(1 - \frac{\alpha}{2})(d + \alpha)} \frac{1}{M^{\alpha/2}}
      + \mathcal{O}\!\left(\frac{1}{M^{1 + \alpha/2}}\right) \right)$$
as $M \to \infty$. -/
theorem sum_asymptotics_alpha_second {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (d : ℕ) :
    (fun M : ℕ ↦
      (∑' r : ℕ,
        binomCoeff α (2 * (M + r)) *
          (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) -
        (1 / (M : ℝ) ^ ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (-α / 2) *
            (α * Real.Gamma (((d : ℝ) + 1) / 2) /
              (2 * Real.sqrt Real.pi * Real.Gamma (1 - α / 2) * ((d : ℝ) + α))) *
            (1 / (M : ℝ) ^ (α / 2))))
      =O[atTop] (fun M : ℕ ↦ 1 / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2)) := by
  let u : ℕ → ℝ := fun r ↦
    binomCoeff α (2 * r) * (pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r)
  let T : ℕ → ℝ := fun r ↦ (2 / ((d : ℝ) + α)) * (r : ℝ) * u r
  let κ : ℝ := ((((d : ℝ) + α) * ((d : ℝ) + 1)) / 2 + α * (α - 2) / 8) / ((d : ℝ) + α)
  have hdα_pos : 0 < (d : ℝ) + α := by positivity
  have hu_pos : ∀ r : ℕ, 1 ≤ r → 0 < u r := fun r hr ↦
    mul_pos (binomCoeff_pos hα0 hα2 (by omega))
      (div_pos (pochhammer_pos (by norm_num) r) (pochhammer_pos (by positivity) r))
  have hpoch_le_one : ∀ r : ℕ,
      pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r ≤ 1 := by
    intro r
    rw [div_le_one (pochhammer_pos (by positivity) r)]
    induction r with
    | zero => simp
    | succ k ih =>
      rw [pochhammer_succ, pochhammer_succ]
      exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) d]) ih
        (pochhammer_pos (by norm_num) k).le (by positivity)
  have hu_sum : ∀ M : ℕ, 1 ≤ M → Summable (fun r : ℕ ↦ u (M + r)) := by
    intro M hM
    have hse : Summable (fun r : ℕ ↦ binomCoeff α (2 * (M + r))) :=
      (summable_binomCoeff hα0 hα2).comp_injective fun _ _ hab ↦
        Nat.add_left_cancel (Nat.mul_left_cancel two_pos hab)
    exact Summable.of_nonneg_of_le (fun r ↦ (hu_pos (M + r) (by omega)).le)
      (fun r ↦ mul_le_of_le_one_right (binomCoeff_pos hα0 hα2 (by omega)).le
        (hpoch_le_one (M + r))) hse
  have hu_ratio : ∀ r : ℕ,
      u (r + 1) =
        (((r : ℝ) - α / 4) * ((r : ℝ) + 1 / 2 - α / 4) /
          (((r : ℝ) + 1) * ((r : ℝ) + ((d : ℝ) + 1) / 2))) * u r := by
    intro r
    dsimp only [u]
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, binomCoeff_succ, binomCoeff_succ,
      pochhammer_succ, pochhammer_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h1 : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (r : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (r : ℝ) + 1 ≠ 0 := by positivity
    have h4 : ((d : ℝ) + 1) / 2 + (r : ℝ) ≠ 0 := by positivity
    have h5 : (r : ℝ) + ((d : ℝ) + 1) / 2 ≠ 0 := by positivity
    have hp : pochhammer (((d : ℝ) + 1) / 2) r ≠ 0 := (pochhammer_pos (by positivity) r).ne'
    field_simp [h1, h2, h3, h4, h5, hp]
    ring
  have htele_id : ∀ r : ℕ,
      u r - (T r - T (r + 1)) = (κ / ((r : ℝ) + ((d : ℝ) + 1) / 2)) * u r := by
    intro r
    dsimp only [T, κ]
    rw [hu_ratio r, Nat.cast_succ]
    have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (r : ℝ) + ((d : ℝ) + 1) / 2 ≠ 0 := by positivity
    field_simp [hdα_pos.ne', h1, h2]
    ring
  have hT_eq : ∀ r : ℕ, 1 ≤ r →
      T r = (α / (2 * ((d : ℝ) + α))) * binomTailTerm α (2 * r) *
        (pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r) := by
    intro r hr
    have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    dsimp only [T, u]
    rw [binomCoeff_eq_div_mul_binomTailTerm hα0 hα2 (by omega : 1 ≤ 2 * r),
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hdα_pos.ne', hr_pos.ne']
  have hT_tendsto : Tendsto T atTop (𝓝 0) := by
    have hb0 : Tendsto (fun r : ℕ ↦ binomTailTerm α (2 * r)) atTop (𝓝 0) :=
      (tendsto_binomTailTerm_zero hα0 hα2).comp
        (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have hbd : Tendsto (fun r : ℕ ↦ (α / (2 * ((d : ℝ) + α))) * binomTailTerm α (2 * r))
        atTop (𝓝 0) := by
      simpa using hb0.const_mul (α / (2 * ((d : ℝ) + α)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr
      exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg r)) (hu_pos r hr).le
    · filter_upwards [eventually_ge_atTop 1] with r hr
      rw [hT_eq r hr]
      have hb_nn : 0 ≤ binomTailTerm α (2 * r) := by
        rw [binomTailTerm_def, Nat.cast_mul, Nat.cast_ofNat]
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
        exact div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
            (Real.Gamma_pos_of_pos (by linarith)).le)
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) hb_nn) (hpoch_le_one r)
  have hT_hasSum : ∀ M : ℕ, 1 ≤ M → HasSum (fun r : ℕ ↦ T (M + r) - T (M + r + 1)) (T M) := by
    intro M hM
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart : ∀ n : ℕ, ∑ r ∈ Finset.range n, (T (M + r) - T (M + r + 1)) =
          T M - T (n + M) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, show M + n + 1 = n + 1 + M by omega,
            show M + n = n + M by omega]
          ring
      simp_rw [hpart]
      have hlim := (tendsto_const_nhds (x := T M)).sub
        (hT_tendsto.comp (tendsto_add_atTop_nat M))
      rwa [sub_zero] at hlim
    · have hrem_sum : Summable (fun r : ℕ ↦
          ‖u (M + r) - (κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)‖) := by
        have h1 : Summable (fun r : ℕ ↦ (1 + |κ|) * u (M + r)) :=
          (hu_sum M hM).mul_left (1 + |κ|)
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) h1
        rw [Real.norm_eq_abs]
        have hr1 : (1 : ℝ) ≤ ((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2 := by
          have : (1 : ℝ) ≤ (M + r : ℕ) := by exact_mod_cast (by omega : 1 ≤ M + r)
          linarith [Nat.cast_nonneg (α := ℝ) d]
        have hk_le : |κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)| ≤ |κ| := by
          rw [abs_div, abs_of_pos (by linarith : 0 < ((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)]
          exact div_le_self (abs_nonneg κ) hr1
        have hu_nn : 0 ≤ u (M + r) := (hu_pos (M + r) (by omega)).le
        calc |u (M + r) - (κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)|
            ≤ |u (M + r)| + |(κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)| :=
              abs_sub _ _
          _ = (1 + |κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)|) * u (M + r) := by
              rw [abs_of_nonneg hu_nn, abs_mul, abs_of_nonneg hu_nn]; ring
          _ ≤ (1 + |κ|) * u (M + r) := mul_le_mul_of_nonneg_right (by linarith) hu_nn
      refine hrem_sum.congr fun r ↦ ?_
      have hid := htele_id (M + r)
      congr 1; linarith
  have hrem_bound : ∃ C_rem > 0, ∀ M : ℕ, 1 ≤ M →
      |(∑' r : ℕ, u (M + r)) - T M| ≤ C_rem / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
    have hpoch_ub : ∀ r : ℕ, 1 ≤ r →
        pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r ≤
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi) / (r : ℝ) ^ ((d : ℝ) / 2) := by
      intro r hr
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [Nat.cast_zero, zero_add, div_self (pochhammer_pos (by norm_num) r).ne',
          Real.Gamma_one_half_eq, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne',
          zero_div, Real.rpow_zero, div_one]
      · have hlt := pochhammer_half_div_lt (Nat.one_le_iff_ne_zero.mpr hd0) hr
        rw [Real.Gamma_one_half_eq, mul_one_div] at hlt
        exact hlt.le
    have hb_ub : ∀ r : ℕ, 1 ≤ r →
        binomTailTerm α (2 * r) ≤ (1 / Real.Gamma (1 - α / 2)) / (r : ℝ) ^ (α / 2) := by
      intro r hr
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hr_pos : 0 < (r : ℝ) := by linarith
      have hle := gamma_sub_le_rpow_mul_gamma (β := α / 2) (by linarith) (by linarith)
        (m := 2 * r) (by omega)
      have hG1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG2r : 0 < Real.Gamma ((2 * r : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
      rw [binomTailTerm_def]
      calc Real.Gamma (((2 * r : ℕ) : ℝ) - α / 2) /
              (Real.Gamma (1 - α / 2) * Real.Gamma ((2 * r : ℕ) : ℝ))
          ≤ ((((2 * r : ℕ) : ℝ) - 1) ^ (-(α / 2)) * Real.Gamma ((2 * r : ℕ) : ℝ)) /
              (Real.Gamma (1 - α / 2) * Real.Gamma ((2 * r : ℕ) : ℝ)) := by gcongr
        _ = (1 / Real.Gamma (1 - α / 2)) * (((2 * r : ℕ) : ℝ) - 1) ^ (-(α / 2)) := by
            field_simp [hG1.ne', hG2r.ne']
        _ ≤ (1 / Real.Gamma (1 - α / 2)) * (r : ℝ) ^ (-(α / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Real.rpow_neg (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith),
              Real.rpow_neg hr_pos.le]
            refine inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
              (Real.rpow_le_rpow hr_pos.le ?_ (by linarith))
            rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
        _ = (1 / Real.Gamma (1 - α / 2)) / (r : ℝ) ^ (α / 2) := by
            rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
    let B : ℝ := (|κ| + 1) * (α / 4) * (1 / Real.Gamma (1 - α / 2)) *
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi)
    have hB_pos : 0 < B := by
      dsimp only [B]
      refine mul_pos (mul_pos (mul_pos (by positivity) (by positivity))
        (div_pos one_pos (Real.Gamma_pos_of_pos (by linarith))))
        (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.sqrt_pos.mpr Real.pi_pos))
    refine ⟨2 * B, by positivity, fun M hM ↦ ?_⟩
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiff_sum : (∑' r : ℕ, u (M + r)) - T M =
        ∑' r : ℕ, (κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r) := by
      rw [← (hT_hasSum M hM).tsum_eq, ← Summable.tsum_sub (hu_sum M hM)
        (hT_hasSum M hM).summable]
      exact tsum_congr fun r ↦ htele_id (M + r)
    rw [hdiff_sum]
    let maj : ℕ → ℝ := fun r ↦
      (B / (M : ℝ) ^ (((d : ℝ) + α) / 2)) *
        (2 / (2 * ((M + r : ℕ) : ℝ) - 1) - 2 / (2 * ((M + r : ℕ) : ℝ) + 1))
    have hmaj_nn : ∀ r : ℕ, 0 ≤ maj r := by
      intro r
      dsimp only [maj]
      have hMr : (1 : ℝ) ≤ (M + r : ℕ) := by exact_mod_cast (by omega : 1 ≤ M + r)
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hmaj_hasSum : HasSum maj
        ((B / (M : ℝ) ^ (((d : ℝ) + α) / 2)) * (2 / (2 * (M : ℝ) - 1))) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hmaj_nn]
      have hpart : ∀ n : ℕ, ∑ r ∈ Finset.range n, maj r =
          (B / (M : ℝ) ^ (((d : ℝ) + α) / 2)) *
            (2 / (2 * (M : ℝ) - 1) - 2 / (2 * ((n + M : ℕ) : ℝ) - 1)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [maj]
          have hc1 : 2 * ((n + 1 + M : ℕ) : ℝ) - 1 = 2 * ((M + n : ℕ) : ℝ) + 1 := by
            push_cast; ring
          have hc2 : 2 * ((M + n : ℕ) : ℝ) - 1 = 2 * ((n + M : ℕ) : ℝ) - 1 := by
            push_cast; ring
          rw [hc1, hc2]
          ring
      simp_rw [hpart]
      have ht_lin : Tendsto (fun n : ℕ ↦ 2 * ((n + M : ℕ) : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (Tendsto.const_mul_atTop two_pos
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)))
      have ht0 : Tendsto (fun n : ℕ ↦ 2 / (2 * ((n + M : ℕ) : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht_lin
      have hlim := ((tendsto_const_nhds (x := 2 / (2 * (M : ℝ) - 1))).sub ht0).const_mul
        (B / (M : ℝ) ^ (((d : ℝ) + α) / 2))
      rwa [sub_zero] at hlim
    have hG1_pos : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hGd_pos : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hterm_le : ∀ r : ℕ,
        ‖(κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)‖ ≤ maj r := by
      intro r
      set k : ℕ := M + r
      have hk : 1 ≤ k := by omega
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
      have hM_le_k : (M : ℝ) ≤ k := by exact_mod_cast Nat.le_add_right M r
      have hk_den_pos : 0 < (k : ℝ) + ((d : ℝ) + 1) / 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hk_den_pos, abs_of_pos (hu_pos k hk)]
      have h1 : |κ| / ((k : ℝ) + ((d : ℝ) + 1) / 2) ≤ (|κ| + 1) / (k : ℝ) := by
        calc |κ| / ((k : ℝ) + ((d : ℝ) + 1) / 2)
            ≤ |κ| / (k : ℝ) := div_le_div_of_nonneg_left (abs_nonneg κ) hk_pos
              (by linarith [ (by positivity : 0 < ((d : ℝ) + 1) / 2) ])
          _ ≤ (|κ| + 1) / (k : ℝ) := div_le_div_of_nonneg_right (by linarith) hk_pos.le
      have hconst_pos : 0 < (α / 4) * (1 / Real.Gamma (1 - α / 2)) *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi) :=
        mul_pos (mul_pos (by positivity) (div_pos one_pos hG1_pos))
          (div_pos hGd_pos (Real.sqrt_pos.mpr Real.pi_pos))
      have h2 : u k ≤ ((α / 4) * (1 / Real.Gamma (1 - α / 2)) *
            (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi)) *
          ((1 / (k : ℝ)) * (1 / (M : ℝ) ^ (((d : ℝ) + α) / 2))) := by
        dsimp only [u]
        rw [binomCoeff_eq_div_mul_binomTailTerm hα0 hα2 (by omega : 1 ≤ 2 * k),
          Nat.cast_mul, Nat.cast_ofNat, show 2 * (2 * (k : ℝ)) = 4 * (k : ℝ) by ring]
        have hf1_nn :
            0 ≤ (α / (4 * (k : ℝ))) * ((1 / Real.Gamma (1 - α / 2)) / (k : ℝ) ^ (α / 2)) :=
          mul_nonneg (by positivity) (div_nonneg (div_pos one_pos hG1_pos).le
            (Real.rpow_pos_of_pos hk_pos _).le)
        calc (α / (4 * (k : ℝ))) * binomTailTerm α (2 * k) *
                (pochhammer (1 / 2) k / pochhammer (((d : ℝ) + 1) / 2) k)
            ≤ (α / (4 * (k : ℝ))) * ((1 / Real.Gamma (1 - α / 2)) / (k : ℝ) ^ (α / 2)) *
                ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi) /
                  (k : ℝ) ^ ((d : ℝ) / 2)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hb_ub k hk) (by positivity))
                (hpoch_ub k hk)
                (div_pos (pochhammer_pos (by norm_num) k) (pochhammer_pos (by positivity) k)).le
                hf1_nn
          _ = ((α / 4) * (1 / Real.Gamma (1 - α / 2)) *
                (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi)) *
                ((1 / (k : ℝ)) * (1 / (k : ℝ) ^ (((d : ℝ) + α) / 2))) := by
              rw [show ((d : ℝ) + α) / 2 = α / 2 + (d : ℝ) / 2 by ring,
                Real.rpow_add hk_pos]
              ring
          _ ≤ ((α / 4) * (1 / Real.Gamma (1 - α / 2)) *
                (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi)) *
                ((1 / (k : ℝ)) * (1 / (M : ℝ) ^ (((d : ℝ) + α) / 2))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                hconst_pos.le
              exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hM_pos _)
                (Real.rpow_le_rpow hM_pos.le hM_le_k (by positivity))
      have h1k2 : 1 / ((k : ℝ) * (k : ℝ)) ≤
          2 / (2 * (k : ℝ) - 1) - 2 / (2 * (k : ℝ) + 1) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [div_sub_div _ _ (by linarith) (by linarith),
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      calc (|κ| / ((k : ℝ) + ((d : ℝ) + 1) / 2)) * u k
          ≤ ((|κ| + 1) / (k : ℝ)) *
              (((α / 4) * (1 / Real.Gamma (1 - α / 2)) *
                (Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi)) *
                ((1 / (k : ℝ)) * (1 / (M : ℝ) ^ (((d : ℝ) + α) / 2)))) :=
            mul_le_mul h1 h2 (hu_pos k hk).le (by positivity)
        _ = (B / (M : ℝ) ^ (((d : ℝ) + α) / 2)) * (1 / ((k : ℝ) * (k : ℝ))) := by
            dsimp only [B]; ring
        _ ≤ maj r := mul_le_mul_of_nonneg_left h1k2 (by positivity)
    have hrem_summable :
        Summable (fun r : ℕ ↦ (κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)) :=
      Summable.of_norm_bounded hmaj_hasSum.summable hterm_le
    rw [← Real.norm_eq_abs]
    calc ‖∑' r : ℕ, (κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)‖
        ≤ ∑' r : ℕ, ‖(κ / (((M + r : ℕ) : ℝ) + ((d : ℝ) + 1) / 2)) * u (M + r)‖ :=
          norm_tsum_le_tsum_norm hrem_summable.norm
      _ ≤ ∑' r : ℕ, maj r :=
          Summable.tsum_le_tsum hterm_le hrem_summable.norm hmaj_hasSum.summable
      _ = (B / (M : ℝ) ^ (((d : ℝ) + α) / 2)) * (2 / (2 * (M : ℝ) - 1)) := hmaj_hasSum.tsum_eq
      _ ≤ (B / (M : ℝ) ^ (((d : ℝ) + α) / 2)) * (2 / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
          exact div_le_div_of_nonneg_left two_pos.le hM_pos (by linarith)
      _ = (2 * B) / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
          rw [add_comm 1, Real.rpow_add hM_pos, Real.rpow_one]; ring
  obtain ⟨C_rem, _, hC_rem⟩ := hrem_bound
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_gamma_sub_div_gamma_approx (β := α / 2)
    (by linarith) (by linarith)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_pochhammer_half_div_approx d
  have hG1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  let A₁ : ℝ := (2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)
  let A₂ : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt Real.pi
  let K_tot : ℝ := C_rem +
    (α / (2 * ((d : ℝ) + α))) *
      ((C₁ / Real.Gamma (1 - α / 2)) * (A₂ + C₂) + A₁ * C₂) + 1
  rw [isBigO_iff]
  refine ⟨K_tot, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  set bM := binomTailTerm α (2 * M)
  set pM := pochhammer (1 / 2) M / pochhammer (((d : ℝ) + 1) / 2) M
  have hb_err : |bM - A₁ / (M : ℝ) ^ (α / 2)| ≤
      (C₁ / Real.Gamma (1 - α / 2)) / (M : ℝ) ^ (1 + α / 2) := by
    dsimp only [bM, A₁]
    rw [binomTailTerm_def]
    have h1 := hC₁ (2 * M) (by omega)
    have h2M_rpow : ((2 * M : ℕ) : ℝ) ^ (-(α / 2)) =
        (2 : ℝ) ^ (-α / 2) / (M : ℝ) ^ (α / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hM_pos.le,
        show (2 : ℝ) ^ (-(α / 2)) = (2 : ℝ) ^ (-α / 2) by congr 1; ring,
        Real.rpow_neg hM_pos.le, ← div_eq_mul_inv]
    have hrew : Real.Gamma (((2 * M : ℕ) : ℝ) - α / 2) /
          (Real.Gamma (1 - α / 2) * Real.Gamma ((2 * M : ℕ) : ℝ)) -
          ((2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)) / (M : ℝ) ^ (α / 2) =
        (Real.Gamma (((2 * M : ℕ) : ℝ) - α / 2) / Real.Gamma ((2 * M : ℕ) : ℝ) -
          ((2 * M : ℕ) : ℝ) ^ (-(α / 2))) / Real.Gamma (1 - α / 2) := by
      rw [h2M_rpow]; field_simp [hG1.ne']
    rw [hrew, abs_div, abs_of_pos hG1]
    have hle_den : (M : ℝ) ^ (1 + α / 2) ≤ ((2 * M : ℕ) : ℝ) ^ (1 + α / 2) :=
      Real.rpow_le_rpow hM_pos.le (by exact_mod_cast (by omega : M ≤ 2 * M)) (by positivity)
    calc |Real.Gamma (((2 * M : ℕ) : ℝ) - α / 2) / Real.Gamma ((2 * M : ℕ) : ℝ) -
            ((2 * M : ℕ) : ℝ) ^ (-(α / 2))| / Real.Gamma (1 - α / 2)
        ≤ (C₁ / ((2 * M : ℕ) : ℝ) ^ (1 + α / 2)) / Real.Gamma (1 - α / 2) :=
          div_le_div_of_nonneg_right h1 hG1.le
      _ ≤ (C₁ / (M : ℝ) ^ (1 + α / 2)) / Real.Gamma (1 - α / 2) :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left hC₁_pos.le (Real.rpow_pos_of_pos hM_pos _) hle_den) hG1.le
      _ = (C₁ / Real.Gamma (1 - α / 2)) / (M : ℝ) ^ (1 + α / 2) := by ring
  have hp_err : |pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2)| ≤ C₂ / (M : ℝ) ^ (1 + (d : ℝ) / 2) := by
    have h := hC₂ M hM
    rwa [mul_one_div] at h
  have hp_ub : |pM| ≤ (A₂ + C₂) / (M : ℝ) ^ ((d : ℝ) / 2) := by
    have htri : |pM| ≤ |pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2)| + A₂ / (M : ℝ) ^ ((d : ℝ) / 2) := by
      have := abs_add_le (pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2)) (A₂ / (M : ℝ) ^ ((d : ℝ) / 2))
      rw [sub_add_cancel, abs_of_pos (div_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.sqrt_pos.mpr Real.pi_pos)) (Real.rpow_pos_of_pos hM_pos _))] at this
      exact this
    have hc2_le : C₂ / (M : ℝ) ^ (1 + (d : ℝ) / 2) ≤ C₂ / (M : ℝ) ^ ((d : ℝ) / 2) := by
      refine div_le_div_of_nonneg_left hC₂_pos.le (Real.rpow_pos_of_pos hM_pos _) ?_
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
    linarith [hp_err, add_div A₂ C₂ ((M : ℝ) ^ ((d : ℝ) / 2))]
  have hT_lead : (1 / (M : ℝ) ^ ((d : ℝ) / 2)) *
      ((2 : ℝ) ^ (-α / 2) *
        (α * Real.Gamma (((d : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (1 - α / 2) * ((d : ℝ) + α))) *
        (1 / (M : ℝ) ^ (α / 2))) =
      (α / (2 * ((d : ℝ) + α))) *
        ((A₁ / (M : ℝ) ^ (α / 2)) * (A₂ / (M : ℝ) ^ ((d : ℝ) / 2))) := by
    dsimp only [A₁, A₂]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hG1.ne', hpi, hdα_pos.ne']
  have hTM_err : |T M - (α / (2 * ((d : ℝ) + α))) *
        ((A₁ / (M : ℝ) ^ (α / 2)) * (A₂ / (M : ℝ) ^ ((d : ℝ) / 2)))| ≤
      ((α / (2 * ((d : ℝ) + α))) *
        ((C₁ / Real.Gamma (1 - α / 2)) * (A₂ + C₂) + A₁ * C₂)) /
        (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
    rw [hT_eq M hM]
    have hprod_id : (α / (2 * ((d : ℝ) + α))) * bM * pM -
          (α / (2 * ((d : ℝ) + α))) *
            ((A₁ / (M : ℝ) ^ (α / 2)) * (A₂ / (M : ℝ) ^ ((d : ℝ) / 2))) =
        (α / (2 * ((d : ℝ) + α))) *
          ((bM - A₁ / (M : ℝ) ^ (α / 2)) * pM +
            (A₁ / (M : ℝ) ^ (α / 2)) * (pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2))) := by
      ring
    rw [hprod_id, abs_mul, abs_of_pos (by positivity : 0 < α / (2 * ((d : ℝ) + α)))]
    have hA₁_pos : 0 < A₁ := div_pos (Real.rpow_pos_of_pos two_pos _) hG1
    have hexp_a : (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) =
        (M : ℝ) ^ (1 + α / 2) * (M : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hexp_b : (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) =
        (M : ℝ) ^ (α / 2) * (M : ℝ) ^ (1 + (d : ℝ) / 2) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hterm1 : |(bM - A₁ / (M : ℝ) ^ (α / 2)) * pM| ≤
        ((C₁ / Real.Gamma (1 - α / 2)) * (A₂ + C₂)) / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
      rw [abs_mul]
      calc |bM - A₁ / (M : ℝ) ^ (α / 2)| * |pM|
          ≤ ((C₁ / Real.Gamma (1 - α / 2)) / (M : ℝ) ^ (1 + α / 2)) *
              ((A₂ + C₂) / (M : ℝ) ^ ((d : ℝ) / 2)) :=
            mul_le_mul hb_err hp_ub (abs_nonneg _) (by positivity)
        _ = ((C₁ / Real.Gamma (1 - α / 2)) * (A₂ + C₂)) /
              (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
            rw [hexp_a]; ring
    have hterm2 : |(A₁ / (M : ℝ) ^ (α / 2)) * (pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2))| ≤
        (A₁ * C₂) / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
      rw [abs_mul, abs_of_pos (div_pos hA₁_pos (Real.rpow_pos_of_pos hM_pos _))]
      calc (A₁ / (M : ℝ) ^ (α / 2)) * |pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2)|
          ≤ (A₁ / (M : ℝ) ^ (α / 2)) * (C₂ / (M : ℝ) ^ (1 + (d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hp_err (by positivity)
        _ = (A₁ * C₂) / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
            rw [hexp_b]; ring
    calc (α / (2 * ((d : ℝ) + α))) *
            |(bM - A₁ / (M : ℝ) ^ (α / 2)) * pM +
              (A₁ / (M : ℝ) ^ (α / 2)) * (pM - A₂ / (M : ℝ) ^ ((d : ℝ) / 2))|
        ≤ (α / (2 * ((d : ℝ) + α))) *
            (((C₁ / Real.Gamma (1 - α / 2)) * (A₂ + C₂)) / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) +
              (A₁ * C₂) / (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
            (by positivity)
      _ = ((α / (2 * ((d : ℝ) + α))) *
            ((C₁ / Real.Gamma (1 - α / 2)) * (A₂ + C₂) + A₁ * C₂)) /
            (M : ℝ) ^ (1 + ((d : ℝ) + α) / 2) := by
          ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hT_lead,
    abs_of_pos (div_pos one_pos (Real.rpow_pos_of_pos hM_pos _))]
  have htot : |(∑' r : ℕ, u (M + r)) -
      (α / (2 * ((d : ℝ) + α))) *
        ((A₁ / (M : ℝ) ^ (α / 2)) * (A₂ / (M : ℝ) ^ ((d : ℝ) / 2)))| ≤
      ((∑' r : ℕ, u (M + r)) - T M |> abs) +
        |T M - (α / (2 * ((d : ℝ) + α))) *
          ((A₁ / (M : ℝ) ^ (α / 2)) * (A₂ / (M : ℝ) ^ ((d : ℝ) / 2)))| := by
    have := abs_add_le ((∑' r : ℕ, u (M + r)) - T M)
      (T M - (α / (2 * ((d : ℝ) + α))) *
        ((A₁ / (M : ℝ) ^ (α / 2)) * (A₂ / (M : ℝ) ^ ((d : ℝ) / 2))))
    rwa [sub_add_sub_cancel] at this
  refine htot.trans ?_
  refine (add_le_add (hC_rem M hM) hTM_err).trans ?_
  rw [← add_div, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith) (by positivity)

/-! ### Section 3: Parameter optimization via weighted AM–GM and strict log-concavity -/

/-- Weighted AM–GM global maximum of $c \mapsto (c - \beta)\,c^{-(1 + \gamma)}$ on
$[\beta, \infty)$:
for fixed $\beta, \gamma > 0$ and every $c \ge \beta$,
$$\frac{c - \beta}{c^{1 + \gamma}}
  \le \frac{1}{(1 + \gamma)\,\big(\beta(1 + 1/\gamma)\big)^\gamma}.$$ -/
theorem sub_div_rpow_le_max {β γ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hc : β ≤ c) :
    (c - β) / c ^ (1 + γ) ≤ 1 / ((1 + γ) * (β * (1 + 1 / γ)) ^ γ) := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · rw [sub_self, zero_div]
    positivity
  have hc_pos : 0 < c := lt_trans hβ hlt
  set w₁ : ℝ := 1 / (1 + γ)
  set w₂ : ℝ := γ / (1 + γ)
  set x₁ : ℝ := (1 + γ) * ((c - β) / c)
  set x₂ : ℝ := ((1 + γ) / γ) * (β / c)
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; positivity
  have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; positivity
  have hx₁ : 0 < x₁ := by
    dsimp only [x₁]; exact mul_pos (by positivity) (div_pos (by linarith) hc_pos)
  have hx₂ : 0 < x₂ := by dsimp only [x₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [(by positivity : 1 + γ ≠ 0)]
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hx₁.le hx₂.le hw_sum
  have harith : w₁ * x₁ + w₂ * x₂ = 1 := by
    dsimp only [w₁, w₂, x₁, x₂]
    field_simp [(by positivity : 1 + γ ≠ 0), hγ.ne', hc_pos.ne']
    ring
  rw [harith] at ham
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hx₁.le _) (Real.rpow_nonneg hx₂.le _))
    ham (by positivity : 0 ≤ 1 + γ)
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hx₁.le _) (Real.rpow_nonneg hx₂.le _),
    ← Real.rpow_mul hx₁.le, ← Real.rpow_mul hx₂.le,
    show w₁ * (1 + γ) = 1 by dsimp only [w₁]; field_simp [(by positivity : 1 + γ ≠ 0)],
    show w₂ * (1 + γ) = γ by dsimp only [w₂]; field_simp [(by positivity : 1 + γ ≠ 0)],
    Real.rpow_one] at hpow
  have hid : x₁ * x₂ ^ γ =
      ((c - β) / c ^ (1 + γ)) * ((1 + γ) * (β * (1 + 1 / γ)) ^ γ) := by
    dsimp only [x₁, x₂]
    have hbx : ((1 + γ) / γ) * (β / c) = (β * (1 + 1 / γ)) / c := by
      field_simp [hγ.ne', hc_pos.ne']; ring
    rw [hbx, Real.div_rpow (by positivity) hc_pos.le, Real.rpow_add hc_pos, Real.rpow_one]
    field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hc_pos γ).ne']
  rw [hid] at hpow
  rwa [le_div_iff₀ (by positivity)]

/-- Strict uniqueness of the maximizer $c^* = \beta(1 + 1/\gamma)$ on $[\beta, \infty)$:
equality in `sub_div_rpow_le_max` holds if and only if $c = \beta(1 + 1/\gamma)$. -/
theorem sub_div_rpow_eq_max_iff {β γ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hc : β ≤ c) :
    (c - β) / c ^ (1 + γ) = 1 / ((1 + γ) * (β * (1 + 1 / γ)) ^ γ) ↔
      c = β * (1 + 1 / γ) := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hc with rfl | hlt
    · rw [sub_self, zero_div] at heq
      exfalso
      exact (div_pos one_pos (by positivity)).ne' heq.symm
    have hc_pos : 0 < c := lt_trans hβ hlt
    set w₁ : ℝ := 1 / (1 + γ)
    set w₂ : ℝ := γ / (1 + γ)
    set x₁ : ℝ := (1 + γ) * ((c - β) / c)
    set x₂ : ℝ := ((1 + γ) / γ) * (β / c)
    have hw₁ : 0 < w₁ := by dsimp only [w₁]; positivity
    have hw₂ : 0 < w₂ := by dsimp only [w₂]; positivity
    have hx₁ : 0 < x₁ := by
      dsimp only [x₁]; exact mul_pos (by positivity) (div_pos (by linarith) hc_pos)
    have hx₂ : 0 < x₂ := by dsimp only [x₂]; positivity
    have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [(by positivity : 1 + γ ≠ 0)]
    have hprod1 : x₁ * x₂ ^ γ = 1 := by
      have hid : x₁ * x₂ ^ γ =
          ((c - β) / c ^ (1 + γ)) * ((1 + γ) * (β * (1 + 1 / γ)) ^ γ) := by
        dsimp only [x₁, x₂]
        have hbx : ((1 + γ) / γ) * (β / c) = (β * (1 + 1 / γ)) / c := by
          field_simp [hγ.ne', hc_pos.ne']; ring
        rw [hbx, Real.div_rpow (by positivity) hc_pos.le, Real.rpow_add hc_pos, Real.rpow_one]
        field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hc_pos γ).ne']
      rw [hid, heq, one_div_mul_cancel (by positivity)]
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hlog_ne : Real.log x₁ ≠ Real.log x₂ := fun hle ↦
        hne (Real.log_injOn_pos hx₁ hx₂ hle)
      have hstrict := strictConvexOn_exp.2 (mem_univ (Real.log x₁)) (mem_univ (Real.log x₂))
        hlog_ne hw₁ hw₂ hw_sum
      simp only [smul_eq_mul] at hstrict
      have harith : w₁ * Real.exp (Real.log x₁) + w₂ * Real.exp (Real.log x₂) = 1 := by
        rw [Real.exp_log hx₁, Real.exp_log hx₂]
        dsimp only [w₁, w₂, x₁, x₂]
        field_simp [(by positivity : 1 + γ ≠ 0), hγ.ne', hc_pos.ne']
        ring
      have hlog_lhs : w₁ * Real.log x₁ + w₂ * Real.log x₂ = 0 := by
        have hlog1 : Real.log (x₁ * x₂ ^ γ) = 0 := by rw [hprod1, Real.log_one]
        rw [Real.log_mul hx₁.ne' (Real.rpow_pos_of_pos hx₂ γ).ne', Real.log_rpow hx₂] at hlog1
        dsimp only [w₁, w₂]
        have : (1 / (1 + γ)) * (Real.log x₁ + γ * Real.log x₂) = 0 := by rw [hlog1, mul_zero]
        linarith [show (1 / (1 + γ)) * (Real.log x₁ + γ * Real.log x₂) =
          (1 / (1 + γ)) * Real.log x₁ + (γ / (1 + γ)) * Real.log x₂ by ring]
      rw [harith, hlog_lhs, Real.exp_zero] at hstrict
      exact lt_irrefl 1 hstrict
    dsimp only [x₁, x₂] at hx_eq
    have h1g : 1 + γ ≠ 0 := by positivity
    field_simp [h1g, hγ.ne', hc_pos.ne'] at hx_eq
    field_simp [hγ.ne']
    linarith
  · rintro rfl
    have hc_pos : 0 < β * (1 + 1 / γ) := by positivity
    have hsub : β * (1 + 1 / γ) - β = β / γ := by field_simp [hγ.ne']; ring
    rw [hsub, Real.rpow_add hc_pos, Real.rpow_one]
    field_simp [hβ.ne', hγ.ne', (by positivity : 1 + γ ≠ 0),
      (Real.rpow_pos_of_pos hc_pos γ).ne']
    ring

end Papers.arxiv_2502_15984
