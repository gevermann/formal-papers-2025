module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.DiracSystem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Integral Estimates and Integration by Parts

Provides uniform Riemann–Lebesgue estimates (`riemann_lebesgue_shifted_exp`) and integration by
parts identities and bounds (`ibp_shifted_exp_eq`, `ibp_shifted_exp_bound`) for oscillatory
integrals with shifted phase $\exp(i s \mu (2t - x - a))$ weighted by
$e^{|\mathrm{Im}\mu| (x - a)}$.

## Main declarations

- `Papers.«arxiv-2503.01403».norm_exp_shifted_le`: pointwise exponential envelope for the shifted
  oscillatory kernel.
- `Papers.«arxiv-2503.01403».riemann_lebesgue_shifted_exp`: uniform Riemann–Lebesgue lemma for
  continuous integrands against the shifted complex exponential kernel.
- `Papers.«arxiv-2503.01403».ibp_shifted_exp_eq`,
  `Papers.«arxiv-2503.01403».ibp_shifted_exp_bound`: exact integration-by-parts decomposition and
  $O(1/\|\mu\|)$ remainder bound.

## Source correspondence

- Oscillatory integral estimates supporting Theorem 1 in Section 2:
  `main.tex`, lines 259–437.

## Formalization notes

None in the oscillatory integral lemmas.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2503_01403

/-- Pointwise exponential envelope for the shifted oscillatory kernel $e^{i s \mu (2t - x - a)}$
when $a \le t \le x$ and $s^2 = 1$. -/
lemma norm_exp_shifted_le {s : ℝ} (hs : s ^ 2 = 1) (μ : ℂ) {a t x : ℝ}
    (hat : a ≤ t) (htx : t ≤ x) :
    ‖Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ))‖ ≤
      Real.exp (|μ.im| * (x - a)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)).re =
      -s * μ.im * (2 * t - x - a) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_re, mul_im]
    ring
  rw [hre]
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp h1
  have habs_u : |2 * t - x - a| ≤ x - a := by
    rw [abs_le]; constructor <;> linarith
  calc -s * μ.im * (2 * t - x - a)
      ≤ |-s * μ.im * (2 * t - x - a)| := le_abs_self _
    _ = |s| * |μ.im| * |2 * t - x - a| := by rw [abs_mul, abs_mul, abs_neg]
    _ = |μ.im| * |2 * t - x - a| := by rw [habs_s, one_mul]
    _ ≤ |μ.im| * (x - a) := mul_le_mul_of_nonneg_left habs_u (abs_nonneg _)

/-- Uniform Riemann–Lebesgue lemma on $[a, b]$ for continuous functions integrated against the
shifted complex exponential kernel $\exp(i s \mu (2t - x - a))$. -/
theorem riemann_lebesgue_shifted_exp {s : ℝ} (hs : s ^ 2 = 1) {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℂ} (hh : Continuous h) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ x ∈ Icc a b,
      ‖∫ t in a..x, Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * h t‖ ≤
        ε * Real.exp (|μ.im| * (x - a)) := by
  intro ε hε
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hh.norm.continuousOn
  set Mh : ℝ := max ‖h x₀‖ 1
  have hMh_pos : 0 < Mh := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMh_bound : ∀ t ∈ Icc a b, ‖h t‖ ≤ Mh := fun t ht ↦ (hx₀ ht).trans (le_max_left _ _)
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hh.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hba1 : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (b - a + 1))) (div_pos hε (mul_pos two_pos hba1))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  set N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN₀
    have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith
  refine ⟨(2 * (N : ℝ) * Mh) / ε + 1, by positivity, ?_⟩
  intro μ hμ x hx
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le (by positivity) hμ
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  have hs_ne : s ≠ 0 := by
    intro hs0; rw [hs0, zero_pow two_ne_zero] at hs; exact zero_ne_one hs
  set c : ℂ := (s : ℂ) * 2 * I * μ
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero,
      or_false]
    exact not_or.mpr ⟨hs_ne, hμ_ne⟩
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp h1
  have hc_norm : ‖c‖ = 2 * ‖μ‖ := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs_s, one_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one]
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((x - a) / (N : ℝ))
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = x := by
    simp only [pt]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hpt_mono : ∀ k : ℕ, pt k ≤ pt (k + 1) := by
    intro k
    simp only [pt, Nat.cast_add, Nat.cast_one]
    have hxa : 0 ≤ (x - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hx.1) hN_pos.le
    linarith
  have hpt_mem : ∀ k ≤ N, pt k ∈ Icc a x := by
    intro k hk
    have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hxa : 0 ≤ (x - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hx.1) hN_pos.le
    refine ⟨by simp only [pt]; nlinarith, ?_⟩
    calc pt k ≤ pt N := by
          simp only [pt]; nlinarith
      _ = x := hptN
  let F : ℝ → ℂ := fun t ↦ Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * h t
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop (disch := exact hh)
  have hsplit : ∀ n ≤ N, (∫ t in a..(pt n), F t) =
      ∑ k ∈ Finset.range n, ∫ t in (pt k)..(pt (k + 1)), F t := by
    intro n hn
    induction n with
    | zero => simp [hpt0]
    | succ n ihn =>
      rw [Finset.sum_range_succ, ← ihn (Nat.le_of_succ_le hn),
        intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)]
  have hpiece : ∀ k ∈ Finset.range N,
      ‖∫ t in (pt k)..(pt (k + 1)), F t‖ ≤
        ((ε / (2 * (b - a + 1))) * (pt (k + 1) - pt k) + Mh / ‖μ‖) *
          Real.exp (|μ.im| * (x - a)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hk_mem := hpt_mem k hkN.le
    have hk1_mem := hpt_mem (k + 1) (Nat.succ_le_of_lt hkN)
    have hle_pt : pt k ≤ pt (k + 1) := hpt_mono k
    have hrew : (∫ t in (pt k)..(pt (k + 1)), F t) =
        (∫ t in (pt k)..(pt (k + 1)),
          Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * (h t - h (pt k))) +
        (∫ t in (pt k)..(pt (k + 1)),
          Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * h (pt k)) := by
      rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop (disch := exact hh)) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine integral_congr fun t _ ↦ ?_
      dsimp only [F]; ring
    rw [hrew]
    have hb_osc : ‖∫ t in (pt k)..(pt (k + 1)),
        Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * (h t - h (pt k))‖ ≤
        (ε / (2 * (b - a + 1))) * (pt (k + 1) - pt k) * Real.exp (|μ.im| * (x - a)) := by
      have hconst : ∀ t ∈ Icc (pt k) (pt (k + 1)),
          ‖Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * (h t - h (pt k))‖ ≤
            (ε / (2 * (b - a + 1))) * Real.exp (|μ.im| * (x - a)) := by
        intro t ht
        rw [norm_mul]
        have he := norm_exp_shifted_le hs μ (hk_mem.1.trans ht.1) (ht.2.trans hk1_mem.2)
        have hdist : dist t (pt k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hdiff : pt (k + 1) - pt k = (x - a) / (N : ℝ) := by
            simp only [pt, Nat.cast_add, Nat.cast_one]; ring
          calc t - pt k ≤ pt (k + 1) - pt k := sub_le_sub_right ht.2 _
            _ = (x - a) / (N : ℝ) := hdiff
            _ ≤ (b - a) / (N : ℝ) := div_le_div_of_nonneg_right (sub_le_sub_right hx.2 a) hN_pos.le
            _ < δ := hstep_lt
        have hhd := (hδ t ⟨hk_mem.1.trans ht.1, (ht.2.trans hk1_mem.2).trans hx.2⟩
          (pt k) ⟨hk_mem.1, hk_mem.2.trans hx.2⟩ hdist).le
        rw [dist_eq_norm] at hhd
        calc ‖Complex.exp _‖ * ‖h t - h (pt k)‖
            ≤ Real.exp (|μ.im| * (x - a)) * (ε / (2 * (b - a + 1))) :=
              mul_le_mul he hhd (norm_nonneg _) (Real.exp_pos _).le
          _ = (ε / (2 * (b - a + 1))) * Real.exp (|μ.im| * (x - a)) := mul_comm _ _
      calc ‖∫ t in (pt k)..(pt (k + 1)),
              Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * (h t - h (pt k))‖
          ≤ (ε / (2 * (b - a + 1))) * Real.exp (|μ.im| * (x - a)) * |pt (k + 1) - pt k| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
              hconst t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hle_pt] at ht))
        _ = (ε / (2 * (b - a + 1))) * (pt (k + 1) - pt k) * Real.exp (|μ.im| * (x - a)) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle_pt)]; ring
    have hb_const : ‖∫ t in (pt k)..(pt (k + 1)),
        Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * h (pt k)‖ ≤
        (Mh / ‖μ‖) * Real.exp (|μ.im| * (x - a)) := by
      rw [intervalIntegral.integral_mul_const]
      have hd : ∀ t ∈ uIcc (pt k) (pt (k + 1)),
          HasDerivAt (fun u : ℝ ↦
            Complex.exp ((s : ℂ) * I * μ * ((2 * u - x - a : ℝ) : ℂ)) / c)
            (Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ))) t := by
        intro t _
        have hlin : HasDerivAt (fun u : ℝ ↦ (s : ℂ) * I * μ * ((2 * u - x - a : ℝ) : ℂ)) c t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ ((2 * u - x - a : ℝ) : ℂ)) (2 : ℂ) t := by
            have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * u - x - a) 2 t := by
              simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const x |>.sub_const a
            have hc2 := (Complex.ofRealCLM.hasFDerivAt (x := 2 * t - x - a)).comp_hasDerivAt t hd2
            convert hc2 using 1
            · ext u; simp
            · simp
          convert h1.const_mul ((s : ℂ) * I * μ) using 1
          dsimp only [c]; ring
        have hexp : HasDerivAt (fun u : ℝ ↦
            Complex.exp ((s : ℂ) * I * μ * ((2 * u - x - a : ℝ) : ℂ)))
            (Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * c) t :=
          (Complex.hasDerivAt_exp _).comp t hlin
        convert hexp.div_const c using 1
        field_simp [hc_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _), norm_mul, ← sub_div, norm_div, hc_norm]
      have he1 := norm_exp_shifted_le hs μ hk1_mem.1 hk1_mem.2
      have he0 := norm_exp_shifted_le hs μ hk_mem.1 hk_mem.2
      have hnum : ‖Complex.exp ((s : ℂ) * I * μ * ((2 * pt (k + 1) - x - a : ℝ) : ℂ)) -
          Complex.exp ((s : ℂ) * I * μ * ((2 * pt k - x - a : ℝ) : ℂ))‖ ≤
          2 * Real.exp (|μ.im| * (x - a)) := by
        calc _ ≤ ‖Complex.exp ((s : ℂ) * I * μ * ((2 * pt (k + 1) - x - a : ℝ) : ℂ))‖ +
              ‖Complex.exp ((s : ℂ) * I * μ * ((2 * pt k - x - a : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ ≤ Real.exp (|μ.im| * (x - a)) + Real.exp (|μ.im| * (x - a)) := add_le_add he1 he0
          _ = 2 * Real.exp (|μ.im| * (x - a)) := by ring
      have hh0 : ‖h (pt k)‖ ≤ Mh := hMh_bound (pt k) ⟨hk_mem.1, hk_mem.2.trans hx.2⟩
      calc ‖Complex.exp _ - Complex.exp _‖ / (2 * ‖μ‖) * ‖h (pt k)‖
          ≤ (2 * Real.exp (|μ.im| * (x - a)) / (2 * ‖μ‖)) * Mh :=
            mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hh0 (norm_nonneg _)
              (by positivity)
        _ = (Mh / ‖μ‖) * Real.exp (|μ.im| * (x - a)) := by
            field_simp [hμ_pos.ne']
    calc ‖(∫ t in (pt k)..(pt (k + 1)), _) + (∫ t in (pt k)..(pt (k + 1)), _)‖
        ≤ ‖∫ t in (pt k)..(pt (k + 1)), _‖ + ‖∫ t in (pt k)..(pt (k + 1)), _‖ := norm_add_le _ _
      _ ≤ (ε / (2 * (b - a + 1))) * (pt (k + 1) - pt k) * Real.exp (|μ.im| * (x - a)) +
            (Mh / ‖μ‖) * Real.exp (|μ.im| * (x - a)) := add_le_add hb_osc hb_const
      _ = ((ε / (2 * (b - a + 1))) * (pt (k + 1) - pt k) + Mh / ‖μ‖) *
            Real.exp (|μ.im| * (x - a)) := by ring
  have htel_pt : ∑ k ∈ Finset.range N, (pt (k + 1) - pt k) = x - a := by
    have hgen : ∀ n : ℕ, ∑ k ∈ Finset.range n, (pt (k + 1) - pt k) = pt n - a := by
      intro n
      induction n with
      | zero => simp [hpt0]
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
    rw [hgen N, hptN]
  have hsum_le : ‖∫ t in a..x, F t‖ ≤
      ((ε / (2 * (b - a + 1))) * (x - a) + (N : ℝ) * (Mh / ‖μ‖)) *
        Real.exp (|μ.im| * (x - a)) := by
    nth_rw 1 [← hptN]
    rw [hsplit N le_rfl]
    calc ‖∑ k ∈ Finset.range N, ∫ t in (pt k)..(pt (k + 1)), F t‖
        ≤ ∑ k ∈ Finset.range N, ‖∫ t in (pt k)..(pt (k + 1)), F t‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N,
            ((ε / (2 * (b - a + 1))) * (pt (k + 1) - pt k) + Mh / ‖μ‖) *
              Real.exp (|μ.im| * (x - a)) := Finset.sum_le_sum hpiece
      _ = ((ε / (2 * (b - a + 1))) * (x - a) + (N : ℝ) * (Mh / ‖μ‖)) *
            Real.exp (|μ.im| * (x - a)) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, htel_pt,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hhalf1 : (ε / (2 * (b - a + 1))) * (x - a) ≤ ε / 2 := by
    calc (ε / (2 * (b - a + 1))) * (x - a)
        ≤ (ε / (2 * (b - a + 1))) * (b - a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
      _ = ε / 2 := by field_simp [hba1.ne']
  have hhalf2 : (N : ℝ) * (Mh / ‖μ‖) ≤ ε / 2 := by
    have hμ' : (2 * (N : ℝ) * Mh) / ε ≤ ‖μ‖ := by linarith
    have hmul : 2 * (N : ℝ) * Mh ≤ ‖μ‖ * ε := (div_le_iff₀ hε).mp hμ'
    rw [← mul_div_assoc, div_le_div_iff₀ hμ_pos two_pos]
    linarith
  calc ‖∫ t in a..x, F t‖
      ≤ ((ε / (2 * (b - a + 1))) * (x - a) + (N : ℝ) * (Mh / ‖μ‖)) *
          Real.exp (|μ.im| * (x - a)) := hsum_le
    _ ≤ (ε / 2 + ε / 2) * Real.exp (|μ.im| * (x - a)) :=
        mul_le_mul_of_nonneg_right (add_le_add hhalf1 hhalf2) (Real.exp_pos _).le
    _ = ε * Real.exp (|μ.im| * (x - a)) := by ring

/-- Exact integration-by-parts decomposition for oscillatory integrals against
$\exp(2 i s \mu (t - a))$. -/
lemma ibp_shifted_exp_eq (s : ℝ) (hs : s ≠ 0) (μ : ℂ) (hμ : μ ≠ 0) (a x : ℝ)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ uIcc a x, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a x) :
    let c : ℂ := (s : ℂ) * 2 * I * μ
    Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
        (∫ t in a..x, Complex.exp (c * ((t - a : ℝ) : ℂ)) * g t) =
      (Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g x -
        Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g a) / c -
      (∫ t in a..x, Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * g' t) / c := by
  intro c
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero,
      or_false]
    exact not_or.mpr ⟨hs, hμ⟩
  let F : ℝ → ℂ := fun t ↦ Complex.exp (c * ((t - a : ℝ) : ℂ)) / c
  have hF : ∀ t ∈ uIcc a x, HasDerivAt F (Complex.exp (c * ((t - a : ℝ) : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ c * ((u - a : ℝ) : ℂ)) c t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ ((u - a : ℝ) : ℂ)) (1 : ℂ) t := by
        have hd0 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
        have hc1 := (Complex.ofRealCLM.hasFDerivAt (x := t - a)).comp_hasDerivAt t hd0
        convert hc1 using 1
        · ext u; simp
        · simp
      convert h1.const_mul c using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * ((u - a : ℝ) : ℂ)))
        (Complex.exp (c * ((t - a : ℝ) : ℂ)) * c) t :=
      (Complex.hasDerivAt_exp _).comp t hlin
    convert hexp.div_const c using 1
    field_simp [hc_ne]
  have hF'_int : IntervalIntegrable (fun t ↦ Complex.exp (c * ((t - a : ℝ) : ℂ))) volume a x :=
    Continuous.intervalIntegrable (by fun_prop) a x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hg hF'_int hg'
  have hibp' : (∫ t in a..x, Complex.exp (c * ((t - a : ℝ) : ℂ)) * g t) =
      F x * g x - F a * g a - ∫ t in a..x, F t * g' t := by
    rw [eq_sub_iff_add_eq] at hibp
    rw [eq_sub_iff_add_eq, add_comm]
    exact hibp
  rw [hibp']
  have hint_shift : Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
      (∫ t in a..x, F t * g' t) =
      (∫ t in a..x, Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * g' t) / c := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    refine integral_congr fun t _ ↦ ?_
    dsimp only [F, c]
    have hexp : Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
        Complex.exp ((s : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ)) =
        Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
          (Complex.exp ((s : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ)) / c * g' t)
        = (Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ))) * g' t / c := by ring
      _ = Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * g' t / c := by rw [hexp]
  rw [mul_sub, hint_shift]
  congr 1
  dsimp only [F, c]
  have hexp_x : Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
      Complex.exp ((s : ℂ) * 2 * I * μ * ((x - a : ℝ) : ℂ)) =
      Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_a : Complex.exp ((s : ℂ) * 2 * I * μ * ((a - a : ℝ) : ℂ)) = 1 := by simp
  rw [hexp_a]
  calc Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
        (Complex.exp ((s : ℂ) * 2 * I * μ * ((x - a : ℝ) : ℂ)) / c * g x - 1 / c * g a)
      = ((Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * μ * ((x - a : ℝ) : ℂ))) * g x -
        Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g a) / c := by ring
    _ = (Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g x -
          Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g a) / c := by rw [hexp_x]

/-- Uniform $O(1/\|\mu\|)$ integration-by-parts bound for oscillatory integrals against
$\exp(2 i s \mu (t - a))$. -/
theorem ibp_shifted_exp_bound {s : ℝ} (hs : s ^ 2 = 1) (μ : ℂ) (hμ : μ ≠ 0)
    {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc a b))
    {Mg Mg' : ℝ} (_hMg0 : 0 ≤ Mg) (hMg'0 : 0 ≤ Mg')
    (hMg : ∀ t ∈ Icc a b, ‖g t‖ ≤ Mg) (hMg' : ∀ t ∈ Icc a b, ‖g' t‖ ≤ Mg') :
    ‖Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
        (∫ t in a..x, Complex.exp (((s : ℂ) * 2 * I * μ) * ((t - a : ℝ) : ℂ)) * g t)‖ ≤
      ((2 * Mg + Mg' * (b - a)) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) := by
  have hs_ne : s ≠ 0 := by
    intro hs0; rw [hs0, zero_pow two_ne_zero] at hs; exact zero_ne_one hs
  have hab : a ≤ b := hax.trans hxb
  have hsub : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hax]; exact Icc_subset_Icc_right hxb
  have hg'_int : IntervalIntegrable g' volume a x :=
    (hg'_cont.mono hsub).intervalIntegrable
  rw [ibp_shifted_exp_eq s hs_ne μ hμ a x (fun t ht ↦ hg t (hsub ht)) hg'_int]
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp h1
  have hc_norm : ‖(s : ℂ) * 2 * I * μ‖ = 2 * ‖μ‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, habs_s, one_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
  have hex : ‖Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ))‖ ≤
      Real.exp (|μ.im| * (x - a)) := by
    have h := norm_exp_shifted_le hs μ hax le_rfl
    have h2x : 2 * x - x - a = x - a := by ring
    rwa [h2x] at h
  have hea : ‖Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ))‖ ≤
      Real.exp (|μ.im| * (x - a)) := by
    have hs' : (-s) ^ 2 = 1 := by linarith [neg_sq s]
    have h := norm_exp_shifted_le hs' μ hax le_rfl
    have h2x : 2 * x - x - a = x - a := by ring
    have hneg : ((-s : ℝ) : ℂ) = -(s : ℂ) := Complex.ofReal_neg s
    rwa [h2x, hneg] at h
  have hb_bdry : ‖(Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g x -
      Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g a) /
      ((s : ℂ) * 2 * I * μ)‖ ≤
      (2 * Mg / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) := by
    rw [norm_div, hc_norm]
    have hnum : ‖Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g x -
        Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * g a‖ ≤
        2 * Mg * Real.exp (|μ.im| * (x - a)) := by
      calc _ ≤ ‖Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ))‖ * ‖g x‖ +
            ‖Complex.exp (-(s : ℂ) * I * μ * ((x - a : ℝ) : ℂ))‖ * ‖g a‖ := by
              rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
        _ ≤ Real.exp (|μ.im| * (x - a)) * Mg + Real.exp (|μ.im| * (x - a)) * Mg :=
            add_le_add (mul_le_mul hex (hMg x ⟨hax, hxb⟩) (norm_nonneg _) (Real.exp_pos _).le)
              (mul_le_mul hea (hMg a ⟨le_rfl, hab⟩) (norm_nonneg _) (Real.exp_pos _).le)
        _ = 2 * Mg * Real.exp (|μ.im| * (x - a)) := by ring
    calc _ ≤ (2 * Mg * Real.exp (|μ.im| * (x - a))) / (2 * ‖μ‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 * Mg / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) := by ring
  have hb_int : ‖(∫ t in a..x,
      Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * g' t) /
      ((s : ℂ) * 2 * I * μ)‖ ≤
      (Mg' * (b - a) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) := by
    rw [norm_div, hc_norm]
    have hint : ‖∫ t in a..x,
        Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * g' t‖ ≤
        Mg' * (b - a) * Real.exp (|μ.im| * (x - a)) := by
      calc ‖∫ t in a..x,
              Complex.exp ((s : ℂ) * I * μ * ((2 * t - x - a : ℝ) : ℂ)) * g' t‖
          ≤ Mg' * Real.exp (|μ.im| * (x - a)) * |x - a| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
            have ht' : t ∈ Icc a x := Ioc_subset_Icc_self (by rwa [uIoc_of_le hax] at ht)
            rw [norm_mul]
            calc ‖Complex.exp _‖ * ‖g' t‖
                ≤ Real.exp (|μ.im| * (x - a)) * Mg' :=
                  mul_le_mul (norm_exp_shifted_le hs μ ht'.1 ht'.2)
                    (hMg' t ⟨ht'.1, ht'.2.trans hxb⟩) (norm_nonneg _) (Real.exp_pos _).le
              _ = Mg' * Real.exp (|μ.im| * (x - a)) := mul_comm _ _
        _ ≤ Mg' * Real.exp (|μ.im| * (x - a)) * (b - a) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hax)]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxb a) (by positivity)
        _ = Mg' * (b - a) * Real.exp (|μ.im| * (x - a)) := by ring
    calc _ ≤ (Mg' * (b - a) * Real.exp (|μ.im| * (x - a))) / (2 * ‖μ‖) :=
          div_le_div_of_nonneg_right hint (by positivity)
      _ = (Mg' * (b - a) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) := by ring
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (2 * Mg / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) +
          (Mg' * (b - a) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) :=
        add_le_add hb_bdry hb_int
    _ = ((2 * Mg + Mg' * (b - a)) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) := by ring

end Papers.arxiv_2503_01403
