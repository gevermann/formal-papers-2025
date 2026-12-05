module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14713.ModeCharPoly

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mode Classification, Table 2 Descartes Bounds, and Regime Witnesses

This module formalizes the classification of unimodal and bimodal regimes of `f_X` in
Theorem 1, Table 2 Descartes sign-variation bounds, and explicit rational
witnesses / counterexamples for `arXiv:2505.14713v1`:
1. Theorem 1 item 1 (`R = 1` / unique positive root): unique global mode `z_1 ^ (1 / κ)`.
2. Repaired Theorem 1 item 2 (three *distinct* positive roots): bimodal PDF with local maxima
   `x_1 = z_1 ^ (1 / κ)`, `x_3 = z_3 ^ (1 / κ)` separated by local minimum `x_2 = z_2 ^ (1 / κ)`.
3. Table 2 feasibility constraint `b + c = 8 κ σ^2 > 0` (`12` infeasible combinations) and exact
   `signVariations` values for all `15` feasible sign combinations, plus Theorem 1 item 3.
4. Explicit witnesses and counterexamples: Appendix A item 5 (`(9/20, 1/10, 5/3)`), Theorem 1 item 2
   with a double root (`(1, 1, 1)`), Theorem 1 item 3 converse (`(0, 1, 1)`), bimodal `κ < 1`
   (`(4, 3, 4/5)`), and unimodal `κ > 1` (`(-1, 1/2, 2)`).

## Main declarations

* `unimodal_of_unique_pos_root_charPoly`: Theorem 1 item 1 unimodality when `p_1` has a unique
  positive root `z_1`.
* `bimodal_of_three_distinct_pos_roots_charPoly`: repaired Theorem 1 item 2 bimodality when `p_1`
  has three distinct positive roots `0 < z_1 < z_2 < z_3`.
* `table2_signVariations_bounds`: Table 2 feasibility constraint and exact `signVariations` values
  for all `15` feasible sign combinations of `(a, b, c)`.
* `unimodal_of_at_most_one_charCoeff_nonzero`: Theorem 1 item 3 forward unimodality when at
  most one of `(a, b, c)` is nonzero.
* `appendix_a_item5_counterexample`: refutation of Appendix A item 5 at `(9/20, 1/10, 5/3)`.
* `theorem1_item2_counterexample`: unimodal double-root counterexample to multiplicity-counted
  Theorem 1 item 2 at `(1, 1, 1)`.
* `theorem1_item3_converse_counterexample`: unimodal counterexample to the Theorem 1 item 3
  converse at `(0, 1, 1)`.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Remark `On bimodality` (L670), Theorem 1 items 1–4 (`\label{theorem:peaks}`, L732–745), and
  Appendix A Table 2 (`\label{tab:number-of-roots}`, L1931–1968).

## Formalization notes

* Appendix A item 5 (L1872) claims `x_+ = μ_{0.5}` forces a critical point in `(0, μ_{0.5})`;
  refuted by `appendix_a_item5_counterexample` at `(9/20, 1/10, 5/3)`.
* Theorem 1 item 2 (L735) counts `R` with multiplicity (`R = 3` implies two modes); when `p_1` has
  a double positive root (`(1, 1, 1)`), `R = 3` yet `f_X` is unimodal
  (`theorem1_item2_counterexample`). Repaired using three distinct positive roots in
  `bimodal_of_three_distinct_pos_roots_charPoly`.
* Theorem 1 item 3 (L737) converse claim `R = 1 → a = 0 ∨ b = 0 ∨ c = 0` at `μ = 0` fails at
  `(0, 1, 1)` (`theorem1_item3_converse_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. Unimodality (`R = 1`) and Bimodality (`R = 3` Distinct Roots) -/

private lemma rpow_inv_rpow {z κ : ℝ} (hz : 0 < z) (hκ : κ ≠ 0) : (z ^ (1 / κ)) ^ κ = z := by
  rw [← Real.rpow_mul hz.le, one_div_mul_cancel hκ, Real.rpow_one]

private lemma poly_eq_of_eval_eq {p q : ℝ[X]} (h : ∀ z : ℝ, p.eval z = q.eval z) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (Set.infinite_univ.mono fun z _ ↦ h z)

private lemma countP_pos_eq_sum (s : Multiset ℝ) :
    s.countP (0 < ·) = ∑ x ∈ s.toFinset.filter (0 < ·), s.count x := by
  classical
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq (s.filter (0 < ·)),
    show (s.filter (0 < ·)).toFinset = s.toFinset.filter (0 < ·) from Finset.ext fun z ↦ by simp]
  exact Finset.sum_congr rfl fun z hz ↦ Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2

private lemma pos_roots_countP_eq_one_of_unique {p : ℝ[X]} (hp : p ≠ 0) {z₁ : ℝ}
    (hz₁ : 0 < z₁) (hr : p.eval z₁ = 0) (hd : p.derivative.eval z₁ ≠ 0)
    (huniq : ∀ z > 0, p.eval z = 0 → z = z₁) : p.roots.countP (0 < ·) = 1 := by
  classical
  have hm1 : p.rootMultiplicity z₁ = 1 := le_antisymm (by
    by_contra hgt; push Not at hgt
    have hm_der : 1 ≤ p.derivative.rootMultiplicity z₁ := by
      have hsub := p.rootMultiplicity_sub_one_le_derivative_rootMultiplicity z₁; omega
    have hdvd : (X - C z₁) ^ 1 ∣ p.derivative :=
      (pow_dvd_pow (X - C z₁) hm_der).trans (p.derivative.pow_rootMultiplicity_dvd z₁)
    rw [pow_one] at hdvd
    exact hd (Polynomial.dvd_iff_isRoot.mp hdvd))
    (Nat.succ_le_iff.mpr ((Polynomial.rootMultiplicity_pos hp).mpr hr))
  rw [countP_pos_eq_sum, show p.roots.toFinset.filter (0 < ·) = {z₁} from Finset.ext fun z ↦ by
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def,
      Finset.mem_singleton]
    exact ⟨fun ⟨hze, hz⟩ ↦ huniq z hz hze, fun h ↦ h ▸ ⟨hr, hz₁⟩⟩,
    Finset.sum_singleton, Polynomial.count_roots, hm1]

private lemma charPoly_neg_on_Ioo_of_unique {μ σ κ z₁ : ℝ}
    (huniq : ∀ z, 0 < z → (kappaLogNormalCharPoly μ σ κ).eval z = 0 → z = z₁) :
    ∀ z ∈ Set.Ioo 0 z₁, (kappaLogNormalCharPoly μ σ κ).eval z < 0 := fun z hz ↦ by
  by_contra hle; push Not at hle
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Ioo hz.1.le
    (kappaLogNormalCharPoly μ σ κ).continuousOn
    ⟨by rw [kappaLogNormalCharPoly_eval_zero]; norm_num,
      lt_of_le_of_ne hle fun heq ↦ absurd (huniq z hz.1 heq.symm) hz.2.ne⟩
  linarith [hw.2, huniq w hw.1 hwe, hz.2]

private lemma charPoly_pos_on_Ioi_of_unique {μ σ κ z₁ : ℝ} (hz₁ : 0 < z₁)
    (huniq : ∀ z, 0 < z → (kappaLogNormalCharPoly μ σ κ).eval z = 0 → z = z₁) :
    ∀ z ∈ Set.Ioi z₁, 0 < (kappaLogNormalCharPoly μ σ κ).eval z := fun z hz ↦ by
  have hzz : z₁ < z := hz; by_contra hle; push Not at hle
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp ((tendsto_kappaLogNormalCharPoly_atTop μ σ κ).eventually_gt_atTop 0)
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Ioo
    (lt_of_lt_of_le (by linarith) (le_max_left (z + 1) M)).le
    (kappaLogNormalCharPoly μ σ κ).continuousOn
    ⟨lt_of_le_of_ne hle fun heq ↦ absurd (huniq z (hz₁.trans hzz) heq) hzz.ne',
      hM (max (z + 1) M) (le_max_right _ _)⟩
  linarith [hw.1, huniq w (hz₁.trans (hzz.trans hw.1)) hwe]

/-- **Theorem 1 item 1 (unique positive root)**: if `p_1` has a unique positive root `z_1`, then
`x_mode = z_1 ^ (1 / κ)` is the unique global maximum of `f_X`. -/
theorem unimodal_of_unique_pos_root_charPoly (μ : ℝ) {σ κ z₁ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hz₁ : 0 < z₁)
    (huniq : ∀ z, 0 < z → (kappaLogNormalCharPoly μ σ κ).eval z = 0 → z = z₁) :
    let x_mode := z₁ ^ (1 / κ)
    StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 x_mode) ∧
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici x_mode) ∧
    IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ x_mode ∧
    (∀ x, x ≠ x_mode →
      kappaLogNormalPDFReal μ σ κ x < kappaLogNormalPDFReal μ σ κ x_mode) := by
  intro x_mode; have hx_pos : 0 < x_mode := Real.rpow_pos_of_pos hz₁ _
  have hpow : x_mode ^ κ = z₁ := rpow_inv_rpow hz₁ hκ.ne'
  have hm := strictMonoOn_kappaLogNormalPDFReal_of_charPoly_neg hσ hκ (convex_Ioc 0 x_mode)
    (fun _ hx ↦ hx.1) fun x hx ↦ by
      rw [interior_Ioc] at hx; exact charPoly_neg_on_Ioo_of_unique huniq (x ^ κ)
        ⟨Real.rpow_pos_of_pos hx.1 κ, hpow ▸ Real.rpow_lt_rpow hx.1.le hx.2 hκ⟩
  have ha := strictAntiOn_kappaLogNormalPDFReal_of_charPoly_pos hσ hκ (convex_Ici x_mode)
    (fun _ hx ↦ hx_pos.trans_le hx) fun x hx ↦ by
      rw [interior_Ici] at hx
      exact charPoly_pos_on_Ioi_of_unique hz₁ huniq (x ^ κ)
        (hpow ▸ Real.rpow_lt_rpow hx_pos.le hx hκ)
  have hg := isUniqueGlobalMax_kappaLogNormalPDFReal_of_mono_anti hx_pos
    (kappaLogNormalPDFReal_pos μ hσ κ hx_pos) hm ha
  exact ⟨hm, ha, hg.1, hg.2⟩

/-- **Theorem 1 item 1 (`R = 1` version)**: when `p_1.roots.countP (0 < ·) = 1`, `p_1` has a
unique positive root `z_1` and `f_X` is unimodal with unique global mode `z_1 ^ (1 / κ)`. -/
theorem unimodal_of_charPoly_pos_roots_card_eq_one (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hcard : (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 1) :
    ∃ z₁ > 0, (kappaLogNormalCharPoly μ σ κ).eval z₁ = 0 ∧
      StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 (z₁ ^ (1 / κ))) ∧
      StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici (z₁ ^ (1 / κ))) ∧
      IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ (z₁ ^ (1 / κ)) ∧
      (∀ x, x ≠ z₁ ^ (1 / κ) →
        kappaLogNormalPDFReal μ σ κ x < kappaLogNormalPDFReal μ σ κ (z₁ ^ (1 / κ))) := by
  classical
  set p := kappaLogNormalCharPoly μ σ κ
  have hp_ne : p ≠ 0 := kappaLogNormalCharPoly_ne_zero μ σ κ
  obtain ⟨z₁, hz₁_mem, hz₁_pos⟩ := Multiset.countP_pos.mp (hcard ▸ Nat.zero_lt_one)
  have huniq : ∀ z, 0 < z → p.eval z = 0 → z = z₁ := fun z hz hze ↦ by
    by_contra hne; have hz_mem : z ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr hze
    have hsum := Finset.sum_le_sum_of_subset (f := p.roots.count) (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz₁_mem, hz₁_pos⟩
      · rw [Finset.mem_singleton.mp hw]
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz_mem, hz⟩ :
      {z₁, z} ⊆ p.roots.toFinset.filter (0 < ·))
    rw [Finset.sum_pair (Ne.symm hne)] at hsum; rw [countP_pos_eq_sum] at hcard
    have := Nat.succ_le_iff.mpr (Multiset.count_pos.mpr hz₁_mem)
    have := Nat.succ_le_iff.mpr (Multiset.count_pos.mpr hz_mem); omega
  obtain ⟨hm, ha, hmax, hstr⟩ := unimodal_of_unique_pos_root_charPoly μ hσ hκ hz₁_pos huniq
  exact ⟨z₁, hz₁_pos, Polynomial.isRoot_of_mem_roots hz₁_mem, hm, ha, hmax, hstr⟩

private lemma prod3_signs {z z₁ z₂ z₃ : ℝ} (hz₁₂ : z₁ < z₂) (hz₂₃ : z₂ < z₃) :
    (z < z₁ → (z - z₁) * (z - z₂) * (z - z₃) < 0) ∧
    (z₁ < z → z < z₂ → 0 < (z - z₁) * (z - z₂) * (z - z₃)) ∧
    (z₂ < z → z < z₃ → (z - z₁) * (z - z₂) * (z - z₃) < 0) ∧
    (z₃ < z → 0 < (z - z₁) * (z - z₂) * (z - z₃)) :=
  ⟨fun h ↦ mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr h)
    (sub_neg.mpr (h.trans hz₁₂))) (sub_neg.mpr (h.trans (hz₁₂.trans hz₂₃))),
   fun h1 h2 ↦ mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2))
    (sub_neg.mpr (h2.trans hz₂₃)),
   fun h2 h3 ↦ mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (hz₁₂.trans h2)) (sub_pos.mpr h2))
    (sub_neg.mpr h3),
   fun h3 ↦ mul_pos (mul_pos (sub_pos.mpr (hz₁₂.trans (hz₂₃.trans h3)))
    (sub_pos.mpr (hz₂₃.trans h3))) (sub_pos.mpr h3)⟩

/-- **Repaired Theorem 1 item 2 (three distinct positive roots)**: whenever `p_1` has three
distinct positive roots `0 < z_1 < z_2 < z_3`, `x_1 = z_1 ^ (1/κ)` and `x_3 = z_3 ^ (1/κ)` are
strict local maxima separated by strict local minimum `x_2 = z_2 ^ (1/κ)`. -/
theorem bimodal_of_three_distinct_pos_roots_charPoly (μ : ℝ) {σ κ z₁ z₂ z₃ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) (hz₂₃ : z₂ < z₃)
    (hr₁ : (kappaLogNormalCharPoly μ σ κ).eval z₁ = 0)
    (hr₂ : (kappaLogNormalCharPoly μ σ κ).eval z₂ = 0)
    (hr₃ : (kappaLogNormalCharPoly μ σ κ).eval z₃ = 0) :
    let x₁ := z₁ ^ (1 / κ); let x₂ := z₂ ^ (1 / κ); let x₃ := z₃ ^ (1 / κ)
    (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 3 ∧
    StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 x₁) ∧
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Icc x₁ x₂) ∧
    StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Icc x₂ x₃) ∧
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici x₃) ∧
    IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₁ ∧
    IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₃ := by
  classical
  set p := kappaLogNormalCharPoly μ σ κ; have hp_ne : p ≠ 0 := kappaLogNormalCharPoly_ne_zero μ σ κ
  have hz₂ : 0 < z₂ := hz₁.trans hz₁₂; have hz₃ : 0 < z₃ := hz₂.trans hz₂₃
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr (show q₁.eval z₂ = 0 by
    have h := congrArg (eval z₂) hq₁; simp only [hr₂, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hz₁₂.ne'))
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show q₂.eval z₃ = 0 by
    have h := congrArg (eval z₃) (hq₁.trans (by rw [hq₂]))
    simp only [hr₃, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (sub_ne_zero.mpr (hz₁₂.trans hz₂₃).ne'))).resolve_left (sub_ne_zero.mpr hz₂₃.ne'))
  have hfact : p = (X - C z₁) * ((X - C z₂) * ((X - C z₃) * Q)) := by rw [hq₁, hq₂, hQ]
  have hQ_ne : Q ≠ 0 := fun h0 ↦
    hp_ne (by rw [h0, mul_zero, mul_zero, mul_zero] at hfact; exact hfact)
  have hroots : p.roots = (z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ 0) + Q.roots := by
    have hp' : (X - C z₁) * ((X - C z₂) * ((X - C z₃) * Q)) ≠ 0 := hfact ▸ hp_ne
    conv_lhs => rw [hfact]
    rw [Polynomial.roots_mul hp', Polynomial.roots_mul (right_ne_zero_of_mul hp'),
      Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero z₃) hQ_ne),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.singleton_add, Multiset.cons_add, Multiset.zero_add]
  have h3 : (z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ (0 : Multiset ℝ)).countP (0 < ·) = 3 := by
    simp only [Multiset.countP_cons, Multiset.countP_zero, hz₁, hz₂, hz₃, ↓reduceIte]
  have hQ_count : Q.roots.countP (0 < ·) = 0 := by
    have hle := charPoly_pos_roots_card_le_three μ hσ hκ
    rw [hroots, Multiset.countP_add, h3] at hle; omega
  have hQ_no_pos : ∀ z, 0 < z → Q.eval z ≠ 0 := fun z hz hze ↦ by
    have hpos := Multiset.countP_pos.mpr ⟨z, (Polynomial.mem_roots hQ_ne).mpr hze, hz⟩
    rw [hQ_count] at hpos; exact Nat.not_lt_zero 0 hpos
  have hQ0 : 0 < Q.eval 0 := by
    have h0 := congrArg (eval 0) hfact; rw [kappaLogNormalCharPoly_eval_zero] at h0
    simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at h0
    have : (-z₁) * ((-z₂) * (-z₃)) < 0 := by nlinarith [mul_pos hz₁ (mul_pos hz₂ hz₃)]
    nlinarith
  have hQ_pos : ∀ z ≥ 0, 0 < Q.eval z := fun z hz ↦ hz.eq_or_lt.elim (· ▸ hQ0) fun hzp ↦
    (lt_or_gt_of_ne (hQ_no_pos z hzp)).elim (fun hlt ↦ by
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Ioo' hzp.le Q.continuousOn ⟨hlt, hQ0⟩
      exact absurd hwe (hQ_no_pos w hw.1)) id
  have hp_eval : ∀ z, p.eval z = (z - z₁) * (z - z₂) * (z - z₃) * Q.eval z := fun z ↦ by
    have := congrArg (eval z) hfact; simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    linarith
  set x₁ := z₁ ^ (1 / κ); set x₂ := z₂ ^ (1 / κ); set x₃ := z₃ ^ (1 / κ)
  have hx₁ := Real.rpow_pos_of_pos hz₁ (1 / κ)
  have hx₁₂ : x₁ < x₂ := Real.rpow_lt_rpow hz₁.le hz₁₂ (by positivity); have hx₂ := hx₁.trans hx₁₂
  have hx₂₃ : x₂ < x₃ := Real.rpow_lt_rpow hz₂.le hz₂₃ (by positivity); have hx₃ := hx₂.trans hx₂₃
  have hp₁ := rpow_inv_rpow hz₁ hκ.ne'; have hp₂ := rpow_inv_rpow hz₂ hκ.ne'
  have hp₃ := rpow_inv_rpow hz₃ hκ.ne'
  have hm1 := strictMonoOn_kappaLogNormalPDFReal_of_charPoly_neg (μ := μ) hσ hκ (convex_Ioc 0 x₁)
    (fun _ hx ↦ hx.1) fun x hx ↦ by
      rw [interior_Ioc] at hx; rw [hp_eval]
      exact mul_neg_of_neg_of_pos ((prod3_signs hz₁₂ hz₂₃).1
        (hp₁ ▸ Real.rpow_lt_rpow hx.1.le hx.2 hκ)) (hQ_pos _ (Real.rpow_pos_of_pos hx.1 κ).le)
  have ha12 := strictAntiOn_kappaLogNormalPDFReal_of_charPoly_pos (μ := μ) hσ hκ (convex_Icc x₁ x₂)
    (fun _ hx ↦ hx₁.trans_le hx.1) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [hp_eval]; have h1 := hp₁ ▸ Real.rpow_lt_rpow hx₁.le hx.1 hκ
      exact mul_pos ((prod3_signs hz₁₂ hz₂₃).2.1 h1
        (hp₂ ▸ Real.rpow_lt_rpow (hx₁.trans hx.1).le hx.2 hκ)) (hQ_pos _ (hz₁.trans h1).le)
  have hm23 := strictMonoOn_kappaLogNormalPDFReal_of_charPoly_neg (μ := μ) hσ hκ (convex_Icc x₂ x₃)
    (fun _ hx ↦ hx₂.trans_le hx.1) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [hp_eval]; have h2 := hp₂ ▸ Real.rpow_lt_rpow hx₂.le hx.1 hκ
      exact mul_neg_of_neg_of_pos ((prod3_signs hz₁₂ hz₂₃).2.2.1 h2
        (hp₃ ▸ Real.rpow_lt_rpow (hx₂.trans hx.1).le hx.2 hκ)) (hQ_pos _ (hz₂.trans h2).le)
  have ha3 := strictAntiOn_kappaLogNormalPDFReal_of_charPoly_pos (μ := μ) hσ hκ (convex_Ici x₃)
    (fun _ hx ↦ hx₃.trans_le hx) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [hp_eval]; have h3' := hp₃ ▸ Real.rpow_lt_rpow hx₃.le hx hκ
      exact mul_pos ((prod3_signs hz₁₂ hz₂₃).2.2.2 h3') (hQ_pos _ (hz₃.trans h3').le)
  have hloc1 : IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₁ :=
    (show IsMaxOn _ (Set.Ioo 0 x₂) x₁ from fun x hx ↦
      (le_or_gt x x₁).elim (fun h ↦ hm1.monotoneOn ⟨hx.1, h⟩ ⟨hx₁, le_rfl⟩ h)
        fun h ↦ ha12.antitoneOn ⟨le_rfl, hx₁₂.le⟩ ⟨h.le, hx.2.le⟩ h.le).isLocalMax
      (isOpen_Ioo.mem_nhds ⟨hx₁, hx₁₂⟩)
  have hloc3 : IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₃ :=
    (show IsMaxOn _ (Set.Ioi x₂) x₃ from fun x hx ↦
      (le_or_gt x x₃).elim (fun h ↦ hm23.monotoneOn ⟨hx.le, h⟩ ⟨hx₂₃.le, le_rfl⟩ h)
        fun h ↦ ha3.antitoneOn le_rfl h.le h.le).isLocalMax (isOpen_Ioi.mem_nhds hx₂₃)
  exact ⟨by rw [hroots, Multiset.countP_add, h3, hQ_count, add_zero],
    hm1, ha12, hm23, ha3, hloc1, hloc3⟩

/-! ### 2. Table 2 Descartes Bounds and Theorem 1 Item 3 -/

/-- **Infeasibility constraint for Table 2**: for `κ > 0, σ > 0`, `b + c = 8 κ σ^2 > 0`, so
`b ≤ 0 ∧ c ≤ 0` is impossible. -/
theorem not_charB_nonpos_and_charC_nonpos {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ¬ (1 - 4 * κ * σ ^ 2 * (κ - 1) ≤ 0 ∧ 4 * κ * σ ^ 2 * (κ + 1) - 1 ≤ 0) := by
  rintro ⟨hb, hc⟩; linarith [show 0 < 8 * κ * σ ^ 2 by positivity]

/-- For `0 ≤ κ ≤ 1`, `b = 1 - 4 κ σ^2 (κ - 1) > 0`. -/
theorem charB_pos_of_le_one {σ κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 < 1 - 4 * κ * σ ^ 2 * (κ - 1) := by
  have : 0 ≤ 4 * κ * σ ^ 2 * (1 - κ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hκ0) (sq_nonneg σ)) (sub_nonneg.mpr hκ1)
  linarith

/-- Exact `signVariations` formula for `kappaLogNormalCharPoly μ σ κ` (Table 2). -/
theorem charPoly_signVariations_eq (μ σ κ : ℝ) :
    (kappaLogNormalCharPoly μ σ κ).signVariations =
      List.signVariations
        [(1 : SignType), -SignType.sign (2 * μ * κ),
          SignType.sign (1 - 4 * κ * σ ^ 2 * (κ - 1)), -SignType.sign (2 * μ * κ),
          SignType.sign (4 * κ * σ ^ 2 * (κ + 1) - 1), -SignType.sign (2 * μ * κ), -1] := by
  have hlist : (kappaLogNormalCharPoly μ σ κ).coeffList =
      [1, -(2 * μ * κ), 1 - 4 * κ * σ ^ 2 * (κ - 1), -(2 * (2 * μ * κ)),
        4 * κ * σ ^ 2 * (κ + 1) - 1, -(2 * μ * κ), -1] := by
    rw [Polynomial.coeffList_of_ne_zero (kappaLogNormalCharPoly_ne_zero μ σ κ),
      kappaLogNormalCharPoly_natDegree,
      show (List.range (6 + 1)).reverse = [6, 5, 4, 3, 2, 1, 0] from rfl]
    simp only [List.map_cons, List.map_nil, kappaLogNormalCharPoly_def, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  rw [Polynomial.signVariations, hlist, ← List.signVariations_map_sign]
  simp only [List.map_cons, List.map_nil, sign_one, Left.sign_neg, sign_mul,
    show SignType.sign (2 : ℝ) = 1 by norm_num, one_mul]

/-- **Table 2 Descartes bounds for all 15 feasible sign combinations** of `(a, b, c)` (plus
infeasibility of the remaining 12 combinations with `b ≤ 0 ∧ c ≤ 0`). -/
theorem table2_signVariations_bounds (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    let a := 2 * μ * κ; let b := 1 - 4 * κ * σ ^ 2 * (κ - 1)
    let c := 4 * κ * σ ^ 2 * (κ + 1) - 1; let sv := (kappaLogNormalCharPoly μ σ κ).signVariations
    (¬ (b ≤ 0 ∧ c ≤ 0)) ∧
    ((a = 0 ∧ b = 0 ∧ 0 < c → sv = 1) ∧ (a = 0 ∧ 0 < b ∧ c = 0 → sv = 1) ∧
     (a = 0 ∧ 0 < b ∧ 0 < c → sv = 1) ∧ (0 < a ∧ b = 0 ∧ 0 < c → sv = 3) ∧
     (0 < a ∧ 0 < b ∧ c = 0 → sv = 3) ∧ (a = 0 ∧ 0 < b ∧ c < 0 → sv = 1) ∧
     (a = 0 ∧ b < 0 ∧ 0 < c → sv = 3) ∧ (a < 0 ∧ b = 0 ∧ 0 < c → sv = 1) ∧
     (a < 0 ∧ 0 < b ∧ c = 0 → sv = 1) ∧ (a < 0 ∧ b < 0 ∧ 0 < c → sv = 3) ∧
     (a < 0 ∧ 0 < b ∧ c < 0 → sv = 3) ∧ (0 < a ∧ 0 < b ∧ c < 0 → sv = 3) ∧
     (0 < a ∧ b < 0 ∧ 0 < c → sv = 3) ∧ (a < 0 ∧ 0 < b ∧ 0 < c → sv = 1) ∧
     (0 < a ∧ 0 < b ∧ 0 < c → sv = 5)) := by
  refine ⟨not_charB_nonpos_and_charC_nonpos hσ hκ, ?_⟩; rw [charPoly_signVariations_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨ha, hb, hc⟩; simp only [ha, hb, hc, sign_zero, sign_pos, sign_neg]; decide

/-- Unimodality from `signVariations = 1`: `R = 1` and `f_X` is unimodal. -/
theorem unimodal_of_charPoly_signVariations_eq_one (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hsv : (kappaLogNormalCharPoly μ σ κ).signVariations = 1) :
    (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 1 ∧
      ∃ z₁ > 0, (kappaLogNormalCharPoly μ σ κ).eval z₁ = 0 ∧
        StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 (z₁ ^ (1 / κ))) ∧
        StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici (z₁ ^ (1 / κ))) ∧
        IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ (z₁ ^ (1 / κ)) := by
  have hge := charPoly_pos_roots_card_ge_one μ σ κ
  have hle := (kappaLogNormalCharPoly μ σ κ).roots_countP_pos_le_signVariations
  have hcard : (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 1 := by omega
  obtain ⟨z₁, hz₁, hr, hm, ha, hmax, _⟩ :=
    unimodal_of_charPoly_pos_roots_card_eq_one μ hσ hκ hcard
  exact ⟨hcard, z₁, hz₁, hr, hm, ha, hmax⟩

/-- **Theorem 1 item 3 (forward direction)**: if at most one of `(a, b, c)` is nonzero, then
`a = 0 ∧ 0 ≤ b ∧ 0 ≤ c`, `R = 1`, and `f_X` is unimodal. -/
theorem unimodal_of_at_most_one_charCoeff_nonzero (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hmost : (2 * μ * κ = 0 ∧ 1 - 4 * κ * σ ^ 2 * (κ - 1) = 0) ∨
      (2 * μ * κ = 0 ∧ 4 * κ * σ ^ 2 * (κ + 1) - 1 = 0) ∨
      (1 - 4 * κ * σ ^ 2 * (κ - 1) = 0 ∧ 4 * κ * σ ^ 2 * (κ + 1) - 1 = 0)) :
    (2 * μ * κ = 0 ∧ 0 ≤ 1 - 4 * κ * σ ^ 2 * (κ - 1) ∧ 0 ≤ 4 * κ * σ ^ 2 * (κ + 1) - 1) ∧
    (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 1 ∧
    ∃ z₁ > 0, (kappaLogNormalCharPoly μ σ κ).eval z₁ = 0 ∧
      StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 (z₁ ^ (1 / κ))) ∧
      StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici (z₁ ^ (1 / κ))) ∧
      IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ (z₁ ^ (1 / κ)) := by
  have hnot := not_charB_nonpos_and_charC_nonpos hσ hκ
  rcases hmost with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · have hc_pos : 0 < 4 * κ * σ ^ 2 * (κ + 1) - 1 := by
      by_contra hle; push Not at hle; exact hnot ⟨hb.le, hle⟩
    obtain ⟨hcard, hrest⟩ := unimodal_of_charPoly_signVariations_eq_one μ hσ hκ
      ((table2_signVariations_bounds μ hσ hκ).2.1 ⟨ha, hb, hc_pos⟩)
    exact ⟨⟨ha, hb.ge, hc_pos.le⟩, hcard, hrest⟩
  · have hb_pos : 0 < 1 - 4 * κ * σ ^ 2 * (κ - 1) := by
      by_contra hle; push Not at hle; exact hnot ⟨hle, hc.le⟩
    obtain ⟨hcard, hrest⟩ := unimodal_of_charPoly_signVariations_eq_one μ hσ hκ
      ((table2_signVariations_bounds μ hσ hκ).2.2.1 ⟨ha, hb_pos, hc⟩)
    exact ⟨⟨ha, hb_pos.le, hc.ge⟩, hcard, hrest⟩
  · exact absurd ⟨hb.le, hc.le⟩ hnot

/-! ### 3. Discrepancy Counterexamples and Regime Witnesses -/

/-- **Appendix A item 5 counterexample**: at `(μ, σ, κ) = (9/20, 1/10, 5/3)`, `1 < κ`,
`μ_{0.5} = x_+ = 2 ^ (3 / 5)`, `p_1 = (X - 2) * Q`, `z = 2` is the unique positive root,
`0 < f'_X` on `(0, μ_{0.5})`, and `x_+` is the unique global mode — refuting Appendix A item 5
(L1872). -/
theorem appendix_a_item5_counterexample :
    let μ : ℝ := 9 / 20; let σ : ℝ := 1 / 10; let κ : ℝ := 5 / 3
    let Q : ℝ[X] := X ^ 5 + C (1 / 2) * X ^ 4 + C (88 / 45) * X ^ 3 +
      C (41 / 45) * X ^ 2 + X + C (1 / 2)
    0 < σ ∧ 1 < κ ∧ kappaLogNormalMedian μ κ = kappaLogNormalInflection κ ∧
    kappaLogNormalCharPoly μ σ κ = (X - C 2) * Q ∧
    (∀ z > 0, (kappaLogNormalCharPoly μ σ κ).eval z = 0 ↔ z = 2) ∧
    (∀ x ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ), 0 < deriv (kappaLogNormalPDFReal μ σ κ) x) ∧
    (¬ ∃ x ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ),
      deriv (kappaLogNormalPDFReal μ σ κ) x = 0) ∧
    StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 (kappaLogNormalInflection κ)) ∧
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici (kappaLogNormalInflection κ)) ∧
    IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ (kappaLogNormalInflection κ) := by
  intro μ σ κ Q; obtain ⟨hσ, hκ1, hκ0⟩ : 0 < σ ∧ 1 < κ ∧ 0 < κ := by norm_num [σ, κ]
  have hxplus : kappaLogNormalInflection κ = (2 : ℝ) ^ (3 / 5 : ℝ) := by
    rw [kappaLogNormalInflection_def,
      show (κ + 1) / (κ - 1) = (2 : ℝ) ^ (2 : ℝ) by norm_num [κ],
      show 1 / (2 * κ) = (3 / 10 : ℝ) by norm_num [κ], ← Real.rpow_mul zero_le_two]; norm_num
  have hmed : kappaLogNormalMedian μ κ = kappaLogNormalInflection κ := by
    rw [kappaLogNormalMedian_def, hxplus,
      ← Real.kappaLog_eq_iff κ (Real.rpow_pos_of_pos two_pos _),
      Real.kappaLog_of_ne_zero hκ0.ne', Real.rpow_neg (Real.rpow_pos_of_pos two_pos _).le,
      show ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ κ = 2 by
        dsimp [κ]; rw [← Real.rpow_mul zero_le_two]; norm_num]; norm_num [μ, κ]
  have hfact : kappaLogNormalCharPoly μ σ κ = (X - C 2) * Q :=
    poly_eq_of_eval_eq fun _ ↦ by simp [μ, σ, κ, Q]; ring
  have hQ_pos : ∀ z, 0 < z → 0 < Q.eval z := fun z hz ↦ by
    simp only [Q, eval_add, eval_mul, eval_pow, eval_X, eval_C]; positivity
  have huniq : ∀ z > 0, (kappaLogNormalCharPoly μ σ κ).eval z = 0 ↔ z = 2 := fun z hz ↦ by
    rw [hfact, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.elim id fun hQ0 ↦ absurd hQ0 (hQ_pos z hz).ne', Or.inl⟩
  obtain ⟨hm, ha, hmax, _⟩ := unimodal_of_unique_pos_root_charPoly μ hσ hκ0 (by norm_num)
    (fun z hz ↦ (huniq z hz).mp)
  have hx2 : (2 : ℝ) ^ (1 / κ) = kappaLogNormalInflection κ := by
    rw [hxplus]; congr 1; norm_num [κ]
  rw [hx2] at hm ha hmax
  have hder_pos : ∀ x ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ),
      0 < deriv (kappaLogNormalPDFReal μ σ κ) x := fun x hx ↦ by
    rw [deriv_kappaLogNormalPDFReal_pos_iff_charPoly_eval_neg μ hσ hκ0 hx.1, hfact, eval_mul,
      eval_sub, eval_X, eval_C]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ((rpow_inv_rpow two_pos hκ0.ne') ▸
      Real.rpow_lt_rpow hx.1.le (by rw [hx2, ← hmed]; exact hx.2) hκ0))
      (hQ_pos (x ^ κ) (Real.rpow_pos_of_pos hx.1 κ))
  exact ⟨hσ, hκ1, hmed, hfact, huniq, hder_pos, fun ⟨x, hx, hdx⟩ ↦ (hder_pos x hx).ne' hdx,
    hm, ha, hmax⟩

/-- **Theorem 1 item 2 counterexample**: at `(1, 1, 1)`, `p_1 = (X - 1)^2 * (X^4 - 4*X - 1)`,
so `p_1.roots.countP (0 < ·) = 3` yet `p_1` has only 2 distinct positive roots (`1` and
`z_2 ∈ (1, 2)`), and `f_X` is unimodal with unique global mode `z_2`. -/
theorem theorem1_item2_counterexample :
    let μ : ℝ := 1; let σ : ℝ := 1; let κ : ℝ := 1; let Q : ℝ[X] := X ^ 4 - C 4 * X - 1
    kappaLogNormalCharPoly μ σ κ = (X - 1) ^ 2 * Q ∧
    (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 3 ∧
    ∃ z₂ ∈ Set.Ioo (1 : ℝ) 2,
      (∀ z > 0, (kappaLogNormalCharPoly μ σ κ).eval z = 0 ↔ z = 1 ∨ z = z₂) ∧
      StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 z₂) ∧
      StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici z₂) ∧
      IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ z₂ ∧
      (∀ x, x ≠ z₂ → kappaLogNormalPDFReal μ σ κ x < kappaLogNormalPDFReal μ σ κ z₂) := by
  intro μ σ κ Q
  have hfact : kappaLogNormalCharPoly μ σ κ = (X - 1) ^ 2 * Q :=
    poly_eq_of_eval_eq fun _ ↦ by simp [μ, σ, κ, Q]; ring
  have hQ_neg : ∀ z ∈ Set.Icc (0 : ℝ) 1, Q.eval z < 0 := fun z hz ↦ by
    simp only [Q, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]
    have : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have : z ^ 4 ≤ z := by nlinarith [hz.1, hz.2, sq_nonneg z]
    linarith [hz.1]
  have hQ2 : 0 < Q.eval 2 := by norm_num [Q]
  have hQ_der : ∀ z, 1 < z → 0 < Q.derivative.eval z := fun z hz ↦ by
    dsimp [Q]; simp only [derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_one,
      sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_ofNat, Nat.reduceSub]
    nlinarith [sq_nonneg z]
  have hQ_mono : StrictMonoOn Q.eval (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) Q.continuousOn fun z hz ↦ by
      rw [interior_Ici] at hz
      rw [HasDerivAt.deriv (Polynomial.hasDerivAt Q z)]; exact hQ_der z hz
  obtain ⟨z₂, hz₂_mem, hz₂_eval⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    Q.continuousOn ⟨hQ_neg 1 ⟨zero_le_one, le_rfl⟩, hQ2⟩
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans hz₂_mem.1
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, eval_zero] at hQ2; exact lt_irrefl 0 hQ2
  have hQ_sign : ∀ z > 0, (z < z₂ → Q.eval z < 0) ∧ (z₂ < z → 0 < Q.eval z) ∧
      (Q.eval z = 0 ↔ z = z₂) := fun z hz ↦
    ⟨fun hlt ↦ (le_or_gt z 1).elim (fun hz1 ↦ hQ_neg z ⟨hz.le, hz1⟩) fun hz1 ↦ by
      simpa [hz₂_eval] using hQ_mono hz1.le hz₂_mem.1.le hlt,
    fun hgt ↦ by simpa [hz₂_eval] using hQ_mono hz₂_mem.1.le (hz₂_mem.1.trans hgt).le hgt,
    ⟨fun hze ↦ (le_or_gt z 1).elim (fun hz1 ↦ absurd hze (hQ_neg z ⟨hz.le, hz1⟩).ne)
      fun hz1 ↦ hQ_mono.injOn hz1.le hz₂_mem.1.le (hze.trans hz₂_eval.symm), (· ▸ hz₂_eval)⟩⟩
  have hcount : (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 3 := by
    have hQc := pos_roots_countP_eq_one_of_unique hQ_ne hz₂_pos hz₂_eval
      (hQ_der z₂ hz₂_mem.1).ne' (fun z hz hze ↦ (hQ_sign z hz).2.2.mp hze)
    rw [hfact, show (X - 1 : ℝ[X]) = X - C 1 by rw [C_1],
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 1)) hQ_ne),
      Multiset.countP_add, hQc, Polynomial.roots_pow, Multiset.countP_nsmul,
      Polynomial.roots_X_sub_C, show ({1} : Multiset ℝ) = 1 ::ₘ 0 from rfl,
      Multiset.countP_cons, Multiset.countP_zero]
    simp only [zero_lt_one, ↓reduceIte]
  have hneg_lt : ∀ x, 0 < x → x < z₂ → x ≠ 1 →
      (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ) < 0 := fun x hx hxz hne ↦ by
    rw [rpow_one, hfact]; simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one]
    exact mul_neg_of_pos_of_neg (sq_pos_iff.mpr (sub_ne_zero.mpr hne)) ((hQ_sign x hx).1 hxz)
  have hm01 := strictMonoOn_kappaLogNormalPDFReal_of_charPoly_neg (μ := μ) one_pos one_pos
    (convex_Ioc 0 1) (fun _ hx ↦ hx.1) fun x hx ↦ by
      rw [interior_Ioc] at hx; exact hneg_lt x hx.1 (hx.2.trans hz₂_mem.1) hx.2.ne
  have hm1z2 := strictMonoOn_kappaLogNormalPDFReal_of_charPoly_neg (μ := μ) one_pos one_pos
    (convex_Icc 1 z₂) (fun _ hx ↦ zero_lt_one.trans_le hx.1) fun x hx ↦ by
      rw [interior_Icc] at hx; exact hneg_lt x (zero_lt_one.trans hx.1) hx.2 hx.1.ne'
  have hm : StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 z₂) := fun x hx y hy hxy ↦
    (le_or_gt y 1).elim (fun hy1 ↦ hm01 ⟨hx.1, hxy.le.trans hy1⟩ ⟨hy.1, hy1⟩ hxy) fun hy1 ↦
      (lt_trichotomy x 1).elim
        (fun h ↦ (hm01 ⟨hx.1, h.le⟩ ⟨zero_lt_one, le_rfl⟩ h).trans
          (hm1z2 ⟨le_rfl, hz₂_mem.1.le⟩ ⟨hy1.le, hy.2⟩ hy1))
        (fun h ↦ h.elim (fun h ↦ by rw [h]; exact hm1z2 ⟨le_rfl, hz₂_mem.1.le⟩ ⟨hy1.le, hy.2⟩ hy1)
          fun h ↦ hm1z2 ⟨h.le, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy)
  have ha := strictAntiOn_kappaLogNormalPDFReal_of_charPoly_pos (μ := μ) one_pos one_pos
    (convex_Ici z₂) (fun _ hx ↦ hz₂_pos.trans_le hx) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [rpow_one, hfact]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one]
      exact mul_pos (sq_pos_iff.mpr (sub_ne_zero.mpr (hz₂_mem.1.trans hx).ne'))
        ((hQ_sign x (hz₂_pos.trans hx)).2.1 hx)
  have hg := isUniqueGlobalMax_kappaLogNormalPDFReal_of_mono_anti hz₂_pos
    (kappaLogNormalPDFReal_pos μ one_pos κ hz₂_pos) hm ha
  exact ⟨hfact, hcount, z₂, hz₂_mem, fun z hz ↦ by
    rw [hfact]; simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, mul_eq_zero,
      sq_eq_zero_iff, sub_eq_zero, (hQ_sign z hz).2.2], hm, ha, hg.1, hg.2⟩

/-- **Theorem 1 item 3 converse counterexample**: at `(0, 1, 1)`, `μ = 0` and `R = 1` (unimodal),
yet `b = 1 ≠ 0` and `c = 7 ≠ 0`. -/
theorem theorem1_item3_converse_counterexample :
    let μ : ℝ := 0; let σ : ℝ := 1; let κ : ℝ := 1
    μ = 0 ∧ (1 - 4 * κ * σ ^ 2 * (κ - 1) ≠ 0) ∧ (4 * κ * σ ^ 2 * (κ + 1) - 1 ≠ 0) ∧
    (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 1 ∧
    ∃ z₁ > 0, (kappaLogNormalCharPoly μ σ κ).eval z₁ = 0 ∧
      StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 z₁) ∧
      StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici z₁) ∧
      IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ z₁ := by
  intro μ σ κ
  have hb : 1 - 4 * κ * σ ^ 2 * (κ - 1) = 1 := by norm_num [μ, σ, κ]
  have hc : 4 * κ * σ ^ 2 * (κ + 1) - 1 = 7 := by norm_num [μ, σ, κ]
  have hsv := (table2_signVariations_bounds μ one_pos one_pos).2.2.2.1
    ⟨by norm_num [μ, κ], by rw [hb]; exact zero_lt_one, by rw [hc]; norm_num⟩
  obtain ⟨hcard, z₁, hz₁, hr, hm, ha, hmax⟩ :=
    unimodal_of_charPoly_signVariations_eq_one μ one_pos one_pos hsv
  simp only [div_one, Real.rpow_one] at hm ha hmax
  exact ⟨rfl, by rw [hb]; exact one_ne_zero, by rw [hc]; norm_num, hcard, z₁, hz₁, hr, hm, ha,
    hmax⟩

/-- **Remark `On bimodality` (L670) witness for `κ < 1`**: at `(4, 3, 4/5)`, `p_1` has three
distinct positive roots `1/5 < z_1 < 1 < z_2 < 3 < z_3 < 10`, giving a bimodal PDF. -/
theorem bimodal_kappa_lt_one_witness :
    let μ : ℝ := 4; let σ : ℝ := 3; let κ : ℝ := 4 / 5
    0 < σ ∧ 0 < κ ∧ κ < 1 ∧ (kappaLogNormalCharPoly μ σ κ).eval (1 / 5) < 0 ∧
    0 < (kappaLogNormalCharPoly μ σ κ).eval 1 ∧ (kappaLogNormalCharPoly μ σ κ).eval 3 < 0 ∧
    0 < (kappaLogNormalCharPoly μ σ κ).eval 10 ∧
    ∃ z₁ ∈ Set.Ioo (1 / 5 : ℝ) 1, ∃ z₂ ∈ Set.Ioo (1 : ℝ) 3, ∃ z₃ ∈ Set.Ioo (3 : ℝ) 10,
      (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 3 ∧
      IsLocalMax (kappaLogNormalPDFReal μ σ κ) (z₁ ^ (1 / κ)) ∧
      IsLocalMax (kappaLogNormalPDFReal μ σ κ) (z₃ ^ (1 / κ)) := by
  intro μ σ κ; set p := kappaLogNormalCharPoly μ σ κ
  obtain ⟨hσ, hκ0, hκ1⟩ : 0 < σ ∧ 0 < κ ∧ κ < 1 := by norm_num [σ, κ]
  have hp15 : p.eval (1 / 5) < 0 := by
    simp only [p, μ, σ, κ, kappaLogNormalCharPoly_eval]; norm_num
  have hp1 : 0 < p.eval 1 := by simp only [p, μ, σ, κ, kappaLogNormalCharPoly_eval]; norm_num
  have hp3 : p.eval 3 < 0 := by simp only [p, μ, σ, κ, kappaLogNormalCharPoly_eval]; norm_num
  have hp10 : 0 < p.eval 10 := by simp only [p, μ, σ, κ, kappaLogNormalCharPoly_eval]; norm_num
  obtain ⟨z₁, hz₁, hr₁⟩ := intermediate_value_Ioo (by norm_num : (1 / 5 : ℝ) ≤ 1)
    p.continuousOn ⟨hp15, hp1⟩
  obtain ⟨z₂, hz₂, hr₂⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 3)
    p.continuousOn ⟨hp3, hp1⟩
  obtain ⟨z₃, hz₃, hr₃⟩ := intermediate_value_Ioo (by norm_num : (3 : ℝ) ≤ 10)
    p.continuousOn ⟨hp3, hp10⟩
  obtain ⟨hcount, _, _, _, _, hloc1, hloc3⟩ := bimodal_of_three_distinct_pos_roots_charPoly μ
    hσ hκ0 (lt_trans (by norm_num) hz₁.1) (hz₁.2.trans hz₂.1) (hz₂.2.trans hz₃.1) hr₁ hr₂ hr₃
  exact ⟨hσ, hκ0, hκ1, hp15, hp1, hp3, hp10, z₁, hz₁, z₂, hz₂, z₃, hz₃, hcount, hloc1, hloc3⟩

/-- **Remark `On bimodality` (L670) witness for `κ > 1`**: at `(-1, 1/2, 2)`, `p_1` is strictly
increasing on `[0, ∞)` with a unique positive root `z_1 ∈ (0, 1)`, giving a unimodal PDF. -/
theorem unimodal_kappa_gt_one_witness :
    let μ : ℝ := -1; let σ : ℝ := 1 / 2; let κ : ℝ := 2
    0 < σ ∧ 1 < κ ∧ (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) = 1 ∧
    ∃ z₁ ∈ Set.Ioo (0 : ℝ) 1, (kappaLogNormalCharPoly μ σ κ).eval z₁ = 0 ∧
      StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 (z₁ ^ (1 / κ))) ∧
      StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici (z₁ ^ (1 / κ))) ∧
      IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ (z₁ ^ (1 / κ)) ∧
      (∀ x, x ≠ z₁ ^ (1 / κ) →
        kappaLogNormalPDFReal μ σ κ x < kappaLogNormalPDFReal μ σ κ (z₁ ^ (1 / κ))) := by
  intro μ σ κ; set p := kappaLogNormalCharPoly μ σ κ
  obtain ⟨hσ, hκ1, hκ0⟩ : 0 < σ ∧ 1 < κ ∧ 0 < κ := by norm_num [σ, κ]
  have hp_eq : p = X ^ 6 + C 4 * X ^ 5 - X ^ 4 + C 8 * X ^ 3 + C 5 * X ^ 2 + C 4 * X - 1 :=
    poly_eq_of_eval_eq fun _ ↦ by simp [p, μ, σ, κ]; ring
  have hder_pos : ∀ z ≥ 0, 0 < p.derivative.eval z := fun z hz ↦ by
    rw [hp_eq]; simp only [derivative_sub, derivative_add, derivative_X_pow,
      derivative_C_mul_X_pow, derivative_C_mul_X, derivative_one, sub_zero, eval_add, eval_sub,
      eval_mul, eval_C, eval_pow, eval_X, Nat.cast_ofNat, Nat.reduceSub]
    have : 0 < 5 * z ^ 2 - z + 6 := by nlinarith [sq_nonneg (10 * z - 1)]
    nlinarith [show 0 ≤ 6 * z ^ 5 by positivity,
      show 0 ≤ 4 * z ^ 2 * (5 * z ^ 2 - z + 6) by positivity]
  have hp_mono : StrictMonoOn p.eval (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) p.continuousOn fun z hz ↦ by
      rw [interior_Ici] at hz
      rw [HasDerivAt.deriv (Polynomial.hasDerivAt p z)]; exact hder_pos z hz.le
  obtain ⟨z₁, hz₁, hr₁⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) p.continuousOn
    ⟨show p.eval 0 < 0 by rw [hp_eq]; norm_num, show 0 < p.eval 1 by rw [hp_eq]; norm_num⟩
  have huniq : ∀ z > 0, p.eval z = 0 → z = z₁ := fun z hz hze ↦
    hp_mono.injOn hz.le hz₁.1.le (hze.trans hr₁.symm)
  obtain ⟨hm, ha, hmax, hstr⟩ := unimodal_of_unique_pos_root_charPoly μ hσ hκ0 hz₁.1 huniq
  exact ⟨hσ, hκ1, pos_roots_countP_eq_one_of_unique (kappaLogNormalCharPoly_ne_zero μ σ κ)
    hz₁.1 hr₁ (hder_pos z₁ hz₁.1.le).ne' huniq, z₁, hz₁, hr₁, hm, ha, hmax, hstr⟩

end Papers.arxiv_2505_14713
