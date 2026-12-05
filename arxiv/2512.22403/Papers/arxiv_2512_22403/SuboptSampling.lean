/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.SelectionBounds
public import Papers.arxiv_2512_22403.ConcentrationEvents

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Mis-Ordering Count and Suboptimal Source Sampling Bounds

Formalizes the sublinear empirical-mean mis-ordering count bound, the `O(K / (t^2 * r^2))`
suboptimal-source sampling tail bound, and the summability and `O(1)` tail-sum bound for
`(suboptBoundedEvent δ aStar t)ᶜ` in `arXiv:2512.22403` (`arXiv_v0.tex`, Section IV-B Lemma 3,
Section VI-C3, Section VI-D3, and Section VI-F Lemma 8) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22403.misorderCount`, `Papers.arxiv_2512_22403.misorderThresholdT31`,
  `Papers.arxiv_2512_22403.misordering_count_tail_le`
- `Papers.arxiv_2512_22403.exploreCostT3`,
  `Papers.arxiv_2512_22403.subopt_sourceCount_gt_sqrt_le_exact`,
  `Papers.arxiv_2512_22403.subopt_sourceCount_gt_sqrt_le`
- `Papers.arxiv_2512_22403.measureReal_suboptBoundedEvent_compl_le`,
  `Papers.arxiv_2512_22403.summable_suboptBoundedEvent_compl`,
  `Papers.arxiv_2512_22403.tsum_suboptBoundedEvent_compl_le`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Lemma 3 (`\label{le:sub-opt_source_is_drawn_at_most_n0.5}`,
  Section VI-C3), Lemma 8 (`\label{le:numer_of_mis-orering_is_sublinear}`), and Section VI-D3
  (`\label{a:proof_of_expect_stop_time}`).

## Formalization notes

None beyond inheriting the explicit exploration-constant lower bound of Lemma 1 (see
`README.md#formalization-notes`
Item 3).
-/

public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Elementary Analytic and Conditional-Expectation Helpers -/

section Helpers

private lemma one_lt_log_of_three_lt {x : ℝ} (hx : 3 < x) : 1 < Real.log x :=
  (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma sum_Ico_sub_succ' (g : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [add_assoc, add_zero, Nat.add_sub_of_le hmn] using
    Finset.sum_range_sub' (fun k ↦ g (m + k)) (n - m)

private lemma mul_one_add_log_lt_div_six_sqrt {a x : ℝ} (ha : 2 ≤ a)
    (hx : 576 * a ^ 2 * (Real.log (24 * a)) ^ 2 ≤ x) :
    a * (1 + Real.log x) < (1 / 6 : ℝ) * Real.sqrt x := by
  let u : ℝ := Real.log (24 * a)
  have hu1 : 1 < u := one_lt_log_of_three_lt (by linarith)
  have hau_pos : 0 < 24 * a * u := by positivity
  have hsq : (24 * a * u) ^ 2 ≤ x := by nlinarith only [hx]
  let y : ℝ := Real.sqrt x / (24 * a * u)
  have hy1 : 1 ≤ y := (one_le_div hau_pos).mpr <| by
    rw [← Real.sqrt_sq hau_pos.le]; exact Real.sqrt_le_sqrt hsq
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hsqrt_eq : Real.sqrt x = 24 * a * u * y := by dsimp only [y]; field_simp [hau_pos.ne']
  have hlog_x : Real.log x = 2 * u + 2 * Real.log u + 2 * Real.log y := by
    rw [← Real.sq_sqrt (le_trans (sq_nonneg _) hsq), Real.log_pow, hsqrt_eq,
      Real.log_mul (by positivity : (24 * a * u) ≠ 0) hy_pos.ne',
      Real.log_mul (by positivity : (24 * a) ≠ 0) (by positivity : u ≠ 0)]
    push_cast; dsimp only [u]; ring
  have hlt : 1 + Real.log x < 4 * u * y := by
    rw [hlog_x]; nlinarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < u),
      Real.log_le_sub_one_of_pos hy_pos, hu1, hy1]
  rw [hsqrt_eq]; linarith [mul_lt_mul_of_pos_left hlt (by linarith : 0 < a)]

private lemma sum_Ico_inv_pow_five_le {j₀ t : ℕ} (hj₀ : 2 ≤ j₀) :
    ∑ s ∈ Finset.Ico j₀ t, (1 : ℝ) / (s : ℝ) ^ 5 ≤ 1 / (4 * ((j₀ : ℝ) - 1) ^ 4) := by
  by_cases hjt : j₀ ≤ t
  · let g : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) - 1) ^ 4)
    have hterm : ∀ s ∈ Finset.Ico j₀ t, (1 : ℝ) / (s : ℝ) ^ 5 ≤ g s - g (s + 1) := fun s hs ↦ by
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hj₀.trans (Finset.mem_Ico.mp hs).1
      have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
      have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
      rw [show g (s + 1) = 1 / (4 * (s : ℝ) ^ 4) by dsimp only [g]; push_cast; ring_nf]; dsimp [g]
      have hdiff : 1 / (4 * ((s : ℝ) - 1) ^ 4) - 1 / (4 * (s : ℝ) ^ 4) - 1 / (s : ℝ) ^ 5 =
          (10 * (s : ℝ) ^ 2 * ((s : ℝ) - 2) + 15 * (s : ℝ) - 4) /
            (4 * ((s : ℝ) - 1) ^ 4 * (s : ℝ) ^ 5) := by field_simp [hs0.ne', hs1.ne']; ring
      linarith [div_nonneg (by nlinarith [sq_nonneg (s : ℝ)] :
        0 ≤ 10 * (s : ℝ) ^ 2 * ((s : ℝ) - 2) + 15 * (s : ℝ) - 4)
        (by positivity : 0 ≤ 4 * ((s : ℝ) - 1) ^ 4 * (s : ℝ) ^ 5)]
    have hgt_nn : 0 ≤ g t := by dsimp only [g]; positivity
    exact (Finset.sum_le_sum hterm).trans (by
      rw [sum_Ico_sub_succ' g hjt]; dsimp only [g] at hgt_nn ⊢; linarith)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have hprod : (1 + x) * Real.exp (-x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x)
      (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  rw [div_le_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))),
    show (1 + 1 / x) * (1 - Real.exp (-x)) = 1 + (1 - (1 + x) * Real.exp (-x)) / x by
      field_simp [hx.ne']; ring]
  linarith [div_nonneg (sub_nonneg.mpr hprod) hx.le]

private lemma two_mul_exp_neg_three_eighths_sqrt_le {t : ℕ} (ht : 0 < t) :
    2 * Real.exp (-(3 / 8 : ℝ) * Real.sqrt t) ≤ 2500 / (t : ℝ) ^ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let x : ℝ := (3 / 8 : ℝ) * Real.sqrt t
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hexp_ge : x ^ 4 / 24 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, pow_zero,
      div_one, zero_add, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
    linarith [show 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 by positivity]
  have hneg : Real.exp (-x) ≤ 24 / x ^ 4 := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos 4)]
    have h := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (Real.exp_pos x).le)
    rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h; linarith
  have hx4 : x ^ 4 = (81 / 4096 : ℝ) * (t : ℝ) ^ 2 := by
    dsimp only [x]; rw [mul_pow, show (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 by ring,
      Real.sq_sqrt ht_pos.le]; ring
  have hbound : 2 * (24 / x ^ 4) ≤ 2500 / (t : ℝ) ^ 2 := by
    rw [hx4, show 2 * (24 / ((81 / 4096 : ℝ) * (t : ℝ) ^ 2)) = (196608 / 81 : ℝ) / (t : ℝ) ^ 2 by
      field_simp [ht_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  rw [show -(3 / 8 : ℝ) * Real.sqrt t = -x by dsimp only [x]; ring]; linarith

private lemma tsum_ite_inv_sq_le {T : ℕ} (hT : 2 ≤ T) :
    ∑' t : ℕ, (if T ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) ≤ 2 / (T : ℝ) := by
  let f : ℕ → ℝ := fun t ↦ if T ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [f]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp only [f]; split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  refine le_of_tendsto hf_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
  by_cases hTN : T ≤ N
  · have hsplit : ∑ t ∈ Finset.range N, f t = ∑ t ∈ Finset.Ico T N, (1 : ℝ) / (t : ℝ) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico f hTN, Finset.sum_eq_zero fun t ht ↦ by
        dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) (by omega),
        zero_add]
      exact Finset.sum_congr rfl fun t ht ↦ by
        dsimp [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp ht).1 h
    let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) - 1)
    have hterm : ∀ t ∈ Finset.Ico T N, (1 : ℝ) / (t : ℝ) ^ 2 ≤ g t - g (t + 1) := fun t ht ↦ by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hT.trans (Finset.mem_Ico.mp ht).1
      have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
      have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
      rw [show g (t + 1) = 1 / (t : ℝ) by dsimp only [g]; push_cast; ring_nf]; dsimp only [g]
      have hdiff : 1 / ((t : ℝ) - 1) - 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 =
          1 / (((t : ℝ) - 1) * (t : ℝ) ^ 2) := by field_simp [ht0.ne', ht1.ne']; ring
      linarith [show 0 ≤ 1 / (((t : ℝ) - 1) * (t : ℝ) ^ 2) by positivity]
    have hgN_nn : 0 ≤ g N := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hT.trans hTN
      dsimp only [g]; exact div_nonneg zero_le_one (by linarith)
    have hgT_le : g T ≤ 2 / (T : ℝ) := by
      dsimp only [g]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    rw [hsplit]; exact (Finset.sum_le_sum hterm).trans (by rw [sum_Ico_sub_succ' g hTN]; linarith)
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) (by omega)]
    positivity

private lemma exploreConst_lower_bounds {K : ℕ} (hK : 2 ≤ K) {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) :
    80 ≤ C / (K : ℝ) ∧ 160 ≤ C ∧ (K : ℝ) * c₁ ≤ C := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have : 0 ≤ 4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) := by positivity
  exact ⟨(le_div_iff₀ (by linarith : (0 : ℝ) < K)).mpr (by nlinarith), by nlinarith, by nlinarith⟩

private lemma condExp_indicator_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[mΩ] S) :
    ∀ᵐ ω ∂P, 0 ≤ P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∧
      P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 := by
  have h0 : 0 ≤ᵐ[P] P[S.indicator (fun _ ↦ (1 : ℝ)) | m] := condExp_nonneg
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : P[S.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
    simpa only [condExp_const hm (1 : ℝ)] using condExp_mono (μ := P)
      ((integrable_const (1 : ℝ)).indicator hS) (integrable_const 1)
      (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]) (m := m)
  filter_upwards [h0, h1] with ω hω0 hω1 using ⟨by simpa only [Pi.zero_apply] using hω0, hω1⟩

private lemma condExp_indicator_sub_sq_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[mΩ] S) :
    let ind : Ω → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    let p : Ω → ℝ := P[ind | m]
    P[fun ω ↦ (ind ω - p ω) ^ 2 | m] =ᵐ[P] fun ω ↦ p ω * (1 - p ω) := by
  intro ind p
  have hind_int : Integrable ind P := (integrable_const (1 : ℝ)).indicator hS
  have hp_mem := condExp_indicator_mem_Icc (P := P) hm hS
  have hp2_int : Integrable (p ^ 2) P :=
    Integrable.of_bound ((stronglyMeasurable_condExp.pow 2).mono hm).aestronglyMeasurable 1
      (by filter_upwards [hp_mem] with ω ⟨h0, h1⟩
          rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hpi_int : Integrable (p * ind) P := Integrable.of_bound
    ((stronglyMeasurable_condExp.mono hm).mul
      (stronglyMeasurable_const.indicator hS)).aestronglyMeasurable 1
    (by filter_upwards [hp_mem] with ω ⟨h0, h1⟩
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        dsimp only [ind]; by_cases hω : ω ∈ S <;> simp [hω, h1])
  have hce_p2 : P[p ^ 2 | m] = p ^ 2 :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hp2_int
  have hce_pi : P[p * ind | m] =ᵐ[P] p ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      hpi_int hind_int] with ω hω using by simpa only [Pi.mul_apply, Pi.pow_apply, sq] using hω
  rw [show (fun ω ↦ (ind ω - p ω) ^ 2) = (p ^ 2 - (2 : ℝ) • (p * ind)) + ind by
    ext ω; simp only [ind, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul]
    by_cases hω : ω ∈ S <;> [ (simp [hω]; ring) ; simp [hω] ]]
  filter_upwards [condExp_add (hp2_int.sub (hpi_int.smul (2 : ℝ))) hind_int m,
    condExp_sub hp2_int (hpi_int.smul (2 : ℝ)) m, condExp_smul (2 : ℝ) (p * ind) m, hce_pi]
    with ω ha hs hsm hpi
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at *
  rw [ha, hs, hce_p2, hsm, hpi, Pi.pow_apply]; change (p ω) ^ 2 - 2 * (p ω) ^ 2 + p ω = _; ring

end Helpers

/-! ### Sublinear Mis-Ordering Count -/

section MisorderCount

variable {Ω 𝒳 : Type*} {K : ℕ}

/-- Number of rounds `s < t` during which source `k` achieves an empirical mean at least as
large as every other source `m ≠ k`. -/
noncomputable def misorderCount (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ s ∈ Finset.range t,
    if ∀ m : Fin K, m ≠ k →
        sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω
    then 1 else 0
lemma misorderCount_def (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) :
    misorderCount δ pred X₁ X₂ k t ω = ∑ s ∈ Finset.range t,
      if ∀ m : Fin K, m ≠ k →
          sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω
      then 1 else 0 := by rfl

/-- Horizon threshold `T_{3,1} = 576 * (C / K) ^ 2 * (log (24 * C / K)) ^ 2` ensuring
`(C / K) * (1 + log t) < (1 / 6) * √t` for all `t ≥ T_{3,1}`. -/
noncomputable def misorderThresholdT31 (K : ℕ) (C : ℝ) : ℝ :=
  576 * (C / (K : ℝ)) ^ 2 * (Real.log (24 * C / (K : ℝ))) ^ 2
lemma misorderThresholdT31_def (K : ℕ) (C : ℝ) :
    misorderThresholdT31 K C = 576 * (C / (K : ℝ)) ^ 2 * (Real.log (24 * C / (K : ℝ))) ^ 2 := by rfl

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)} {δ : ℕ → Ω → Fin K}
  {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}

/-- Tail bound showing that the cumulative empirical-mean mis-ordering count for any suboptimal
source `k ≠ aStar` exceeds `(1 / 2) * √t - C / K - C * log t / K` with probability at most
`64 * K / t ^ 2 * (1 / (1 - exp (-(r ^ 2 / 512))) + 2)`. -/
theorem misordering_count_tail_le [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hpred : IsPredStrategy ℱ 𝒢 pred) (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {aStar : Fin K} (k : Fin K) (hk : k ≠ aStar) {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ}
    (hM : 0 < M) (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁) (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) {t : ℕ}
    (ht : max (max 576 (misorderThresholdT31 K C))
      (16 * (empiricalMeanThresholdT2 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C + 2) ^ 2) ≤ (t : ℝ)) :
    let r := suboptGap P₁ P₂ 𝒢 aStar
    P.real {ω | (1 / 2 : ℝ) * Real.sqrt t - C / (K : ℝ) - C * Real.log t / (K : ℝ) ≤
        (misorderCount δ pred X₁ X₂ k t ω : ℝ)} ≤
      64 * (K : ℝ) / (t : ℝ) ^ 2 * (1 / (1 - Real.exp (-(r ^ 2 / 512))) + 2) := by
  intro r
  obtain ⟨hCK_ge, _, _⟩ := exploreConst_lower_bounds hK (lt_of_lt_of_le (by positivity) hc₁) hC
  have ht576 : (576 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht31 := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht2 := (le_max_right _ _).trans ht
  have hlog_bd : (C / (K : ℝ)) * (1 + Real.log t) < (1 / 6 : ℝ) * Real.sqrt t :=
    mul_one_add_log_lt_div_six_sqrt (by linarith)
      (by rw [misorderThresholdT31_def] at ht31; simpa only [mul_div_assoc] using ht31)
  have hthird_lt : (1 / 3 : ℝ) * Real.sqrt t <
      (1 / 2 : ℝ) * Real.sqrt t - C / (K : ℝ) - C * Real.log t / (K : ℝ) := by
    linarith [show (C / (K : ℝ)) * (1 + Real.log t) = C / (K : ℝ) + C * Real.log t / (K : ℝ) by
      ring]
  have hsqrt_ge24 : (24 : ℝ) ≤ Real.sqrt t := by
    rw [show (24 : ℝ) = Real.sqrt 576 by
      rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht576
  let j₀ : ℕ := Nat.floor ((1 / 3 : ℝ) * Real.sqrt t)
  have hj₀_ge8 : 8 ≤ j₀ := Nat.le_floor (by push_cast; linarith)
  have hj₀_le_t : j₀ ≤ t := by
    have : Real.sqrt t ≤ (t : ℝ) := (Real.sqrt_le_sqrt
      (by nlinarith : (t : ℝ) ≤ (t : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact_mod_cast (Nat.floor_le (by positivity)).trans
      (by linarith : (1 / 3 : ℝ) * Real.sqrt t ≤ t)
  have hquarter_le : (1 / 4 : ℝ) * Real.sqrt t ≤ (j₀ : ℝ) - 1 := by
    have hlt := Nat.lt_floor_add_one ((1 / 3 : ℝ) * Real.sqrt t); dsimp only [j₀] at hlt ⊢; linarith
  let Mis : ℕ → Set Ω := fun s ↦ {ω | ∃ k' : Fin K, k' ≠ aStar ∧
    sourceEmpiricalMean δ pred X₁ X₂ aStar s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k' s ω}
  have hsub : {ω | (1 / 2 : ℝ) * Real.sqrt t - C / (K : ℝ) - C * Real.log t / (K : ℝ) ≤
        (misorderCount δ pred X₁ X₂ k t ω : ℝ)} ⊆ ⋃ s ∈ Finset.Ico j₀ t, Mis s := fun ω hω ↦ by
    have hgt : j₀ < misorderCount δ pred X₁ X₂ k t ω := by
      exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (hthird_lt.trans_le hω)
    let f : ℕ → ℕ := fun s ↦ if ∀ m : Fin K, m ≠ k →
        sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω
      then 1 else 0
    have hsplit : misorderCount δ pred X₁ X₂ k t ω =
        ∑ s ∈ Finset.range j₀, f s + ∑ s ∈ Finset.Ico j₀ t, f s := by
      rw [misorderCount_def, ← Finset.sum_range_add_sum_Ico _ hj₀_le_t]
    have hhead : ∑ s ∈ Finset.range j₀, f s ≤ j₀ :=
      (Finset.sum_le_sum (g := fun _ ↦ 1) fun s _ ↦ by
        dsimp only [f]; split_ifs <;> omega).trans_eq (by simp)
    obtain ⟨s, hs_mem, hfs⟩ : ∃ s ∈ Finset.Ico j₀ t, f s ≠ 0 := by
      by_contra hnone; push Not at hnone; have := Finset.sum_eq_zero hnone; omega
    refine Set.mem_biUnion hs_mem ⟨k, hk, ?_⟩
    have hcond : ∀ m : Fin K, m ≠ k →
        sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω := by
      dsimp only [f] at hfs; by_contra hc; simp [hc] at hfs
    exact hcond aStar hk.symm
  have hT2_pos : 0 < empiricalMeanThresholdT2 K M r c₁ C := by
    rw [empiricalMeanThresholdT2_def]
    exact lt_of_lt_of_le (by rw [optDevThresholdT21_def]; exact Real.exp_pos _) (le_max_right _ _)
  have hT2_lt_s : ∀ s ∈ Finset.Ico j₀ t, empiricalMeanThresholdT2 K M r c₁ C < (s : ℝ) := by
    intro s hs
    have h4 : 4 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * (empiricalMeanThresholdT2 K M r c₁ C + 2))]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [show (j₀ : ℝ) ≤ (s : ℝ) by exact_mod_cast (Finset.mem_Ico.mp hs).1]
  have hterm : ∀ s ∈ Finset.Ico j₀ t, P.real (Mis s) ≤
      (K : ℝ) * (1 / (1 - Real.exp (-(r ^ 2 / 512))) + 2) * ((1 : ℝ) / (s : ℝ) ^ 5) := fun s hs ↦
    ((empiricalMean_misordering_prob_le hK hSrc hP₁ hP₂ h𝒢 hpred hPol hgStar hr hM
      (hReg s) hc₁ hC (hT2_lt_s s hs)).1).trans_eq (by ring)
  have hcoeff_nn : 0 ≤ (K : ℝ) * (1 / (1 - Real.exp (-(r ^ 2 / 512))) + 2) := by
    have : 0 < 1 - Real.exp (-(r ^ 2 / 512)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    positivity
  have hpow4_le : 1 / (4 * ((j₀ : ℝ) - 1) ^ 4) ≤ 64 / (t : ℝ) ^ 2 := by
    have hq_pos : 0 < (1 / 4 : ℝ) * Real.sqrt t := by positivity
    have hpow := pow_le_pow_left₀ hq_pos.le hquarter_le 4
    have hq4 : 4 * ((1 / 4 : ℝ) * Real.sqrt t) ^ 4 = (t : ℝ) ^ 2 / 64 := by
      rw [mul_pow, show (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by linarith)]; ring
    have hj_pos : (0 : ℝ) < (j₀ : ℝ) - 1 := lt_of_lt_of_le hq_pos hquarter_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact ((((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ((Finset.sum_le_sum hterm).trans_eq
      (Finset.mul_sum ..).symm)).trans (mul_le_mul_of_nonneg_left
      ((sum_Ico_inv_pow_five_le (by omega : 2 ≤ j₀)).trans hpow4_le) hcoeff_nn)).trans_eq (by ring)

end MisorderCount

/-! ### Suboptimal Source Sampling Bounds and Tail Summability -/

section SuboptSamplingBounds

/-- Finite horizon threshold `T₃` beyond which each suboptimal source exceeds `√t` selections
with probability `O(K / (t ^ 2 * r ^ 2))`. -/
noncomputable def exploreCostT3 (K : ℕ) (M r c₁ C : ℝ) : ℕ :=
  Nat.ceil (max (max (max 576 (misorderThresholdT31 K C))
    (16 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ^ 2)) (576 * C ^ 2 * (Real.log (24 * C)) ^ 2))
lemma exploreCostT3_def (K : ℕ) (M r c₁ C : ℝ) :
    exploreCostT3 K M r c₁ C = Nat.ceil (max (max (max 576 (misorderThresholdT31 K C))
      (16 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ^ 2))
      (576 * C ^ 2 * (Real.log (24 * C)) ^ 2)) := by rfl

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {K : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}
  {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}

/-- Exact tail bound on `sourceCount δ k t > √t` for `k ≠ aStar` and `t ≥ exploreCostT3`. -/
theorem subopt_sourceCount_gt_sqrt_le_exact [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hpred : IsPredStrategy ℱ 𝒢 pred) (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {aStar : Fin K} (k : Fin K) (hk : k ≠ aStar) {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ}
    (hM : 0 < M) (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁) (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {t : ℕ} (ht : exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C ≤ t) :
    let r := suboptGap P₁ P₂ 𝒢 aStar
    P.real {ω | Real.sqrt t < (sourceCount δ k t ω : ℝ)} ≤
      2 * Real.exp (-(3 / 8 : ℝ) * Real.sqrt t) +
        64 * (K : ℝ) / (t : ℝ) ^ 2 * (3 + 512 / r ^ 2) := by
  intro r
  obtain ⟨_, hC160, _⟩ := exploreConst_lower_bounds hK (lt_of_lt_of_le (by positivity) hc₁) hC
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have ht_max : max (max (max 576 (misorderThresholdT31 K C))
      (16 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ^ 2))
      (576 * C ^ 2 * (Real.log (24 * C)) ^ 2) ≤ (t : ℝ) := by
    rw [exploreCostT3_def] at ht; exact (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have ht_mis := (le_max_left _ _).trans ht_max; have ht_C := (le_max_right _ _).trans ht_max
  have ht576 : (576 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ht_mis)
  have ht1 : 1 ≤ t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ))
  let ind : ℕ → Ω → ℝ := fun s ↦ {ω | δ s ω = k}.indicator (fun _ ↦ 1)
  let p : ℕ → Ω → ℝ := fun s ↦ P[ind s | ℱ s]; let d : ℕ → Ω → ℝ := fun s ω ↦ ind s ω - p s ω
  let Et : Ω → ℝ := fun ω ↦
    (misorderCount δ pred X₁ X₂ k t ω : ℝ) + C / (K : ℝ) + C * Real.log t / (K : ℝ)
  have hp_sum_ae : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, p s ω ≤ Et ω := by
    filter_upwards [ae_all_iff.mpr fun s ↦ hPol s k] with ω hω
    have hstep : ∀ s ∈ Finset.range t, p s ω ≤
        (if ∀ m : Fin K, m ≠ k →
            sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω
          then (1 : ℝ) else 0) + exploreRate C s / (K : ℝ) := fun s _ ↦ by
      rw [show p s ω = _ from hω s]
      by_cases hex : exploitSource δ pred X₁ X₂ s ω = k
      · simp only [hex, ↓reduceIte, mul_one]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun m _ ↦ exploitSource_eq_imp_ge hex m) h]
        linarith [exploreRate_nonneg (by linarith : 0 ≤ C) s]
      · simp only [hex, ↓reduceIte, mul_zero]; split_ifs <;> linarith
    have hsum1 := (Finset.sum_le_sum hstep).trans_eq (Finset.sum_add_distrib ..)
    have hmis_eq : (∑ s ∈ Finset.range t, if ∀ m : Fin K, m ≠ k →
        sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω
        then (1 : ℝ) else 0) = (misorderCount δ pred X₁ X₂ k t ω : ℝ) := by
      rw [misorderCount_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    have hexp_le : ∑ s ∈ Finset.range t, exploreRate C s / (K : ℝ) ≤
        C / (K : ℝ) + C * Real.log t / (K : ℝ) := by
      rw [← Finset.sum_div]; exact (div_le_div_of_nonneg_right
        (sum_exploreRate_le (by linarith) ht1) hK_pos.le).trans_eq (by ring)
    dsimp only [Et]; linarith
  have hdecomp : P.real {ω | Real.sqrt t < (sourceCount δ k t ω : ℝ)} ≤
      P.real {ω | (1 / 2 : ℝ) * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω} +
      P.real {ω | (1 / 2 : ℝ) * Real.sqrt t - C / (K : ℝ) - C * Real.log t / (K : ℝ) ≤
        (misorderCount δ pred X₁ X₂ k t ω : ℝ)} := by
    rw [measureReal_congr (show ({ω | Real.sqrt t < (sourceCount δ k t ω : ℝ)} : Set Ω) =ᵐ[P]
        {ω | Real.sqrt t < (sourceCount δ k t ω : ℝ) ∧ ∑ s ∈ Finset.range t, p s ω ≤ Et ω} by
      filter_upwards [hp_sum_ae] with ω hω using by simp [hω])]
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rintro ω ⟨hgt, hp_le⟩
    by_cases hE : (1 / 2 : ℝ) * Real.sqrt t ≤ Et ω
    · right; dsimp only [Et] at hE; change _ ≤ _; linarith
    · left
      have hsum_ind : ∑ s ∈ Finset.range t, ind s ω = (sourceCount δ k t ω : ℝ) := by
        rw [sourceCount_def, Nat.cast_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
          dsimp only [ind]; by_cases h : δ s ω = k <;> simp [h]
      change (1 / 2 : ℝ) * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω
      simp only [d, Finset.sum_sub_distrib, hsum_ind]; linarith [not_le.mp hE]
  have hsel : ∀ s, MeasurableSet[mΩ] {ω | δ s ω = k} :=
    fun s ↦ ℱ.le (s + 1) _ (hSrc.measurableSet_selection s k)
  have hd_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s _ ↦
    (stronglyMeasurable_const.indicator (hSrc.measurableSet_selection s k)).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ s)))
  have hd_abs : ∀ s < t, ∀ᵐ ω ∂P, |d s ω| ≤ 1 := fun s _ ↦ by
    filter_upwards [condExp_indicator_mem_Icc (ℱ.le s) (hsel s)] with ω ⟨hω0, hω1⟩; dsimp [d, ind]
    by_cases hω : δ s ω = k <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω,
      ↓reduceIte, abs_le] <;> constructor <;> linarith
  have hd_L2 : ∀ s < t, MemLp (d s) 2 P := fun s hs ↦
    MemLp.of_bound ((hd_meas s hs).mono (ℱ.le (s + 1))).aestronglyMeasurable 1
      (by filter_upwards [hd_abs s hs] with ω hω; simpa only [Real.norm_eq_abs] using hω)
  have hd_zero : ∀ s < t, P[d s | ℱ s] =ᵐ[P] 0 := fun s _ ↦ by
    have hce := condExp_of_stronglyMeasurable (ℱ.le s)
      (stronglyMeasurable_condExp (μ := P) (m := ℱ s) (f := ind s)) integrable_condExp
    filter_upwards [condExp_sub ((integrable_const (1 : ℝ)).indicator (hsel s))
      (integrable_condExp (μ := P) (m := ℱ s) (f := ind s)) (ℱ s)] with ω hω
    change P[ind s - p s | ℱ s] ω = 0; rw [hω, Pi.sub_apply, hce, sub_self]
  let v : ℝ := C * Real.log t + C
  have hv_pos : 0 < v := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ t); dsimp only [v]; nlinarith
  have hvar : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ v := by
    filter_upwards [ae_all_iff.mpr fun s ↦
      (condExp_indicator_sub_sq_ae_eq (ℱ.le s) (hsel s)).trans_le
        (hPol.condExp_selection_mul_sub_le hK (by linarith) s k)] with ω hω
    have : ((K : ℝ) - 1) / (K : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; linarith
    exact (Finset.sum_le_sum fun s _ ↦ (hω s).trans (by
      nlinarith [exploreRate_nonneg (by linarith : 0 ≤ C) s])).trans
      (sum_exploreRate_le (by linarith) ht1)
  have hbern_raw := martingale_bernstein_one_sided hd_meas
    (fun s hs ↦ (hd_L2 s hs).integrable one_le_two) hd_zero hd_L2 zero_le_one
    (fun s hs ↦ by filter_upwards [hd_abs s hs] with ω hω using (le_abs_self _).trans hω)
    hv_pos hvar (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.sqrt t)
  have hv_lt : v < (1 / 6 : ℝ) * Real.sqrt t := by
    have := mul_one_add_log_lt_div_six_sqrt (by linarith : 2 ≤ C) ht_C; dsimp only [v]; linarith
  have hbern : P.real {ω | (1 / 2 : ℝ) * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω} ≤
      2 * Real.exp (-(3 / 8 : ℝ) * Real.sqrt t) := by
    have hden_pos : 0 < 2 * (v + 1 * ((1 / 2 : ℝ) * Real.sqrt t) / 3) := by positivity
    have hexp_ge : (3 / 8 : ℝ) * Real.sqrt t ≤
        ((1 / 2 : ℝ) * Real.sqrt t) ^ 2 / (2 * (v + 1 * ((1 / 2 : ℝ) * Real.sqrt t) / 3)) := by
      rw [le_div_iff₀ hden_pos, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (t : ℝ))]
      nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (t : ℝ)), Real.sqrt_nonneg (t : ℝ)]
    have hexp_le : Real.exp (-((1 / 2 : ℝ) * Real.sqrt t) ^ 2 /
        (2 * (v + 1 * ((1 / 2 : ℝ) * Real.sqrt t) / 3))) ≤
        Real.exp (-(3 / 8 : ℝ) * Real.sqrt t) := by rw [Real.exp_le_exp, neg_div]; linarith
    linarith [hbern_raw.trans hexp_le, Real.exp_pos (-(3 / 8 : ℝ) * Real.sqrt t)]
  have hmis_bd := misordering_count_tail_le hK hSrc hP₁ hP₂ h𝒢 hpred hPol k hk hgStar hr hM hReg
    hc₁ hC ht_mis
  have hinv : 1 / (1 - Real.exp (-(r ^ 2 / 512))) + 2 ≤ 3 + 512 / r ^ 2 := by
    have h := inv_one_sub_exp_neg_le (x := r ^ 2 / 512) (by positivity)
    rw [show 1 / (r ^ 2 / 512) = 512 / r ^ 2 by ring] at h; linarith
  linarith [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 64 * (K : ℝ) / (t : ℝ) ^ 2)]

/-- Suboptimal-source sampling tail bound under the vanishing greedy policy: for any `k ≠ aStar`
and `t ≥ exploreCostT3`, both the exact bound and the combined `36000 * K / (t ^ 2 * r ^ 2)`
bound hold. -/
theorem subopt_sourceCount_gt_sqrt_le [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) {aStar : Fin K} (k : Fin K) (hk : k ≠ aStar)
    {gStar : 𝒳 → ℝ} (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar)
    (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ} (hM : 0 < M) (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {t : ℕ} (ht : exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C ≤ t) :
    let r := suboptGap P₁ P₂ 𝒢 aStar
    P.real {ω | Real.sqrt t < (sourceCount δ k t ω : ℝ)} ≤
        2 * Real.exp (-(3 / 8 : ℝ) * Real.sqrt t) + 64 * (K : ℝ) / (t : ℝ) ^ 2 * (3 + 512 / r ^ 2) ∧
      P.real {ω | Real.sqrt t < (sourceCount δ k t ω : ℝ)} ≤
        36000 * (K : ℝ) / ((t : ℝ) ^ 2 * r ^ 2) := by
  intro r
  have hexact := subopt_sourceCount_gt_sqrt_le_exact hK hSrc hP₁ hP₂ h𝒢 hpred hPol k hk hgStar
    hr hM hReg hc₁ hC ht
  refine ⟨hexact, ?_⟩
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [suboptGap_le_one hP₁ hP₂ h𝒢 hSym hK aStar]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have ht576 : (576 : ℝ) ≤ (t : ℝ) := by
    rw [exploreCostT3_def] at ht
    exact ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (Nat.le_ceil _)))).trans (by exact_mod_cast ht)
  have hexp_le := two_mul_exp_neg_three_eighths_sqrt_le
    (by exact_mod_cast (by linarith : (0 : ℝ) < (t : ℝ)) : 0 < t)
  have h1 : 2500 / (t : ℝ) ^ 2 ≤ 2500 * (K : ℝ) / ((t : ℝ) ^ 2 * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3r : 3 + 512 / r ^ 2 ≤ 515 / r ^ 2 := by
    have : 3 ≤ 3 / r ^ 2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith)
    linarith [show 3 / r ^ 2 + 512 / r ^ 2 = 515 / r ^ 2 by ring]
  have h2 : 64 * (K : ℝ) / (t : ℝ) ^ 2 * (3 + 512 / r ^ 2) ≤
      32960 * (K : ℝ) / ((t : ℝ) ^ 2 * r ^ 2) :=
    (mul_le_mul_of_nonneg_left h3r (by positivity)).trans_eq (by ring)
  have hcomb : 2500 * (K : ℝ) / ((t : ℝ) ^ 2 * r ^ 2) +
      32960 * (K : ℝ) / ((t : ℝ) ^ 2 * r ^ 2) ≤ 36000 * (K : ℝ) / ((t : ℝ) ^ 2 * r ^ 2) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Union-bound probability estimate for `(suboptBoundedEvent δ aStar t)ᶜ` for `t ≥ T₃`. -/
theorem measureReal_suboptBoundedEvent_compl_le [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) {aStar : Fin K} {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ}
    (hM : 0 < M) (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁) (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {t : ℕ} (ht : exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C ≤ t) :
    P.real (suboptBoundedEvent δ aStar t)ᶜ ≤
      36000 * (K : ℝ) ^ 2 / ((t : ℝ) ^ 2 * suboptGap P₁ P₂ 𝒢 aStar ^ 2) := by
  rw [show (suboptBoundedEvent δ aStar t)ᶜ =
    ⋃ k ∈ Finset.univ.erase aStar, {ω | Real.sqrt t < (sourceCount δ k t ω : ℝ)} by
      ext ω; simp [suboptBoundedEvent_def]]
  have hcard : ((Finset.univ.erase aStar : Finset (Fin K)).card : ℝ) ≤ (K : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_fin]
    exact_mod_cast Nat.sub_le K 1
  exact ((measureReal_biUnion_finset_le _ _).trans <|
    (Finset.sum_le_sum fun k hk ↦ (subopt_sourceCount_gt_sqrt_le hK hSrc hP₁ hP₂ h𝒢 hSym hpred
      hPol k (Finset.mem_erase.mp hk).1 hgStar hr hM hReg hc₁ hC ht).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))

/-- Summability of the suboptimal-source failure probabilities `P.real (E_t)ᶜ` over `t : ℕ`. -/
theorem summable_suboptBoundedEvent_compl [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) {aStar : Fin K} {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ}
    (hM : 0 < M) (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁) (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) :
    Summable (fun t : ℕ ↦ P.real (suboptBoundedEvent δ aStar t)ᶜ) := by
  let r := suboptGap P₁ P₂ 𝒢 aStar; let T₃ : ℕ := exploreCostT3 K M r c₁ C
  rw [← summable_nat_add_iff T₃]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective T₃)).mul_left (36000 * (K : ℝ) ^ 2 / r ^ 2))
  exact (measureReal_suboptBoundedEvent_compl_le hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar
    hr hM hReg hc₁ hC (Nat.le_add_left T₃ n)).trans_eq (by dsimp only [Function.comp_def, r]; ring)

/-- Explicit `O(1)` upper bound on the tail sum `∑_{t ≥ T₃} P.real (E_t)ᶜ ≤ 1`. -/
theorem tsum_suboptBoundedEvent_compl_le [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) {aStar : Fin K} {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ}
    (hM : 0 < M) (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁) (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) :
    ∑' t : ℕ, (if exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C ≤ t then
        P.real (suboptBoundedEvent δ aStar t)ᶜ else 0) ≤ 1 := by
  set r := suboptGap P₁ P₂ 𝒢 aStar; let T₃ : ℕ := exploreCostT3 K M r c₁ C
  obtain ⟨_, hC160, hKc₁⟩ := exploreConst_lower_bounds hK (lt_of_lt_of_le (by positivity) hc₁) hC
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith [suboptGap_le_one hP₁ hP₂ h𝒢 hSym hK aStar]
  have hT3_ge2 : 2 ≤ T₃ := by
    have : (576 : ℝ) ≤ (T₃ : ℝ) := by
      dsimp only [T₃]; rw [exploreCostT3_def]
      exact (le_max_left _ _).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_ceil _)))
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (T₃ : ℝ))
  have hT3_geC : 576 * C ^ 2 * (Real.log (24 * C)) ^ 2 ≤ (T₃ : ℝ) := by
    dsimp only [T₃]; rw [exploreCostT3_def]; exact (le_max_right _ _).trans (Nat.le_ceil _)
  have hlogC : 1 ≤ Real.log (24 * C) := (one_lt_log_of_three_lt (by linarith)).le
  have hC_ge : 2560 * (K : ℝ) / r ^ 2 ≤ C := by
    linarith [mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg K),
      show (K : ℝ) * (2560 / r ^ 2) = 2560 * (K : ℝ) / r ^ 2 by ring]
  have hT3_big : 576 * (2560 * (K : ℝ) / r ^ 2) ^ 2 ≤ (T₃ : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2560 * (K : ℝ) / r ^ 2) hC_ge 2
    nlinarith [show (1 : ℝ) ≤ (Real.log (24 * C)) ^ 2 by nlinarith]
  let A : ℝ := 36000 * (K : ℝ) ^ 2 / r ^ 2
  have hg_sum : Summable (fun t : ℕ ↦ if T₃ ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hpw : ∀ t : ℕ, (if T₃ ≤ t then P.real (suboptBoundedEvent δ aStar t)ᶜ else 0) ≤
      A * (if T₃ ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) := fun t ↦ by
    split_ifs with ht
    · exact (measureReal_suboptBoundedEvent_compl_le hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar
        hr hM hReg hc₁ hC ht).trans_eq (by dsimp only [A, r]; ring)
    · simp
  have hf_sum := Summable.of_nonneg_of_le
    (fun t ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]) hpw (hg_sum.mul_left A)
  have htsum_le := ((Summable.tsum_le_tsum hpw hf_sum (hg_sum.mul_left A)).trans_eq
    (tsum_mul_left ..)).trans
      (mul_le_mul_of_nonneg_left (tsum_ite_inv_sq_le hT3_ge2) (by dsimp only [A]; positivity))
  have hfrac : 2 * A ≤ 576 * (2560 * (K : ℝ) / r ^ 2) ^ 2 := by
    rw [show 2 * A = 72000 * (K : ℝ) ^ 2 / r ^ 2 by dsimp only [A]; ring,
      show 576 * (2560 * (K : ℝ) / r ^ 2) ^ 2 = 3774873600 * (K : ℝ) ^ 2 / r ^ 4 by ring,
      div_le_div_iff₀ (sq_pos_of_pos hr) (pow_pos hr 4),
      show 72000 * (K : ℝ) ^ 2 * r ^ 4 = 72000 * ((K : ℝ) ^ 2 * r ^ 2) * r ^ 2 by ring,
      show 3774873600 * (K : ℝ) ^ 2 * r ^ 2 = 3774873600 * ((K : ℝ) ^ 2 * r ^ 2) * 1 by ring]
    exact (mul_le_mul_of_nonneg_left hr2_le1 (by positivity)).trans
      (by nlinarith [show 0 ≤ (K : ℝ) ^ 2 * r ^ 2 by positivity])
  exact htsum_le.trans <| by
    rw [show A * (2 / (T₃ : ℝ)) = (2 * A) / (T₃ : ℝ) by ring,
      div_le_one (by exact_mod_cast (by omega : 0 < T₃))]; linarith

end SuboptSamplingBounds
end Papers.arxiv_2512_22403
end
