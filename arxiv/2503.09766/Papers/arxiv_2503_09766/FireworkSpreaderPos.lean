/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.FireworkSpreader
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.ENat

/-!
# Supercritical Spreader-Radius Percolation Threshold

This module proves Lemma 2.3(iii) (`\label{lem:liminf_limsup}`, lines 335–346 of
`beta-ressubmissao_SPA-02Out.tex`), showing that when
`liminf_{n → ∞} n P(R ≥ n) > 1 / E(N)` (with `1 / ∞ := 0`), both the uni-directional and
bi-directional firework processes with compound radius `spreaderRadius N R` percolate with
positive probability.

## Main declarations

- `fw_and_bfw_spreader_percolates_pos`: Lemma 2.3(iii).

## Source correspondence

- Lemma 2.3(iii) (`\label{lem:liminf_limsup}`, `beta-ressubmissao_SPA-02Out.tex`, lines 335–346):
  `fw_and_bfw_spreader_percolates_pos`.
-/

public section

namespace Papers.arxiv_2503_09766

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Supercritical spreader-radius percolation (Lemma 2.3(iii)) -/

private theorem bernoulli_upper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ 1 - (k : ℝ) * x + ((k * (k - 1) / 2 : ℕ) : ℝ) * x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_id : ((k + 1) * k / 2 : ℕ) = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ m =>
            rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + (m + 1) * 2 by ring,
              Nat.add_sub_cancel, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      rw [pow_succ, Nat.add_sub_cancel, hk_id]; push_cast
      have hcub : 0 ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) * x ^ 3 := by positivity
      nlinarith

private theorem spreader_summable_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hcdf : ∀ m : ℕ, P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} =
      ∑' k : ℕ, P.real {ω | N ω 0 = k} * (1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}) ^ k)
    (hp_sum : Summable (fun k : ℕ ↦ P.real {ω | N ω 0 = k}))
    (hp_sum1 : (∑' k : ℕ, P.real {ω | N ω 0 = k}) = 1)
    {K : ℕ} {c : ℝ} (hc_pos : 0 < c)
    (hSK : 1 < c * ∑ k ∈ Finset.range K, (k : ℝ) * P.real {ω | N ω 0 = k})
    {y₀ : ℝ≥0∞} (hy0_lt_top : y₀ < ⊤) (hy0_eq : y₀.toReal = c)
    (hy0_liminf : y₀ < Filter.liminf
      (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ R ω 0 0}) Filter.atTop)
    (hr_tend : Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℕ∞) ≤ R ω 0 0}) atTop (𝓝 0)) :
    Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1),
      P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (i : ℕ∞)}) := by
  let p : ℕ → ℝ := fun k ↦ P.real {ω | N ω 0 = k}
  let r : ℕ → ℝ := fun m ↦ P.real {ω | (m : ℕ∞) ≤ R ω 0 0}
  let q : ℕ → ℝ := fun m ↦ P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)}
  let SK : ℝ := ∑ k ∈ Finset.range K, (k : ℝ) * p k
  let BK : ℝ := ∑ k ∈ Finset.range K, ((k * (k - 1) / 2 : ℕ) : ℝ) * p k
  have hBK_nn : 0 ≤ BK := Finset.sum_nonneg fun k _ ↦ by positivity
  let δ : ℝ := (c * SK - 1) / 2; let α : ℝ := 1 + δ; let x₀ : ℝ := δ / (c * (BK + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hα_gt1 : 1 < α := by dsimp [α]; linarith
  have hx₀_pos : 0 < x₀ := by positivity
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hy0_liminf)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hr_tend.eventually (eventually_lt_nhds hx₀_pos))
  let M : ℕ := max (max M₀ M₁) 2
  have hq_exp : ∀ m : ℕ, M ≤ m → q m ≤ Real.exp (-α / ((m : ℝ) + 1)) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hr_gt : c / ((m : ℝ) + 1) < r (m + 1) := by
      have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hc_pos.le
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := m + 1)) (measure_ne_top P _))).mp
        ((hy0_eq ▸ ENNReal.ofReal_toReal hy0_lt_top.ne).symm ▸ hM₀ (m + 1) (by omega))
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
      change c < ((m + 1 : ℕ) : ℝ) * r (m + 1) at h1
      rw [div_lt_iff₀ hm_pos]; push_cast at h1; linarith
    have hr0 : 0 ≤ r (m + 1) := ENNReal.toReal_nonneg
    have hr1 : r (m + 1) ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hrx : r (m + 1) ≤ x₀ := (hM₁ (m + 1) (by omega)).le
    have hq_quad : q m ≤ 1 - SK * r (m + 1) + BK * (r (m + 1)) ^ 2 := by
      change P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} ≤ _; rw [hcdf m]
      change (∑' k : ℕ, p k * (1 - r (m + 1)) ^ k) ≤ _
      have hsum_lhs : Summable (fun k : ℕ ↦ p k * (1 - r (m + 1)) ^ k) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ mul_le_of_le_one_right
          ENNReal.toReal_nonneg (pow_le_one₀ (by linarith) (by linarith))) hp_sum
      have hpart := (hp_sum.sum_add_tsum_nat_add K).trans hp_sum1
      have hrem : (∑' k : ℕ, p (k + K) * (1 - r (m + 1)) ^ (k + K)) ≤ ∑' k : ℕ, p (k + K) :=
        ((summable_nat_add_iff K).mpr hsum_lhs).tsum_le_tsum (fun _ ↦ mul_le_of_le_one_right
          ENNReal.toReal_nonneg (pow_le_one₀ (by linarith) (by linarith)))
          ((summable_nat_add_iff K).mpr hp_sum)
      have hfin : (∑ k ∈ Finset.range K, p k * (1 - r (m + 1)) ^ k) ≤
          (∑ k ∈ Finset.range K, p k) - SK * r (m + 1) + BK * (r (m + 1)) ^ 2 := by
        rw [show (∑ k ∈ Finset.range K, p k) - SK * r (m + 1) + BK * (r (m + 1)) ^ 2 =
            ∑ k ∈ Finset.range K, (p k - (k : ℝ) * p k * r (m + 1) +
              ((k * (k - 1) / 2 : ℕ) : ℝ) * p k * (r (m + 1)) ^ 2) by
          simp only [SK, BK, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hb := bernoulli_upper hr0 hr1 k; have hp_nn : 0 ≤ p k := ENNReal.toReal_nonneg
        nlinarith
      rw [← hsum_lhs.sum_add_tsum_nat_add K]; linarith
    have hBK_term : BK * (r (m + 1)) ^ 2 ≤ (δ / c) * r (m + 1) := by
      have h1 : BK * r (m + 1) ≤ (BK + 1) * x₀ := by nlinarith
      have h2 : (BK + 1) * x₀ = δ / c := by
        dsimp [x₀]; field_simp [hc_pos.ne', (show BK + 1 ≠ 0 by positivity)]
      have h3 : BK * (r (m + 1)) ^ 2 = (BK * r (m + 1)) * r (m + 1) := by ring
      nlinarith
    have hcoef : α / c ≤ SK - δ / c := by dsimp [α, δ]; field_simp [hc_pos.ne']; linarith
    have hlin : q m ≤ 1 - (α / c) * r (m + 1) := by nlinarith
    have hα_term : α / ((m : ℝ) + 1) ≤ (α / c) * r (m + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hr_gt.le (by positivity : 0 ≤ α / c)
      have h2 : (α / c) * (c / ((m : ℝ) + 1)) = α / ((m : ℝ) + 1) := by
        field_simp [hc_pos.ne', hm_pos.ne']
      linarith
    have hexp := Real.one_sub_le_exp_neg (α / ((m : ℝ) + 1))
    rw [show -(α / ((m : ℝ) + 1)) = -α / ((m : ℝ) + 1) by ring] at hexp; linarith
  let C : ℝ := (∏ i ∈ Finset.range M, q i) * ((M : ℝ) + 1) ^ α
  rw [← summable_nat_add_iff M]
  have hsum_tail : Summable (fun d : ℕ ↦ C * (((d + M : ℕ) : ℝ) + 1) ^ (-α)) := by
    refine ((summable_nat_add_iff (M + 1)).mpr
      ((Real.summable_nat_rpow_inv.mpr hα_gt1).congr fun n ↦
        (Real.rpow_neg (Nat.cast_nonneg n) α).symm)).mul_left C |>.congr fun d ↦ ?_
    congr 2; push_cast; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun d ↦ ?_) hsum_tail
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ d + M + 1)]
  have htele : Real.log (((d + M : ℕ) : ℝ) + 2) - Real.log ((M : ℝ) + 1) ≤
      ∑ i ∈ Finset.Ico M (d + M + 1), ((i : ℝ) + 1)⁻¹ := by
    calc Real.log (((d + M : ℕ) : ℝ) + 2) - Real.log ((M : ℝ) + 1)
        = ∑ i ∈ Finset.Ico M (d + M + 1),
            (Real.log (((i + 1 : ℕ) : ℝ) + 1) - Real.log ((i : ℝ) + 1)) := by
          rw [Finset.sum_Ico_sub (fun i ↦ Real.log ((i : ℝ) + 1)) (by omega)]; push_cast; ring_nf
      _ ≤ ∑ i ∈ Finset.Ico M (d + M + 1), ((i : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          have hp1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have hp2 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + 1 := by positivity
          rw [← Real.log_div hp2.ne' hp1.ne']
          have hlog := Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
          have halg : (((i + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1) - 1 = ((i : ℝ) + 1)⁻¹ := by
            push_cast; field_simp [hp1.ne']; ring
          linarith
  have hico_le : (∏ i ∈ Finset.Ico M (d + M + 1), q i) ≤
      ((M : ℝ) + 1) ^ α * (((d + M : ℕ) : ℝ) + 1) ^ (-α) := by
    calc (∏ i ∈ Finset.Ico M (d + M + 1), q i)
        ≤ Real.exp (-α * ∑ i ∈ Finset.Ico M (d + M + 1), ((i : ℝ) + 1)⁻¹) := by
          rw [Finset.mul_sum]; simp_rw [← div_eq_mul_inv, Real.exp_sum]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
            (fun i hi ↦ hq_exp i (Finset.mem_Ico.mp hi).1)
      _ ≤ Real.exp (-α * (Real.log (((d + M : ℕ) : ℝ) + 2) - Real.log ((M : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = ((M : ℝ) + 1) ^ α * (((d + M : ℕ) : ℝ) + 2) ^ (-α) := by
          rw [show -α * (Real.log (((d + M : ℕ) : ℝ) + 2) - Real.log ((M : ℝ) + 1)) =
              Real.log ((M : ℝ) + 1) * α + Real.log (((d + M : ℕ) : ℝ) + 2) * (-α) by ring,
            Real.exp_add, ← Real.rpow_def_of_pos (by positivity),
            ← Real.rpow_def_of_pos (by positivity)]
      _ ≤ ((M : ℝ) + 1) ^ α * (((d + M : ℕ) : ℝ) + 1) ^ (-α) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)
  calc (∏ i ∈ Finset.range M, q i) * ∏ i ∈ Finset.Ico M (d + M + 1), q i
      ≤ (∏ i ∈ Finset.range M, q i) * (((M : ℝ) + 1) ^ α * (((d + M : ℕ) : ℝ) + 1) ^ (-α)) :=
        mul_le_mul_of_nonneg_left hico_le (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = C * (((d + M : ℕ) : ℝ) + 1) ^ (-α) := by dsimp [C]; ring

private theorem spreader_summable_of_not_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hcdf : ∀ m : ℕ, P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} =
      ∑' k : ℕ, P.real {ω | N ω 0 = k} * (1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}) ^ k)
    (hp_sum : Summable (fun k : ℕ ↦ P.real {ω | N ω 0 = k}))
    (hp_sum1 : (∑' k : ℕ, P.real {ω | N ω 0 = k}) = 1)
    {k₀ : ℕ} (hk₀_ge1 : 1 ≤ k₀) (hpk₀_pos : 0 < P.real {ω | N ω 0 = k₀})
    (hnot_tend : ¬ Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℕ∞) ≤ R ω 0 0}) atTop (𝓝 0)) :
    Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1),
      P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (i : ℕ∞)}) := by
  let p : ℕ → ℝ := fun k ↦ P.real {ω | N ω 0 = k}
  let r : ℕ → ℝ := fun m ↦ P.real {ω | (m : ℕ∞) ≤ R ω 0 0}
  let q : ℕ → ℝ := fun m ↦ P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)}
  have hr_anti : Antitone r := fun m n hmn ↦ ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun ω (h : (n : ℕ∞) ≤ R ω 0 0) ↦ (ENat.natCast_le_natCast.mpr hmn).trans h)
  obtain ⟨ε, hε_pos, hε_lb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ε ≤ r m := by
    by_contra hall; push Not at hall; apply hnot_tend; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := hall ε hε; refine ⟨M, fun m hm ↦ ?_⟩; have hrm := hr_anti hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ r m from ENNReal.toReal_nonneg)]; linarith
  have hε_le1 : ε ≤ 1 := (hε_lb 0).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp))
  let q₀ : ℝ := max (1 - p k₀ * ε) 0
  have hq_le_q₀ : ∀ m : ℕ, q m ≤ q₀ := fun m ↦ by
    have hr0 : 0 ≤ r (m + 1) := ENNReal.toReal_nonneg
    have hr1 : r (m + 1) ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hpow : (1 - r (m + 1)) ^ k₀ ≤ 1 - ε := by
      cases k₀ with
      | zero => omega
      | succ k =>
          rw [pow_succ]; exact (mul_le_mul (pow_le_one₀ (by linarith) (by linarith))
            (by linarith [hε_lb (m + 1)]) (by linarith) zero_le_one).trans_eq (one_mul _)
    have hrhs_sum : Summable (fun k : ℕ ↦ p k * (1 - r (m + 1)) ^ k) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ mul_le_of_le_one_right
        ENNReal.toReal_nonneg (pow_le_one₀ (by linarith) (by linarith))) hp_sum
    have hge_term : p k₀ * ε ≤ 1 - q m := by
      rw [← hp_sum1, show q m = ∑' k : ℕ, p k * (1 - r (m + 1)) ^ k from hcdf m,
        (hp_sum.tsum_sub hrhs_sum).symm]
      refine ((hp_sum.sub hrhs_sum).le_tsum k₀ fun k _ ↦ ?_).trans' (by nlinarith)
      have hp_nn : 0 ≤ p k := ENNReal.toReal_nonneg
      have h1 : (1 - r (m + 1)) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    dsimp [q₀]; linarith [le_max_left (1 - p k₀ * ε) 0]
  have hq₀_lt1 : q₀ < 1 := max_lt (by have := mul_pos hpk₀_pos hε_pos; linarith) zero_lt_one
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ ?_) ((summable_geometric_of_lt_one (le_max_right _ _) hq₀_lt1).comp_injective
      (add_left_injective 1))
  calc
    (∏ i ∈ Finset.range (n + 1), q i) ≤ ∏ _ ∈ Finset.range (n + 1), q₀ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hq_le_q₀ i)
    _ = q₀ ^ (n + 1) := by simp

/-- Lemma 2.3(iii) (`\label{lem:liminf_limsup}`): if
`liminf_{n → ∞} n P(R ≥ n) > 1 / E(N)` (with `1 / ∞ := 0`), then
`P(FW(I) percolates) > 0` and `P(BFW(I) percolates) > 0`. -/
theorem fw_and_bfw_spreader_percolates_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hR_meas : ∀ (z : ℤ) (i : ℕ), Measurable (fun ω ↦ R ω z i))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (hR_indep : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ R ω p.1 p.2) P)
    (hNR_indep : IndepFun (fun ω z ↦ N ω z) (fun ω (p : ℤ × ℕ) ↦ R ω p.1 p.2) P)
    (hN_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ N ω z) (fun ω ↦ N ω 0) P P)
    (hR_ident : ∀ (z : ℤ) (i : ℕ), IdentDistrib (fun ω ↦ R ω z i) (fun ω ↦ R ω 0 0) P P)
    (hliminf : (1 : ℝ≥0∞) / (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ R ω 0 0}) Filter.atTop) :
    0 < P {ω | FwPercolates (spreaderRadius (N ω) (R ω))} ∧
      0 < P {ω | BfwPercolates (spreaderRadius (N ω) (R ω))} := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  obtain ⟨hI_meas, hI_indep, hI_ident, hcdf, hEN_eq⟩ :=
    spreader_law P hN_meas hR_meas hN_indep hR_indep hNR_indep hN_ident hR_ident
  by_cases h0_pos : 0 < P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0}
  · let p : ℕ → ℝ := fun k ↦ P.real {ω | N ω 0 = k}
    let q : ℕ → ℝ := fun m ↦ P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)}
    let EN_enn : ℝ≥0∞ := ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P
    have hEN_ne0 : EN_enn ≠ 0 := fun h0 ↦ by
      have h0' : ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P = 0 := h0
      rw [h0', ENNReal.div_zero] at hliminf; exacts [not_top_lt hliminf, one_ne_zero]
    obtain ⟨y, hy1, hy2⟩ := exists_between hliminf
    let y₀ : ℝ≥0∞ := min y (1 / EN_enn + 1)
    have hy0_lt_top : y₀ < ⊤ := lt_of_le_of_lt (min_le_right _ _)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top ENNReal.one_ne_top hEN_ne0, ENNReal.one_lt_top⟩)
    have hy0_gt : 1 / EN_enn < y₀ := lt_min hy1 (ENNReal.lt_add_right
      (ENNReal.div_lt_top ENNReal.one_ne_top hEN_ne0).ne one_ne_zero)
    let c : ℝ := y₀.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos (pos_of_gt hy0_gt).ne' hy0_lt_top.ne
    have hc_EN : 1 < ENNReal.ofReal c * EN_enn := by
      rw [ENNReal.ofReal_toReal hy0_lt_top.ne]; by_cases htop : EN_enn = ⊤
      · rw [htop, ENNReal.mul_top (pos_of_gt hy0_gt).ne']; exact ENNReal.one_lt_top
      · exact (ENNReal.div_mul_cancel hEN_ne0 htop).symm.trans_lt
          (by simpa [mul_comm] using ENNReal.mul_lt_mul_right hEN_ne0 htop hy0_gt)
    obtain ⟨hp_sum, hp_sum1⟩ := spreader_pmf_summable P hN_meas hN_indep
    obtain ⟨K, _, hSK⟩ : ∃ K : ℕ, 2 ≤ K ∧ 1 < c * ∑ k ∈ Finset.range K, (k : ℝ) * p k := by
      have htend_enn : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal c * ∑ k ∈ Finset.range n, (k : ℝ≥0∞) * P {ω | N ω 0 = k}) atTop
          (nhds (ENNReal.ofReal c * ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k})) :=
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum
          (fun k ↦ (k : ℝ≥0∞) * P {ω | N ω 0 = k})) (Or.inr ENNReal.ofReal_ne_top)
      rw [show EN_enn = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k} from hEN_eq] at hc_EN
      obtain ⟨K₀, hK₀⟩ :=
        Filter.eventually_atTop.mp (htend_enn.eventually (eventually_gt_nhds hc_EN))
      refine ⟨max K₀ 2, le_max_right _ _, ?_⟩
      have h2 := (ENNReal.ofReal_lt_iff_lt_toReal zero_le_one (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun k _ ↦
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := k)) (measure_ne_top P _)))).mp
        (by simpa using hK₀ (max K₀ 2) (le_max_left _ _))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, ENNReal.toReal_sum fun k _ ↦
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := k)) (measure_ne_top P _)] at h2
      simpa [Measure.real, ENNReal.toReal_mul, p] using h2
    have hSK_pos : 0 < ∑ k ∈ Finset.range K, (k : ℝ) * p k := by nlinarith
    obtain ⟨k₀, _, hk₀_pos⟩ : ∃ k₀ ∈ Finset.range K, 0 < (k₀ : ℝ) * p k₀ := by
      by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun k hk ↦ hall k hk]
    have hk₀_ge1 : 1 ≤ k₀ := by by_contra h0; simp [show k₀ = 0 by omega] at hk₀_pos
    have hpk₀_pos : 0 < p k₀ := pos_of_mul_pos_right hk₀_pos (Nat.cast_nonneg _)
    have hsummable : Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), q i) := by
      by_cases hr_tend : Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℕ∞) ≤ R ω 0 0}) atTop (𝓝 0)
      · exact spreader_summable_of_tendsto_zero P hcdf hp_sum hp_sum1 hc_pos hSK hy0_lt_top rfl
          (lt_of_le_of_lt (min_le_left _ _) hy2) hr_tend
      · exact spreader_summable_of_not_tendsto_zero P hcdf hp_sum hp_sum1 hk₀_ge1 hpk₀_pos hr_tend
    have hq_lt1 : P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} < 1 := by
      by_contra hge1; push Not at hge1
      have hq_eq1 : ∀ i : ℕ, q i = 1 := fun i ↦ le_antisymm
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
        (hge1.trans (ENNReal.toReal_mono (measure_ne_top P _)
          (measure_mono fun ω (h : spreaderRadius (N ω) (R ω) 0 = 0) ↦ by
            simp only [Set.mem_ofPred_eq]; rw [h]; exact bot_le)))
      exact (by simp_rw [hq_eq1, Finset.prod_const_one, summable_const_iff]; exact one_ne_zero :
        ¬ Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), q i)) hsummable
    exact ⟨(fw_percolates_pos_iff_summable P hI_meas hI_indep hI_ident h0_pos hq_lt1).mpr hsummable,
      bfw_percolates_pos_of_summable P hI_meas hI_indep hI_ident h0_pos hq_lt1 hsummable⟩
  · have hq0_zero : P {ω | spreaderRadius (N ω) (R ω) 0 = 0} = 0 := by
      have h0 : P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} = 0 :=
        le_antisymm (not_lt.mp h0_pos) ENNReal.toReal_nonneg
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top P _)
    have hnull_z : ∀ z : ℤ, P {ω | spreaderRadius (N ω) (R ω) z = 0} = 0 := fun z ↦ by
      have hid := (hI_ident z).measure_mem_eq (MeasurableSet.of_discrete (s := ({0} : Set ℕ∞)))
      simp only [Set.preimage, Set.mem_singleton_iff] at hid; rw [hid, hq0_zero]
    have hnull : P {ω | ¬ FwPercolates (spreaderRadius (N ω) (R ω))} ≤
        P (⋃ z : ℤ, {ω | spreaderRadius (N ω) (R ω) z = 0}) := by
      refine measure_mono fun ω hnperc ↦ ?_; by_contra hnone
      simp only [Set.mem_iUnion, not_exists] at hnone
      have hmem_nat : ∀ n : ℕ, (n : ℤ) ∈ fwAware (spreaderRadius (N ω) (R ω)) n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
            by_cases hmem_n : ((n + 1 : ℕ) : ℤ) ∈ fwAware (spreaderRadius (N ω) (R ω)) n
            · exact fwAware_mono _ (Nat.le_succ n) hmem_n
            · rw [fwAware_eq_biUnion_newAware, Set.mem_iUnion₂] at ih; obtain ⟨m, hmn, hnew_m⟩ := ih
              have hge1 := Order.one_le_iff_ne_zero.mpr (hnone (n : ℤ))
              refine fwAware_mono _ (by omega : m + 1 ≤ n + 1)
                (fwNewAware_subset_fwAware _ (m + 1) ?_)
              rw [fwNewAware_succ, Set.mem_iUnion₂]
              refine ⟨(n : ℤ), hnew_m, fun h ↦ hmem_n (fwAware_mono _ hmn h),
                by push_cast; omega, ?_⟩
              simpa [show ((n + 1 : ℕ) : ℤ) - (n : ℤ) = 1 by omega] using hge1
      change ¬ FwPercolates (spreaderRadius (N ω) (R ω)) at hnperc
      rw [fwPercolates_iff] at hnperc
      exact hnperc ((Set.infinite_range_of_injective Nat.cast_injective).mono
        (by rintro _ ⟨n, rfl⟩; exact Set.mem_iUnion.mpr ⟨n, hmem_nat n⟩))
    have hcompl_zero : P {ω | ¬ FwPercolates (spreaderRadius (N ω) (R ω))} = 0 :=
      le_antisymm (hnull.trans (measure_iUnion_null hnull_z).le) bot_le
    have hfw1 : P {ω | FwPercolates (spreaderRadius (N ω) (R ω))} = 1 := by
      have hmeas_fw : MeasurableSet {ω | FwPercolates (spreaderRadius (N ω) (R ω))} := by
        rw [show {ω | FwPercolates (spreaderRadius (N ω) (R ω))} =
            (⋃ m : ℕ, ⋂ u ∈ Finset.Iic m,
              (fun ω ↦ spreaderRadius (N ω) (R ω) (u : ℤ)) ⁻¹' Set.Iic ((m - u : ℕ) : ℕ∞))ᶜ by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
            Finset.mem_Iic, Set.mem_preimage, Set.mem_Iic]
          rw [← not_iff_not, not_fwPercolates_iff]; push Not; simp only [Finset.mem_Iic]]
        exact (MeasurableSet.iUnion fun m : ℕ ↦ Finset.measurableSet_biInter (Finset.Iic m)
          fun u _ ↦ hI_meas (u : ℤ) MeasurableSet.of_discrete).compl
      have h1 := prob_compl_eq_one_sub (μ := P) hmeas_fw
      change P {ω | ¬ FwPercolates (spreaderRadius (N ω) (R ω))} = _ at h1
      rw [hcompl_zero] at h1
      exact (prob_le_one (μ := P)).antisymm (tsub_eq_zero_iff_le.mp h1.symm)
    exact ⟨hfw1 ▸ zero_lt_one,
      (hfw1 ▸ zero_lt_one).trans_le (measure_mono fun ω h ↦ fwPercolates_imp_bfwPercolates _ h)⟩

end Papers.arxiv_2503_09766
