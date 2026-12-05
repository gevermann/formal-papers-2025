module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Sengonul, "Tauberian Properties of
   Riesz Means for Sequences of Uncertain Variables", arXiv:2509.03756,
   https://arxiv.org/abs/2509.03756. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03756/README.md.
-/

public import Papers.arxiv_2509_03756.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Errata Counterexamples and Repaired Results for `arXiv:2509.03756`

This module provides compiling counterexamples on genuine uncertainty spaces together with sharp
repaired theorems for the first three mathematical discrepancies identified in
`Riesz_uncertain_variables.tex` (`arXiv:2509.03756`; the fourth,
concerning `d ⊆ d_R` in line 537 and Table 1, is disproved in `MatrixInclusions.lean`):

1. **Lemma 3.3 (`\label{lem:moment-decay}`, lines 299–335)**:
   - *Counterexample* (`counterexample_lem_moment_decay`): On `Unit` with the Dirac uncertainty
     measure, unit Riesz weights `p_k = 1`, `ξ_k(()) = (k + 1)^(-1/4)`, `ξ(()) = 0`, and `p = 2`,
     all three hypotheses of Lemma 3.3 hold (`S_n → ξ` a.s., `sup_{n ≤ k ≤ (1+λ)n} |ξ_k - ξ| → 0`
     a.s., and `sup_n E[|ξ_n|^2] ≤ 1 < ∞`), yet `E[|S_n - ξ|^2] ≥ (n + 1)^(-1/2)`, violating
     `E[|S_n - ξ|^2] ≤ C * n^(-(1 + δ))` for every `C > 0` and `δ > 0`.
   - *Repair* (`moment_decay_of_poly_rate`): Under polynomial decay
     `|ξ_k(γ) - ξ(γ)| ≤ C₀ * (k + 1)^(-ε)` with `0 < ε < 1` and `p * ε > 1`, the bound
     `E[|S_n - ξ|^p] ≤ C * n^(-(1 + δ))` holds for Cesàro weights with `δ = p * ε - 1 > 0`.

2. **Theorem 4.1 (`\label{tauber}`, lines 422–431)**:
   - *Counterexample* (`counterexample_tauber_harmonic_weights`): On `Unit` with the Dirac
     uncertainty measure and harmonic Riesz weights `p_k = 1 / (k + 1)` (satisfying `p_k > 0`,
     `P_n → ∞`, and `n * p_n / P_n → 0`), the deterministic slowly oscillating sequence
     `ξ_k(()) = sin(√log(k + 4))` satisfies `(ξ_n) ∈ m_R(0) ∩ so` and `n * p_n / P_n → 0`,
     yet `ξ_n` diverges (neither in measure nor almost surely).
   - *Repairs* (`tauberian_convMeasure_cesaro` and `tauberian_convAS_of_summable`): For Cesàro
     weights `p_k = 1`, `(ξ_n) ∈ m_R(ξ) ∩ so` implies **convergence in measure**
     `ConvMeasure M ξs ξ`, and under summable tail bounds along geometric blocks `n_j = 2 ^ j`,
     implies **almost sure convergence** `ConvAS M ξs ξ`.

3. **Proposition 4.1 (`m ⊆ m_A`, line 576) and Table 1 (`m ⊆ m_R`, lines 537 & 697)**:
   - *Counterexample* (`counterexample_convMeasure_not_cesaro`): On `(ℝ, volume.restrict (Icc 0 1))`
     with unit weights `p_k = 1` (Cesàro matrix), a sequence of shrinking spikes
     `ξ_k(γ) = (k + 1) * 1_{[(k mod j)/j, ((k mod j)+1)/j]}(γ)` for `k ∈ [2^j, 2^(j+1))`
     converges in measure to `0`, yet its Cesàro means diverge everywhere on `[0, 1]`, so
     `(ξ_k) ∉ m_R(0)`.

## Source correspondence

- `Riesz_uncertain_variables.tex` (Lemma 3.3, lines 299–335;
  Theorem 4.1, lines 422–431; Proposition 4.1, lines 576–577; Table 1, lines 690–701)

## Formalization Notes

- Disproves and repairs Lemma 3.3, Theorem 4.1,
  and the unbounded `m ⊆ m_A` / `m ⊆ m_R` inclusions in Proposition 4.1 and Table 1.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_03756

/-- Helper inequality `n ≤ ⌊(1 + λ) * n⌋₊` for `0 < λ` and `n : ℕ`. -/
theorem nat_le_floor_one_add_mul {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    n ≤ ⌊(1 + lam) * (n : ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  have h1 : (0 : ℝ) ≤ lam * (n : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg n)
  linarith [show (1 + lam) * (n : ℝ) = (n : ℝ) + lam * (n : ℝ) by ring]

private lemma expectedValue_dirac_const (c : ℝ) (hc : 0 ≤ c) :
    expectedValue (fun A : Set Unit ↦ A.indicator (fun _ ↦ (1 : ℝ)) ()) (fun _ : Unit ↦ c) = c := by
  let M : Set Unit → ℝ := fun A ↦ A.indicator (fun _ ↦ (1 : ℝ)) ()
  rw [expectedValue_def, choquetIntegral_eq_integral_of_nonneg (fun _ ↦ hc)]
  have h_ae : EqOn (fun r : ℝ ↦ M {u : Unit | r ≤ c})
      ((Ioc 0 c).indicator (fun _ ↦ (1 : ℝ))) (Ioi 0) := by
    intro r hr
    by_cases hrc : r ≤ c
    · simp [M, mem_Ioi.mp hr, hrc]
    · simp [M, mem_Ioi.mp hr, hrc]
  rw [setIntegral_congr_fun measurableSet_Ioi h_ae, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  simp [hc]

/-! ### Erratum 1: Counterexample and Repair for Lemma 3.3 -/

section Erratum1MomentDecay

/-- **Counterexample to Lemma 3.3 (`\label{lem:moment-decay}`, lines 299–335)**:
On `Unit` with the Dirac uncertainty measure `M`, unit Riesz weights `p_k = 1`,
`ξ_k(()) = (k + 1)^(-1/4)`, `ξ(()) = 0`, and `p = 2 > 1`:
1. `S_n(()) → ξ(())` everywhere on `univ` (`M univ = 1`),
2. `∀ λ > 0, sup_{n ≤ k ≤ ⌊(1+λ)n⌋} |ξ_k(()) - ξ(())| → 0` as `n → ∞`,
3. `sup_n E[|ξ_n|^2] ≤ 1 < ∞`,
yet for every `C > 0` and `δ > 0`, there exists `n ≥ 1` such that
`C * (n : ℝ) ^ (-(1 + δ)) < E[|S_n - ξ|^2]`. -/
theorem counterexample_lem_moment_decay :
    ∃ (M : Set Unit → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Unit → ℝ) (ξ : Unit → ℝ) (r : ℝ),
      IsUncertaintyMeasure M ∧ IsRieszWeights p ∧ (∀ k, Measurable (ξs k)) ∧ Measurable ξ ∧
        1 < r ∧
        (∀ γ : Unit, Tendsto (fun n ↦ rieszTransform p ξs n γ) atTop (𝓝 (ξ γ))) ∧
        (∀ (lam : ℝ) (hlam : 0 < lam),
          Tendsto (fun n : ℕ ↦
            Finset.sup' (Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊)
              ⟨n, Finset.left_mem_Icc.mpr (nat_le_floor_one_add_mul hlam n)⟩
              (fun k ↦ |ξs k () - ξ ()|)) atTop (𝓝 0)) ∧
        (∃ B : ℝ, ∀ n : ℕ, expectedValue M (fun γ ↦ |ξs n γ| ^ r) ≤ B) ∧
        ∀ C : ℝ, 0 < C → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧
          C * (n : ℝ) ^ (-(1 + δ)) <
            expectedValue M (fun γ ↦ |rieszTransform p ξs n γ - ξ γ| ^ r) := by
  let M : Set Unit → ℝ := fun A ↦ A.indicator (fun _ ↦ (1 : ℝ)) ()
  let p : ℕ → ℝ := fun _ ↦ 1
  let ξs : ℕ → Unit → ℝ := fun k _ ↦ ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  let ξ : Unit → ℝ := fun _ ↦ 0
  have hM : IsUncertaintyMeasure M := isUncertaintyMeasure_dirac ()
  have hp : IsRieszWeights p :=
    ⟨fun _ ↦ zero_lt_one, by simpa [p] using tendsto_natCast_atTop_atTop⟩
  have h_xi_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h1
  refine ⟨M, p, ξs, ξ, 2, hM, hp, fun _ ↦ measurable_const, measurable_const, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · intro γ
    cases γ
    exact Filter.Tendsto.rieszMean h_xi_tendsto (fun _ ↦ zero_le_one) hp.2
  · intro lam hlam
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_xi_tendsto) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h_mem : n ∈ Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊ :=
      Finset.left_mem_Icc.mpr (nat_le_floor_one_add_mul hlam n)
    have h_ne : (Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊).Nonempty := ⟨n, h_mem⟩
    have h_nonneg : 0 ≤ Finset.sup' (Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊) h_ne
        (fun k ↦ |ξs k () - ξ ()|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |ξs k () - ξ ()|) h_mem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg, Finset.sup'_lt_iff]
    intro k hk
    have hnk : n ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_bound := hN k (hn.trans hnk)
    rw [Real.dist_eq, sub_zero] at hk_bound
    simpa [ξs, ξ] using hk_bound
  · refine ⟨1, fun n ↦ ?_⟩
    have h_nn : 0 ≤ |ξs n ()| ^ (2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [expectedValue_dirac_const _ h_nn]
    have h_pos : 0 < (n : ℝ) + 1 := by positivity
    have h_le1 : ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h_abs : |((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))| ≤ 1 := by
      rwa [abs_of_pos (Real.rpow_pos_of_pos h_pos _)]
    calc |ξs n ()| ^ (2 : ℝ)
        ≤ (1 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) h_abs (by norm_num)
      _ = 1 := Real.one_rpow 2
  · intro C hC δ hδ
    have h_exp_pos : (0 : ℝ) < 1 / 2 + δ := by linarith
    have h_tendsto_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 + δ)) atTop atTop :=
      (tendsto_rpow_atTop h_exp_pos).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have h_ev : ∀ᶠ n : ℕ in atTop,
        C * (2 : ℝ) ^ (1 + δ) + 1 ≤ ((n : ℝ) + 1) ^ (1 / 2 + δ) :=
      Filter.tendsto_atTop.mp h_tendsto_top (C * (2 : ℝ) ^ (1 + δ) + 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    let n : ℕ := max N 1
    refine ⟨n, le_max_right N 1, ?_⟩
    have hn1 : 1 ≤ n := le_max_right N 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_sn_ge : ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ rieszTransform p ξs n () := by
      rw [rieszTransform_eq_inv_mul_sum]
      have hP : rieszPartialSum p n = (n : ℝ) := by simp [rieszPartialSum_def, p]
      rw [hP]
      have h_term_ge : ∀ k ∈ Finset.range n,
          ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ p k * ξs k () := by
        intro k hk
        simp only [p, one_mul, ξs]
        have hk_lt : k < n := Finset.mem_range.mp hk
        have h_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_lt.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h_le (by norm_num)
      have h_sum_ge : (n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤
          ∑ k ∈ Finset.range n, p k * ξs k () := by
        simpa using Finset.sum_le_sum h_term_ge
      calc ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))
          = (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
            field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, p k * ξs k () :=
            mul_le_mul_of_nonneg_left h_sum_ge (inv_nonneg.mpr hn_pos.le)
    have h_sn_nonneg : 0 ≤ rieszTransform p ξs n () :=
      (Real.rpow_nonneg (by positivity) _).trans h_sn_ge
    have h_sq_ge : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
        |rieszTransform p ξs n () - ξ ()| ^ (2 : ℝ) := by
      simp only [ξ, sub_zero, abs_of_nonneg h_sn_nonneg]
      calc ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
          = (((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (rieszTransform p ξs n ()) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h_sn_ge (by norm_num)
    have h_exp_eq :
        expectedValue M (fun γ ↦ |rieszTransform p ξs n γ - ξ γ| ^ (2 : ℝ)) =
          |rieszTransform p ξs n () - ξ ()| ^ (2 : ℝ) := by
      have h_fn : (fun γ : Unit ↦ |rieszTransform p ξs n γ - ξ γ| ^ (2 : ℝ)) =
          fun _ : Unit ↦ |rieszTransform p ξs n () - ξ ()| ^ (2 : ℝ) := by
        ext ⟨⟩; rfl
      dsimp only [M]
      rw [h_fn]
      exact expectedValue_dirac_const _ (Real.rpow_nonneg (abs_nonneg _) _)
    rw [h_exp_eq]
    have h_big : C * (2 : ℝ) ^ (1 + δ) + 1 ≤ ((n : ℝ) + 1) ^ (1 / 2 + δ) :=
      hN n (le_max_left N 1)
    have h_n1_pos : 0 < ((n : ℝ) + 1) := by positivity
    have h_pow_ratio : (n : ℝ) ^ (-(1 + δ)) ≤
        (2 : ℝ) ^ (1 + δ) * ((n : ℝ) + 1) ^ (-(1 + δ)) := by
      have h_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have h1 : (2 * (n : ℝ)) ^ (-(1 + δ)) ≤ ((n : ℝ) + 1) ^ (-(1 + δ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h_2n (by linarith)
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at h1
      have h2_pos : 0 < (2 : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by norm_num) _
      calc (n : ℝ) ^ (-(1 + δ))
          = (2 : ℝ) ^ (1 + δ) * ((2 : ℝ) ^ (-(1 + δ)) * (n : ℝ) ^ (-(1 + δ))) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
            simp
        _ ≤ (2 : ℝ) ^ (1 + δ) * ((n : ℝ) + 1) ^ (-(1 + δ)) :=
            mul_le_mul_of_nonneg_left h1 h2_pos.le
    have h_strict : C * (n : ℝ) ^ (-(1 + δ)) < ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      have h_pos1 : 0 < ((n : ℝ) + 1) ^ (-(1 + δ)) := Real.rpow_pos_of_pos h_n1_pos _
      have h_prod : ((n : ℝ) + 1) ^ (1 / 2 + δ) * ((n : ℝ) + 1) ^ (-(1 + δ)) =
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add h_n1_pos]
        congr 1
        ring
      have h_need : C * (2 : ℝ) ^ (1 + δ) < ((n : ℝ) + 1) ^ (1 / 2 + δ) := by linarith
      calc C * (n : ℝ) ^ (-(1 + δ))
          ≤ C * ((2 : ℝ) ^ (1 + δ) * ((n : ℝ) + 1) ^ (-(1 + δ))) :=
            mul_le_mul_of_nonneg_left h_pow_ratio hC.le
        _ = (C * (2 : ℝ) ^ (1 + δ)) * ((n : ℝ) + 1) ^ (-(1 + δ)) := by ring
        _ < ((n : ℝ) + 1) ^ (1 / 2 + δ) * ((n : ℝ) + 1) ^ (-(1 + δ)) :=
            mul_lt_mul_of_pos_right h_need h_pos1
        _ = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := h_prod
    exact h_strict.trans_le h_sq_ge

/-- **Repaired Lemma 3.3 (`moment_decay_of_poly_rate`)**: If `|ξ_k(γ) - ξ(γ)| ≤ C₀ * (k + 1)^(-ε)`
uniformly on `Γ` with `0 < ε < 1` and `1 < r * ε`, then for Cesàro weights `p_k = 1`, there exist
`C > 0` and `δ > 0` (`δ = r * ε - 1`) such that
`expectedValue M (fun γ ↦ |rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ| ^ r) ≤ C * n^(-(1 + δ))`
for all `n ≥ 1`. -/
theorem moment_decay_of_poly_rate {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ : Γ → ℝ} (hξ : Measurable ξ)
    {C₀ ε r : ℝ} (hC₀ : 0 < C₀) (hε0 : 0 < ε) (hε1 : ε < 1) (hrε : 1 < r * ε)
    (h_rate : ∀ k : ℕ, ∀ γ : Γ, |ξs k γ - ξ γ| ≤ C₀ * ((k : ℝ) + 1) ^ (-ε)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      expectedValue M (fun γ ↦ |rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ| ^ r) ≤
        C * (n : ℝ) ^ (-(1 + δ)) := by
  have hr_pos : 0 < r := by nlinarith
  have h1mε : 0 < 1 - ε := by linarith
  have h_sum_rpow : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-ε) ≤ (1 - ε)⁻¹ * (n : ℝ) ^ (1 - ε) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
      · subst hm0
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Real.one_rpow,
          Nat.cast_one, mul_one]
        exact le_inv_of_le_inv₀ h1mε (by linarith)
      · rw [Finset.sum_range_succ]
        have h_ih := ih hm_pos
        have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have h_mvt :
            ((m : ℝ) + 1) ^ (-ε) ≤
              (1 - ε)⁻¹ * (((m : ℝ) + 1) ^ (1 - ε) - (m : ℝ) ^ (1 - ε)) := by
          have h_diff : ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + 1),
              HasDerivAt (fun t : ℝ ↦ (1 - ε)⁻¹ * t ^ (1 - ε)) (x ^ (-ε)) x := by
            intro x hx
            have hx_pos : 0 < x := lt_of_lt_of_le hm_real hx.1
            have hd := ((hasDerivAt_id x).rpow_const (p := 1 - ε) (Or.inl hx_pos.ne')).const_mul
              (1 - ε)⁻¹
            have h_exp : 1 - ε - 1 = -ε := by ring
            rw [one_mul, h_exp, ← mul_assoc, inv_mul_cancel₀ h1mε.ne', one_mul] at hd
            exact hd
          obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope
            (fun t : ℝ ↦ (1 - ε)⁻¹ * t ^ (1 - ε)) (fun t ↦ t ^ (-ε))
            (by linarith : (m : ℝ) < (m : ℝ) + 1)
            (fun x hx ↦ (h_diff x hx).continuousAt.continuousWithinAt)
            (fun x hx ↦ h_diff x (Ioo_subset_Icc_self hx))
          rw [add_sub_cancel_left, div_one, ← mul_sub] at h_eq
          rw [← h_eq]
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm_real hc.1.le) hc.2.le
            (by linarith)
        push_cast at h_mvt ⊢
        linarith
  let K : ℝ := C₀ * (1 - ε)⁻¹
  have hK_pos : 0 < K := mul_pos hC₀ (inv_pos.mpr h1mε)
  refine ⟨K ^ r, Real.rpow_pos_of_pos hK_pos r, r * ε - 1, by linarith, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let B : ℝ := K ^ r * (n : ℝ) ^ (-(1 + (r * ε - 1)))
  have h_ptwise : ∀ γ : Γ, |rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ| ^ r ≤ B := by
    intro γ
    have h_abs : |rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ| ≤ K * (n : ℝ) ^ (-ε) := by
      rw [rieszTransform_eq_inv_mul_sum]
      have hP : rieszPartialSum (fun _ ↦ (1 : ℝ)) n = (n : ℝ) := by simp [rieszPartialSum_def]
      rw [hP]
      have h_rewrite : (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, (1 : ℝ) * ξs k γ) - ξ γ =
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ξs k γ - ξ γ) := by
        simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [h_rewrite, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have h_tri : |∑ k ∈ Finset.range n, (ξs k γ - ξ γ)| ≤
          ∑ k ∈ Finset.range n, |ξs k γ - ξ γ| := Finset.abs_sum_le_sum_abs _ _
      have h_sum1 : ∑ k ∈ Finset.range n, |ξs k γ - ξ γ| ≤
          C₀ * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-ε) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ h_rate k γ
      have h_sum2 := h_sum_rpow n hn
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (ξs k γ - ξ γ)|
          ≤ (n : ℝ)⁻¹ * (C₀ * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-ε)) :=
            mul_le_mul_of_nonneg_left (h_tri.trans h_sum1) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * (C₀ * ((1 - ε)⁻¹ * (n : ℝ) ^ (1 - ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sum2 hC₀.le)
              (inv_nonneg.mpr hn_pos.le)
        _ = K * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 - ε)) := by
            rw [Real.rpow_neg_one]
            simp only [K]
            ring
        _ = K * (n : ℝ) ^ (-ε) := by
            rw [← Real.rpow_add hn_pos]
            congr 2
            ring
    calc |rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ| ^ r
        ≤ (K * (n : ℝ) ^ (-ε)) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) h_abs hr_pos.le
      _ = K ^ r * ((n : ℝ) ^ (-ε)) ^ r :=
          Real.mul_rpow hK_pos.le (Real.rpow_nonneg hn_pos.le _)
      _ = B := by
          simp only [B]
          rw [← Real.rpow_mul hn_pos.le]
          congr 2
          ring
  have hY_meas : Measurable (fun γ : Γ ↦ |rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ| ^ r) := by
    have h_diff : Measurable (fun γ : Γ ↦ rieszTransform (fun _ ↦ 1) ξs n γ - ξ γ) := by
      have h_eq : rieszTransform (fun _ ↦ 1) ξs n =
          fun γ ↦ (rieszPartialSum (fun _ ↦ (1 : ℝ)) n)⁻¹ *
            ∑ k ∈ Finset.range n, (1 : ℝ) * ξs k γ := by
        ext γ; exact rieszTransform_eq_inv_mul_sum _ _ _ _
      rw [h_eq]
      exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (hξs k))).sub hξ
    exact h_diff.norm.pow_const r
  have h_mono := choquetIntegral_mono hM.isMonotoneCapacity hY_meas measurable_const
    ⟨B, fun γ ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact h_ptwise γ⟩
    ⟨|B|, fun _ ↦ le_rfl⟩ h_ptwise
  rw [choquetIntegral_const hM.isMonotoneCapacity, hM.measure_univ, mul_one] at h_mono
  exact h_mono

end Erratum1MomentDecay

/-! ### Erratum 2: Counterexample and Repairs for Theorem 4.1 -/

section Erratum2Tauberian

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h_half : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h
    linarith
  have h_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h_mul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
        ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h_half h_pos.le
      _ = 1 := inv_mul_cancel₀ h_pos.ne'
  have h_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
  have h_eq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

private lemma harmonic_sum_ge_log (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h_step : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1)⁻¹ := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hm2 hm1)).trans ?_
      have h_id : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = ((m : ℝ) + 1)⁻¹ := by
        field_simp [hm1.ne']
        ring
      exact h_id.le
    push_cast at ih ⊢
    have h_eq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h_eq]
    linarith

private lemma hasDerivAt_sqrt_log_add_four {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.log (t + 4)))
      (1 / (2 * (x + 4) * Real.sqrt (Real.log (x + 4)))) x := by
  have hx4 : (0 : ℝ) < x + 4 := by linarith
  have h_log_pos : 0 < Real.log (x + 4) := Real.log_pos (by linarith)
  have hd_inner : HasDerivAt (fun t : ℝ ↦ Real.log (t + 4)) ((x + 4)⁻¹) x := by
    simpa using ((hasDerivAt_id x).add_const (4 : ℝ)).log hx4.ne'
  have hd_sqrt := hd_inner.sqrt h_log_pos.ne'
  convert hd_sqrt using 1
  field_simp [hx4.ne', (Real.sqrt_pos.mpr h_log_pos).ne']

private lemma hasDerivAt_tauber_antideriv {x : ℝ} (hx : -1 < x) :
    HasDerivAt
      (fun t : ℝ ↦
        -2 * Real.sqrt (Real.log (t + 4)) * Real.cos (Real.sqrt (Real.log (t + 4))))
      (Real.sin (Real.sqrt (Real.log (x + 4))) / (x + 4) -
        Real.cos (Real.sqrt (Real.log (x + 4))) / ((x + 4) * Real.sqrt (Real.log (x + 4)))) x := by
  have hx4 : (0 : ℝ) < x + 4 := by linarith
  have h_log_pos : 0 < Real.log (x + 4) := Real.log_pos (by linarith)
  have h_sqrt_pos : 0 < Real.sqrt (Real.log (x + 4)) := Real.sqrt_pos.mpr h_log_pos
  have hf := hasDerivAt_sqrt_log_add_four hx
  have hd1 := hf.const_mul (-2 : ℝ)
  have hd2 := hf.cos
  convert hd1.mul hd2 using 1
  field_simp [hx4.ne', h_sqrt_pos.ne']
  ring

/-- **Counterexample to Theorem 4.1 (`\label{tauber}`, lines 422–431)**:
On `Unit` with the Dirac uncertainty measure `M` and harmonic Riesz weights `p_k = 1 / (k + 1)`
(which satisfy `p_k > 0`, `P_n → ∞`, and `n * p_n / P_n → 0`), the deterministic slowly
oscillating sequence `ξ_k(()) = sin(√log(k + 4))` satisfies `(ξ_n) ∈ m_R(0) ∩ so` and
`n * p_n / P_n → 0`, yet `ξ_n` does not converge almost surely (nor in measure) to `0`. -/
theorem counterexample_tauber_harmonic_weights :
    ∃ (M : Set Unit → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Unit → ℝ) (ξ : Unit → ℝ),
      IsUncertaintyMeasure M ∧ IsRieszWeights p ∧ (∀ k, Measurable (ξs k)) ∧ Measurable ξ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * p n / rieszPartialSum p n) atTop (𝓝 0) ∧
        RieszConvMeasure M p ξs ξ ∧ IsSlowlyOscillating M ξs ∧ ¬ ConvAS M ξs ξ := by
  let M : Set Unit → ℝ := fun A ↦ A.indicator (fun _ ↦ (1 : ℝ)) ()
  let p : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (Real.log (t + 4))
  let ξs : ℕ → Unit → ℝ := fun k _ ↦ Real.sin (f k)
  let ξ : Unit → ℝ := fun _ ↦ 0
  have hM : IsUncertaintyMeasure M := isUncertaintyMeasure_dirac ()
  have hP_ge : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ rieszPartialSum p n := by
    intro n
    rw [rieszPartialSum_def]
    exact harmonic_sum_ge_log n
  have hP_top : Tendsto (rieszPartialSum p) atTop atTop :=
    tendsto_atTop_mono hP_ge
      (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hp : IsRieszWeights p := ⟨fun k ↦ by positivity, hP_top⟩
  have h_np_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n / rieszPartialSum p n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hP_top) (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp [rieszPartialSum_def]
      · have h_le : p 0 ≤ rieszPartialSum p n := by
          rw [rieszPartialSum_def]
          exact Finset.single_le_sum (fun k _ ↦ (hp.1 k).le) (Finset.mem_range.mpr hn_pos)
        have h0 : 0 < rieszPartialSum p n := lt_of_lt_of_le (hp.1 0) h_le
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hp.1 n).le) h0.le
    · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp [rieszPartialSum_def]
      · have h0 : 0 < rieszPartialSum p n := by
          rw [rieszPartialSum_def]
          exact lt_of_lt_of_le (hp.1 0)
            (Finset.single_le_sum (fun k _ ↦ (hp.1 k).le) (Finset.mem_range.mpr hn_pos))
        have h_np_le1 : (n : ℝ) * p n ≤ 1 := by
          simp only [p]
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          linarith
        change (n : ℝ) * p n / rieszPartialSum p n ≤ (rieszPartialSum p n)⁻¹
        rw [← one_div, div_le_div_iff_of_pos_right h0]
        exact h_np_le1
  have hf_lip : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |f b - f a| ≤ (b - a) / (2 * (a + 4) * f a) := by
    intro a b ha hab
    have ha4 : (0 : ℝ) < a + 4 := by linarith
    have hfa_pos : 0 < f a := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
    have h_bound : ∀ x ∈ Icc a b,
        ‖1 / (2 * (x + 4) * f x)‖ ≤ 1 / (2 * (a + 4) * f a) := by
      intro x hx
      have hx4 : (0 : ℝ) < x + 4 := by linarith [hx.1]
      have hx_log : Real.log (a + 4) ≤ Real.log (x + 4) :=
        Real.log_le_log ha4 (by linarith [hx.1])
      have hfx : f a ≤ f x := Real.sqrt_le_sqrt hx_log
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx.1]) zero_le_two) hfx
          hfa_pos.le (by positivity))
    have h_mvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hasDerivAt_sqrt_log_add_four (by linarith [hx.1])).hasDerivWithinAt)
      h_bound (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h_mvt
    calc |f b - f a| ≤ 1 / (2 * (a + 4) * f a) * (b - a) := h_mvt
      _ = (b - a) / (2 * (a + 4) * f a) := by ring
  have h_riesz_conv : RieszConvMeasure M p ξs ξ := by
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let G : ℝ → ℝ := fun t ↦ -2 * f t * Real.cos (f t)
    have h_step_bound : ∀ k : ℕ,
        |p k * Real.sin (f k) - (G (k + 1) - G k)| ≤
          5 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) + 8 * (f ((k : ℝ) + 1) - f k) := by
      intro k
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by linarith
      have hk5 : (0 : ℝ) < (k : ℝ) + 5 := by linarith
      have h_frac1_nn : 0 ≤ 3 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) :=
        div_nonneg (by norm_num) (mul_pos hk1 hk4).le
      obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope G
        (fun x ↦ Real.sin (f x) / (x + 4) - Real.cos (f x) / ((x + 4) * f x))
        (by linarith : (k : ℝ) < (k : ℝ) + 1)
        (fun x hx ↦ (hasDerivAt_tauber_antideriv
          (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_tauber_antideriv (by linarith [hx.1]))
      rw [add_sub_cancel_left, div_one] at h_eq
      have hc4 : (0 : ℝ) < c + 4 := by linarith [hc.1]
      have hfc_pos : 0 < f c := Real.sqrt_pos.mpr (Real.log_pos (by linarith [hc.1]))
      have h1 : |p k * Real.sin (f k) - Real.sin (f k) / ((k : ℝ) + 4)| ≤
          3 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) := by
        have h_id : p k * Real.sin (f k) - Real.sin (f k) / ((k : ℝ) + 4) =
            Real.sin (f k) * (3 / (((k : ℝ) + 1) * ((k : ℝ) + 4))) := by
          simp only [p]
          field_simp [hk1.ne', hk4.ne']
          ring
        rw [h_id, abs_mul, abs_of_nonneg h_frac1_nn]
        exact mul_le_of_le_one_left h_frac1_nn (Real.abs_sin_le_one _)
      have h2 : |Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4)| ≤
          2 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) := by
        have h_split : Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4) =
            (Real.sin (f k) - Real.sin (f c)) / ((k : ℝ) + 4) +
              Real.sin (f c) * ((c - (k : ℝ)) / (((k : ℝ) + 4) * (c + 4))) := by
          field_simp [hk4.ne', hc4.ne']
          ring
        have h_sin_diff : |Real.sin (f k) - Real.sin (f c)| ≤ 1 / (2 * ((k : ℝ) + 4)) := by
          have hfk_ge1 : 1 ≤ f k := by
            have h_log : 1 ≤ Real.log ((k : ℝ) + 4) := by
              rw [← Real.log_exp 1]
              exact Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_le_four])
            simpa [f] using Real.sqrt_le_sqrt h_log
          calc |Real.sin (f k) - Real.sin (f c)|
              ≤ |f k - f c| := Real.abs_sin_sub_sin_le _ _
            _ = |f c - f k| := abs_sub_comm _ _
            _ ≤ (c - (k : ℝ)) / (2 * ((k : ℝ) + 4) * f k) := hf_lip hk_nn hc.1.le
            _ ≤ 1 / (2 * ((k : ℝ) + 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hc.2]
        have h_sub_c : c - (k : ℝ) ≤ 1 := by linarith [hc.2]
        have h_quot_le : (c - (k : ℝ)) / (((k : ℝ) + 4) * (c + 4)) ≤
            1 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) :=
          div_le_div₀ zero_le_one h_sub_c (mul_pos hk4 hk4)
            (mul_le_mul_of_nonneg_left (by linarith [hc.1]) hk4.le)
        calc |Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4)|
            ≤ |(Real.sin (f k) - Real.sin (f c)) / ((k : ℝ) + 4)| +
                |Real.sin (f c) * ((c - (k : ℝ)) / (((k : ℝ) + 4) * (c + 4)))| := by
              rw [h_split]; exact abs_add_le _ _
          _ ≤ (1 / (2 * ((k : ℝ) + 4))) / ((k : ℝ) + 4) +
                1 * (1 / (((k : ℝ) + 4) * ((k : ℝ) + 4))) := by
              rw [abs_div, abs_of_pos hk4, abs_mul, abs_div,
                abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_pos (mul_pos hk4 hc4)]
              refine add_le_add (div_le_div_of_nonneg_right h_sin_diff hk4.le) ?_
              exact mul_le_mul (Real.abs_sin_le_one _) h_quot_le
                (div_nonneg (sub_nonneg.mpr hc.1.le) (mul_pos hk4 hc4).le) zero_le_one
          _ ≤ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) := by
              rw [div_div, one_mul]
              have h_comb : 1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 4)) +
                  1 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) ≤
                  2 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) := by
                have h_half : 1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 4)) ≤
                    1 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) :=
                  one_div_le_one_div_of_le (mul_pos hk4 hk4) (by nlinarith)
                linarith [show 1 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) +
                  1 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) =
                  2 / (((k : ℝ) + 4) * ((k : ℝ) + 4)) by ring]
              refine h_comb.trans ?_
              exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hk1 hk4)
                (mul_le_mul_of_nonneg_right (by linarith) hk4.le)
      have h3 : |Real.cos (f c) / ((c + 4) * f c)| ≤ 8 * (f ((k : ℝ) + 1) - f k) := by
        have hfk1_pos : 0 < f ((k : ℝ) + 1) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
        have h_mvt_f : 1 / (2 * ((k : ℝ) + 5) * f ((k : ℝ) + 1)) ≤ f ((k : ℝ) + 1) - f k := by
          obtain ⟨d, hd, h_eq_f⟩ := exists_hasDerivAt_eq_slope f
            (fun x ↦ 1 / (2 * (x + 4) * f x))
            (by linarith : (k : ℝ) < (k : ℝ) + 1)
            (fun x hx ↦ (hasDerivAt_sqrt_log_add_four
              (by linarith [hx.1])).continuousAt.continuousWithinAt)
            (fun x hx ↦ hasDerivAt_sqrt_log_add_four (by linarith [hx.1]))
          rw [add_sub_cancel_left, div_one] at h_eq_f
          rw [← h_eq_f]
          have hd_pos4 : 0 < d + 4 := by linarith [hd.1]
          have hd_log : Real.log (d + 4) ≤ Real.log ((k : ℝ) + 1 + 4) :=
            Real.log_le_log hd_pos4 (by linarith [hd.2])
          have hfd_le : f d ≤ f ((k : ℝ) + 1) := Real.sqrt_le_sqrt hd_log
          have hfd_pos : 0 < f d := Real.sqrt_pos.mpr (Real.log_pos (by linarith [hd.1]))
          have h_lhs_pos : 0 < 2 * (d + 4) * f d := by positivity
          have h_rhs_le : 2 * (d + 4) * f d ≤ 2 * ((k : ℝ) + 5) * f ((k : ℝ) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hd.2]) zero_le_two) hfd_le
              hfd_pos.le (by positivity)
          exact one_div_le_one_div_of_le h_lhs_pos h_rhs_le
        have hfk1_le_2fc : f ((k : ℝ) + 1) ≤ 2 * f c := by
          have h_log_sq : Real.log ((k : ℝ) + 1 + 4) ≤ 2 * Real.log (c + 4) := by
            have h_quad : (k : ℝ) + 1 + 4 ≤ (c + 4) ^ 2 := by nlinarith [hc.1]
            calc Real.log ((k : ℝ) + 1 + 4)
                ≤ Real.log ((c + 4) ^ 2) := Real.log_le_log (by positivity) h_quad
              _ = 2 * Real.log (c + 4) := by rw [Real.log_pow]; norm_num
          calc f ((k : ℝ) + 1)
              ≤ Real.sqrt (2 * Real.log (c + 4)) := Real.sqrt_le_sqrt h_log_sq
            _ = Real.sqrt 2 * f c := Real.sqrt_mul zero_le_two _
            _ ≤ 2 * f c := by
              have h_sq2 : Real.sqrt 2 ≤ 2 := by
                rw [Real.sqrt_le_iff]; norm_num
              nlinarith
        rw [abs_div, abs_of_pos (mul_pos hc4 hfc_pos)]
        have h_cos_le : |Real.cos (f c)| / ((c + 4) * f c) ≤ 1 / ((c + 4) * f c) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (mul_pos hc4 hfc_pos).le
        have h_den : 1 / ((c + 4) * f c) ≤ 8 * (1 / (2 * ((k : ℝ) + 5) * f ((k : ℝ) + 1))) := by
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hc4 hfc_pos) (by positivity)]
          have h_k5_le : (k : ℝ) + 5 ≤ 2 * (c + 4) := by linarith [hc.1]
          nlinarith [hc.1]
        linarith
      rw [← h_eq]
      have h_decomp : p k * Real.sin (f k) -
          (Real.sin (f c) / (c + 4) - Real.cos (f c) / ((c + 4) * f c)) =
          (p k * Real.sin (f k) - Real.sin (f k) / ((k : ℝ) + 4)) +
            (Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4)) +
              Real.cos (f c) / ((c + 4) * f c) := by ring
      rw [h_decomp]
      calc |(p k * Real.sin (f k) - Real.sin (f k) / ((k : ℝ) + 4)) +
              (Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4)) +
                Real.cos (f c) / ((c + 4) * f c)|
          ≤ |(p k * Real.sin (f k) - Real.sin (f k) / ((k : ℝ) + 4)) +
              (Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4))| +
                |Real.cos (f c) / ((c + 4) * f c)| := abs_add_le _ _
        _ ≤ |p k * Real.sin (f k) - Real.sin (f k) / ((k : ℝ) + 4)| +
              |Real.sin (f k) / ((k : ℝ) + 4) - Real.sin (f c) / (c + 4)| +
                |Real.cos (f c) / ((c + 4) * f c)| := by
              gcongr; exact abs_add_le _ _
        _ ≤ 3 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) + 2 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) +
              8 * (f ((k : ℝ) + 1) - f k) := by linarith
        _ = 5 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) + 8 * (f ((k : ℝ) + 1) - f k) := by ring
    have h_sum_bound : ∀ n : ℕ,
        |∑ k ∈ Finset.range n, p k * Real.sin (f k)| ≤ 10 * f n + 5 := by
      intro n
      have h_tele_G : ∑ k ∈ Finset.range n, (G ((k : ℝ) + 1) - G k) = G n - G 0 := by
        have h_eq_fn : (fun k : ℕ ↦ G ((k : ℝ) + 1) - G k) =
            (fun k : ℕ ↦ G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) := by
          ext k; push_cast; rfl
        rw [h_eq_fn, Finset.sum_range_sub (fun k : ℕ ↦ G (k : ℝ)) n, Nat.cast_zero]
      have h_tele_f : ∑ k ∈ Finset.range n, (f ((k : ℝ) + 1) - f k) = f n - f 0 := by
        have h_eq_fn : (fun k : ℕ ↦ f ((k : ℝ) + 1) - f k) =
            (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) := by
          ext k; push_cast; rfl
        rw [h_eq_fn, Finset.sum_range_sub (fun k : ℕ ↦ f (k : ℝ)) n, Nat.cast_zero]
      have h_tele_frac : ∑ k ∈ Finset.range n, (5 / (((k : ℝ) + 1) * ((k : ℝ) + 4))) ≤ 5 := by
        have h_le_step : ∀ k ∈ Finset.range n,
            5 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) ≤
              5 * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by
          intro k _
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
          have h_id : 5 * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) =
              5 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            field_simp [hk1.ne', hk2.ne']
            ring
          rw [h_id]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        calc ∑ k ∈ Finset.range n, (5 / (((k : ℝ) + 1) * ((k : ℝ) + 4)))
            ≤ ∑ k ∈ Finset.range n, 5 * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) :=
              Finset.sum_le_sum h_le_step
          _ = 5 * ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by
              rw [Finset.mul_sum]
          _ = 5 * (1 - ((n : ℝ) + 1)⁻¹) := by
              have h_eq_fn : (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) =
                  (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹) := by
                ext k; push_cast; ring
              rw [h_eq_fn, Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n]
              simp
          _ ≤ 5 := by
              have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
              linarith
      have h_diff_sum :
          |∑ k ∈ Finset.range n, (p k * Real.sin (f k) - (G ((k : ℝ) + 1) - G k))| ≤
            5 + 8 * (f n - f 0) := by
        calc |∑ k ∈ Finset.range n, (p k * Real.sin (f k) - (G ((k : ℝ) + 1) - G k))|
            ≤ ∑ k ∈ Finset.range n, |p k * Real.sin (f k) - (G ((k : ℝ) + 1) - G k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range n,
                (5 / (((k : ℝ) + 1) * ((k : ℝ) + 4)) + 8 * (f ((k : ℝ) + 1) - f k)) :=
              Finset.sum_le_sum fun k _ ↦ h_step_bound k
          _ = (∑ k ∈ Finset.range n, 5 / (((k : ℝ) + 1) * ((k : ℝ) + 4))) +
                8 * ∑ k ∈ Finset.range n, (f ((k : ℝ) + 1) - f k) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ 5 + 8 * (f n - f 0) := by
              rw [h_tele_f]; linarith
      have h_G_bound : |G n - G 0| ≤ 2 * f n + 2 * f 0 := by
        have hfn_nn : 0 ≤ f n := Real.sqrt_nonneg _
        have hf0_nn : 0 ≤ f 0 := Real.sqrt_nonneg _
        have hGn : |G n| ≤ 2 * f n := by
          simp only [G, abs_mul, abs_neg, Nat.abs_ofNat, abs_of_nonneg hfn_nn]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have hG0 : |G 0| ≤ 2 * f 0 := by
          simp only [G, abs_mul, abs_neg, Nat.abs_ofNat, abs_of_nonneg hf0_nn]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        exact (abs_sub _ _).trans (add_le_add hGn hG0)
      have h_split_sum : ∑ k ∈ Finset.range n, p k * Real.sin (f k) =
          (∑ k ∈ Finset.range n, (p k * Real.sin (f k) - (G ((k : ℝ) + 1) - G k))) +
            (G n - G 0) := by
        rw [Finset.sum_sub_distrib, h_tele_G]
        ring
      rw [h_split_sum]
      have hf0_nn : 0 ≤ f 0 := Real.sqrt_nonneg _
      calc |(∑ k ∈ Finset.range n, (p k * Real.sin (f k) - (G ((k : ℝ) + 1) - G k))) +
              (G n - G 0)|
          ≤ |∑ k ∈ Finset.range n, (p k * Real.sin (f k) - (G ((k : ℝ) + 1) - G k))| +
              |G n - G 0| := abs_add_le _ _
        _ ≤ (5 + 8 * (f n - f 0)) + (2 * f n + 2 * f 0) := add_le_add h_diff_sum h_G_bound
        _ ≤ 10 * f n + 5 := by linarith
    have h_ratio_zero :
        Tendsto (fun n : ℕ ↦ (10 * f n + 5) / Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h_log1_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have h_t1 : Tendsto (fun n : ℕ ↦ 10 * f n / Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h_sq_inv : Tendsto (fun n : ℕ ↦ 10 * Real.sqrt 3 *
            (Real.sqrt (Real.log ((n : ℝ) + 1)))⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp h_log1_top)).const_mul (10 * Real.sqrt 3)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sq_inv
          (Eventually.of_forall fun n ↦ div_nonneg (by positivity)
            (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))) ?_
        rw [eventually_atTop]
        refine ⟨2, fun n hn ↦ ?_⟩
        have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h_log1_pos : 0 < Real.log ((n : ℝ) + 1) :=
          Real.log_pos (by linarith)
        have h_n4_le : (n : ℝ) + 4 ≤ ((n : ℝ) + 1) ^ 3 := by
          have h_id : ((n : ℝ) + 1) ^ 3 =
              ((n : ℝ) + 4) + ((n : ℝ) - 2) * ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 12) + 21 := by ring
          have h_nn : (0 : ℝ) ≤ ((n : ℝ) - 2) * ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 12) :=
            mul_nonneg (by linarith) (by positivity)
          linarith
        have h_log_le : Real.log ((n : ℝ) + 4) ≤ 3 * Real.log ((n : ℝ) + 1) := by
          calc Real.log ((n : ℝ) + 4)
              ≤ Real.log (((n : ℝ) + 1) ^ 3) := Real.log_le_log (by positivity) h_n4_le
            _ = 3 * Real.log ((n : ℝ) + 1) := by
              rw [Real.log_pow]; norm_num
        have h_fn_le : f n ≤ Real.sqrt 3 * Real.sqrt (Real.log ((n : ℝ) + 1)) := by
          calc f n ≤ Real.sqrt (3 * Real.log ((n : ℝ) + 1)) := Real.sqrt_le_sqrt h_log_le
            _ = Real.sqrt 3 * Real.sqrt (Real.log ((n : ℝ) + 1)) :=
              Real.sqrt_mul (by norm_num) _
        have h_sq_self : Real.log ((n : ℝ) + 1) =
            Real.sqrt (Real.log ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 1)) :=
          (Real.mul_self_sqrt h_log1_pos.le).symm
        calc 10 * f n / Real.log ((n : ℝ) + 1)
            ≤ 10 * (Real.sqrt 3 * Real.sqrt (Real.log ((n : ℝ) + 1))) /
                (Real.sqrt (Real.log ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 1))) := by
              rw [← h_sq_self]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_fn_le (by norm_num))
                h_log1_pos.le
          _ = 10 * Real.sqrt 3 * (Real.sqrt (Real.log ((n : ℝ) + 1)))⁻¹ := by
              have h_sp : 0 < Real.sqrt (Real.log ((n : ℝ) + 1)) := Real.sqrt_pos.mpr h_log1_pos
              field_simp [h_sp.ne']
      have h_t2 : Tendsto (fun n : ℕ ↦ 5 / Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h_log1_top).const_mul (5 : ℝ)
      have h_sum_t : Tendsto (fun n : ℕ ↦ 10 * f n / Real.log ((n : ℝ) + 1) +
          5 / Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using h_t1.add h_t2
      refine h_sum_t.congr fun n ↦ ?_
      ring
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h_ratio_zero) ε hε
    refine ⟨max N₁ 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right N₁ 2) hn
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h_log1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hPn_pos : 0 < rieszPartialSum p n := lt_of_lt_of_le h_log1_pos (hP_ge n)
    have h_val_lt : |rieszTransform p ξs n () - ξ ()| < ε := by
      simp only [ξ, sub_zero, rieszTransform_eq_inv_mul_sum, abs_mul,
        abs_of_pos (inv_pos.mpr hPn_pos)]
      have h_step1 : (rieszPartialSum p n)⁻¹ * |∑ k ∈ Finset.range n, p k * ξs k ()| ≤
          (10 * f n + 5) / Real.log ((n : ℝ) + 1) := by
        rw [← div_eq_inv_mul]
        exact div_le_div₀ (by positivity) (h_sum_bound n) h_log1_pos (hP_ge n)
      have h_step2 := hN₁ n (le_trans (le_max_left N₁ 2) hn)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (by positivity) h_log1_pos.le)] at h_step2
      exact h_step1.trans_lt h_step2
    have h_empty : {γ : Unit | ε ≤ |rieszTransform p ξs n γ - ξ γ|} = ∅ := by
      ext γ
      cases γ
      simp [not_le.mpr h_val_lt]
    rw [h_empty, hM.measure_empty, dist_self]
    exact hδ
  have h_so : IsSlowlyOscillating M ξs := by
    intro lam hlam ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hf_top : Tendsto (fun n : ℕ ↦ f n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop))
    have h_so_lim : Tendsto (fun n : ℕ ↦ lam / (2 * f n)) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun n : ℕ ↦ (f n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hf_top
      have h_mul := h_inv.const_mul (lam / 2)
      rw [mul_zero] at h_mul
      exact h_mul.congr fun n ↦ by ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_so_lim) ε hε
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hfn_pos : 0 < f n :=
      Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have h_empty :
        {γ : Unit | ∃ k ∈ Finset.Icc n ⌊(1 + lam) * (n : ℝ)⌋₊, ε ≤ |ξs k γ - ξs n γ|} = ∅ := by
      ext γ
      cases γ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      intro k hk
      obtain ⟨hnk, hk_hi⟩ := Finset.mem_Icc.mp hk
      have h_kn_le : (k : ℝ) - (n : ℝ) ≤ lam * (n : ℝ) := by
        have hk_real : (k : ℝ) ≤ (1 + lam) * (n : ℝ) :=
          le_trans (Nat.cast_le.mpr hk_hi) (Nat.floor_le (by positivity))
        linarith [show (1 + lam) * (n : ℝ) = (n : ℝ) + lam * (n : ℝ) by ring]
      have h_diff : |ξs k () - ξs n ()| ≤ lam / (2 * f n) := by
        calc |ξs k () - ξs n ()|
            ≤ |f k - f n| := Real.abs_sin_sub_sin_le _ _
          _ ≤ ((k : ℝ) - (n : ℝ)) / (2 * ((n : ℝ) + 4) * f n) :=
              hf_lip (Nat.cast_nonneg n) (Nat.cast_le.mpr hnk)
          _ ≤ (lam * (n : ℝ)) / (2 * ((n : ℝ) + 4) * f n) :=
              div_le_div_of_nonneg_right h_kn_le (by positivity)
          _ ≤ lam / (2 * f n) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h_bound := hN n (le_trans (le_max_left N 1) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_bound
      exact h_diff.trans_lt h_bound
    rw [h_empty, hM.measure_empty, dist_self]
    exact hδ
  refine ⟨M, p, ξs, ξ, hM, hp, fun _ ↦ measurable_const, measurable_const,
    h_np_zero, h_riesz_conv, h_so, fun h_conv_as ↦ ?_⟩
  obtain ⟨Γ₀, _, hΓ₀_one, h_lim⟩ := h_conv_as
  have h_unit_mem : () ∈ Γ₀ := by
    by_contra h_not
    have h_zero : M Γ₀ = 0 := indicator_of_notMem h_not _
    linarith
  have h_sin_zero := h_lim () h_unit_mem
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_sin_zero) (1 / 2) (by norm_num)
  let m : ℕ := ⌈f N⌉₊ + 1
  let t₀ : ℝ := 2 * Real.pi * (m : ℝ) + Real.pi / 2
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos _
  have ht₀_gt4 : 4 < t₀ := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    dsimp only [t₀]
    nlinarith
  have hfN_lt_t₀ : f N < t₀ := by
    have h1 : f N ≤ (⌈f N⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈f N⌉₊ : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    dsimp only [t₀]
    nlinarith
  let k : ℕ := ⌈Real.exp (t₀ ^ 2)⌉₊
  have hk_ge_exp : Real.exp (t₀ ^ 2) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_exp : (k : ℝ) < Real.exp (t₀ ^ 2) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
  have h_exp_gt5 : 5 < Real.exp (t₀ ^ 2) := by
    have h_sq : 4 < t₀ ^ 2 := by nlinarith
    have h1 : Real.exp 4 < Real.exp (t₀ ^ 2) := Real.exp_lt_exp.mpr h_sq
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h_exp4 : (16 : ℝ) < Real.exp 4 := by
      have h_eq2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have h_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith
    linarith
  have hfk_ge_t₀ : t₀ ≤ f k := by
    have h_log : t₀ ^ 2 ≤ Real.log ((k : ℝ) + 4) := by
      rw [← Real.log_exp (t₀ ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    calc t₀ = Real.sqrt (t₀ ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ f k := Real.sqrt_le_sqrt h_log
  have hNk : N ≤ k := by
    by_contra h_lt
    push Not at h_lt
    have h_le : f k ≤ f N := Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h_lt.le 4))
    linarith
  have hfk_le_t₀_half : f k ≤ t₀ + 1 / 2 := by
    let a : ℝ := Real.exp (t₀ ^ 2) - 4
    have ha_nn : 0 ≤ a := by linarith
    have hfa : f a = t₀ := by
      have : a + 4 = Real.exp (t₀ ^ 2) := by ring
      simp only [f, this, Real.log_exp]
      exact Real.sqrt_sq (by linarith)
    have h_lip_k := hf_lip ha_nn (by linarith : a ≤ (k : ℝ))
    rw [hfa, abs_of_nonneg (sub_nonneg.mpr hfk_ge_t₀)] at h_lip_k
    have h_num : (k : ℝ) - a ≤ 5 := by dsimp only [a]; linarith
    have h_den : 10 ≤ 2 * (a + 4) * t₀ := by
      have : a + 4 = Real.exp (t₀ ^ 2) := by ring
      rw [this]
      nlinarith
    have h_div_le : ((k : ℝ) - a) / (2 * (a + 4) * t₀) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let δ₀ : ℝ := f k - t₀
  have hδ₀_nn : 0 ≤ δ₀ := sub_nonneg.mpr hfk_ge_t₀
  have hδ₀_le : δ₀ ≤ 1 / 2 := by dsimp only [δ₀]; linarith
  have h_sin_val : Real.sin (f k) = Real.cos δ₀ := by
    have hfk_eq : f k = (δ₀ + Real.pi / 2) + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [δ₀, t₀]; ring
    rw [hfk_eq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]
  have h_cos_big : 1 / 2 < Real.cos δ₀ := by
    have h_quad := Real.one_sub_sq_div_two_le_cos (x := δ₀)
    nlinarith
  have h_small := hN k hNk
  rw [Real.dist_eq] at h_small
  simp only [ξs, ξ, sub_zero, h_sin_val, abs_of_pos (by linarith : 0 < Real.cos δ₀)] at h_small
  linarith

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Repaired Theorem 4.1 (convergence in measure under Cesàro weights)**: For unit Riesz
weights `p_k = 1`, if `(ξ_n)` is Cesàro-convergent in measure to `ξ` (`RieszConvMeasure`) and
slowly oscillating in measure (`IsSlowlyOscillating`), then `(ξ_n)` converges to `ξ` in measure
(`ConvMeasure`). -/
theorem tauberian_convMeasure_cesaro {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hriesz : RieszConvMeasure M (fun _ ↦ 1) ξs ξ)
    (hso : IsSlowlyOscillating M ξs) :
    ConvMeasure M ξs ξ := by
  let p : ℕ → ℝ := fun _ ↦ 1
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by linarith
  have hε3 : 0 < ε / 3 := by linarith
  have hε6 : 0 < ε / 6 := by linarith
  have hε12 : 0 < ε / 12 := by linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hriesz (ε / 12) hε12)) (δ / 3) hδ3
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hriesz (ε / 6) hε6)) (δ / 3) hδ3
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp (hso 1 zero_lt_one (ε / 3) hε3)) (δ / 3) hδ3
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₃ 1) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let m : ℕ := ⌊(1 + (1 : ℝ)) * (n : ℝ)⌋₊
  have hm_eq : m = 2 * n := by
    dsimp only [m]
    have h2 : (1 + (1 : ℝ)) * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [h2, Nat.floor_natCast]
  have h_card : (Finset.Ico n m).card = n := by
    rw [Nat.card_Ico, hm_eq]
    omega
  have h_sub : {γ | ε ≤ |ξs n γ - ξ γ|} ⊆
      {γ | ε / 12 ≤ |rieszTransform p ξs m γ - ξ γ|} ∪
        ({γ | ε / 6 ≤ |rieszTransform p ξs n γ - ξ γ|} ∪
          {γ | ∃ k ∈ Finset.Icc n m, ε / 3 ≤ |ξs k γ - ξs n γ|}) := by
    intro γ hγ
    simp only [mem_ofPred_eq, mem_union] at hγ ⊢
    by_contra h_not
    push Not at h_not
    obtain ⟨hm_lt, hn_lt, hso_lt⟩ := h_not
    have h_alg : ξs n γ - ξ γ =
        2 * (rieszTransform p ξs m γ - ξ γ) - (rieszTransform p ξs n γ - ξ γ) -
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ) := by
      rw [rieszTransform_eq_inv_mul_sum, rieszTransform_eq_inv_mul_sum]
      have hPm : rieszPartialSum p m = (2 * n : ℝ) := by
        simp [rieszPartialSum_def, p, hm_eq]
      have hPn : rieszPartialSum p n = (n : ℝ) := by
        simp [rieszPartialSum_def, p]
      rw [hPm, hPn]
      have h_split : ∑ k ∈ Finset.range m, p k * ξs k γ =
          (∑ k ∈ Finset.range n, p k * ξs k γ) + ∑ k ∈ Finset.Ico n m, p k * ξs k γ := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ m)]
      rw [h_split]
      have h_ico_sum : ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ) =
          (∑ k ∈ Finset.Ico n m, ξs k γ) - (n : ℝ) * ξs n γ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, h_card, nsmul_eq_mul]
      simp only [p, one_mul] at h_ico_sum ⊢
      rw [h_ico_sum]
      field_simp [hn_pos.ne']
      ring
    have h_ico_bound : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)| ≤ ε / 3 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have h_sum_abs : |∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)| ≤
          ∑ k ∈ Finset.Ico n m, |ξs k γ - ξs n γ| := Finset.abs_sum_le_sum_abs _ _
      have h_term_le : ∀ k ∈ Finset.Ico n m, |ξs k γ - ξs n γ| ≤ ε / 3 := by
        intro k hk
        have hk_icc : k ∈ Finset.Icc n m := Finset.Ico_subset_Icc_self hk
        exact (hso_lt k hk_icc).le
      have h_sum_le : ∑ k ∈ Finset.Ico n m, |ξs k γ - ξs n γ| ≤ (n : ℝ) * (ε / 3) := by
        have h_c := Finset.sum_le_sum h_term_le
        rw [Finset.sum_const, h_card, nsmul_eq_mul] at h_c
        exact h_c
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left (h_sum_abs.trans h_sum_le) (inv_nonneg.mpr hn_pos.le)
        _ = ε / 3 := inv_mul_cancel_left₀ hn_pos.ne' _
    have h_tri : |ξs n γ - ξ γ| ≤
        2 * |rieszTransform p ξs m γ - ξ γ| + |rieszTransform p ξs n γ - ξ γ| +
          |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)| := by
      rw [h_alg]
      calc |2 * (rieszTransform p ξs m γ - ξ γ) - (rieszTransform p ξs n γ - ξ γ) -
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)|
          ≤ |2 * (rieszTransform p ξs m γ - ξ γ) - (rieszTransform p ξs n γ - ξ γ)| +
              |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)| := abs_sub _ _
        _ ≤ (|2 * (rieszTransform p ξs m γ - ξ γ)| + |rieszTransform p ξs n γ - ξ γ|) +
              |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)| := by
            gcongr
            exact abs_sub _ _
        _ = 2 * |rieszTransform p ξs m γ - ξ γ| + |rieszTransform p ξs n γ - ξ γ| +
              |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico n m, (ξs k γ - ξs n γ)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hm_meas_lhs : MeasurableSet {γ | ε ≤ |ξs n γ - ξ γ|} :=
    measurableSet_le measurable_const ((hξs n).sub hξ).norm
  have hν_meas : ∀ k, Measurable (rieszTransform p ξs k) := fun k ↦ by
    have h_eq : rieszTransform p ξs k =
        fun γ ↦ (rieszPartialSum p k)⁻¹ * ∑ i ∈ Finset.range k, p i * ξs i γ := by
      ext γ; exact rieszTransform_eq_inv_mul_sum p ξs k γ
    rw [h_eq]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hξs i))
  have hm1 : MeasurableSet {γ | ε / 12 ≤ |rieszTransform p ξs m γ - ξ γ|} :=
    measurableSet_le measurable_const ((hν_meas m).sub hξ).norm
  have hm2 : MeasurableSet {γ | ε / 6 ≤ |rieszTransform p ξs n γ - ξ γ|} :=
    measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
  have hm3 : MeasurableSet {γ | ∃ k ∈ Finset.Icc n m, ε / 3 ≤ |ξs k γ - ξs n γ|} := by
    have h_eq : {γ | ∃ k ∈ Finset.Icc n m, ε / 3 ≤ |ξs k γ - ξs n γ|} =
        ⋃ k ∈ Finset.Icc n m, {γ | ε / 3 ≤ |ξs k γ - ξs n γ|} := by
      ext γ; simp
    rw [h_eq]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      measurableSet_le measurable_const ((hξs k).sub (hξs n)).norm
  have h_le_sum : M {γ | ε ≤ |ξs n γ - ξ γ|} ≤
      M {γ | ε / 12 ≤ |rieszTransform p ξs m γ - ξ γ|} +
        (M {γ | ε / 6 ≤ |rieszTransform p ξs n γ - ξ γ|} +
          M {γ | ∃ k ∈ Finset.Icc n m, ε / 3 ≤ |ξs k γ - ξs n γ|}) :=
    (hM.mono hm_meas_lhs (hm1.union (hm2.union hm3)) h_sub).trans
      ((hM.measure_union_le hm1 (hm2.union hm3)).trans
        (add_le_add le_rfl (hM.measure_union_le hm2 hm3)))
  have h1 := hN₁ m (by omega)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hn))
  have h3 := hN₃ n (le_trans (le_max_left N₃ 1) (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hm1)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hm2)] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hm3)] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hm_meas_lhs)]
  linarith

/-- **Repaired Theorem 4.1 (almost sure convergence under summable geometric block tails)**:
If along geometric blocks `n_j = 2 ^ j`, for every `k ≥ 1` the tail probabilities of both
`|S_{2^j} - ξ|` and `max_{2^j ≤ m ≤ 2^{j+1}} |ξ_m - S_{2^j}|` are summable in `j`, then
`ξ_n → ξ` almost surely (`ConvAS`). -/
theorem tauberian_convAS_of_summable {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (h_sum_riesz : ∀ k : ℕ, Summable (fun j : ℕ ↦
      M {γ | (1 / (2 * ((k : ℝ) + 1))) ≤ |rieszTransform p ξs (2 ^ j) γ - ξ γ|}))
    (h_sum_osc : ∀ k : ℕ, Summable (fun j : ℕ ↦
      M {γ | ∃ m ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
        (1 / (2 * ((k : ℝ) + 1))) ≤ |ξs m γ - rieszTransform p ξs (2 ^ j) γ|})) :
    ConvAS M ξs ξ := by
  have hν_meas : ∀ n, Measurable (rieszTransform p ξs n) := fun n ↦ by
    have h_eq : rieszTransform p ξs n =
        fun γ ↦ (rieszPartialSum p n)⁻¹ * ∑ i ∈ Finset.range n, p i * ξs i γ := by
      ext γ; exact rieszTransform_eq_inv_mul_sum p ξs n γ
    rw [h_eq]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hξs i))
  let A : ℕ → ℕ → Set Γ := fun k j ↦
    {γ | (1 / (2 * ((k : ℝ) + 1))) ≤ |rieszTransform p ξs (2 ^ j) γ - ξ γ|}
  let B : ℕ → ℕ → Set Γ := fun k j ↦
    {γ | ∃ m ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
      (1 / (2 * ((k : ℝ) + 1))) ≤ |ξs m γ - rieszTransform p ξs (2 ^ j) γ|}
  have hA_meas : ∀ k j, MeasurableSet (A k j) := fun k j ↦
    measurableSet_le measurable_const ((hν_meas (2 ^ j)).sub hξ).norm
  have hB_meas : ∀ k j, MeasurableSet (B k j) := fun k j ↦ by
    have h_eq : B k j = ⋃ m ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
        {γ | (1 / (2 * ((k : ℝ) + 1))) ≤ |ξs m γ - rieszTransform p ξs (2 ^ j) γ|} := by
      ext γ; simp [B]
    rw [h_eq]
    exact Finset.measurableSet_biUnion _ fun m _ ↦
      measurableSet_le measurable_const ((hξs m).sub (hν_meas (2 ^ j))).norm
  let E : ℕ → ℕ → Set Γ := fun k j ↦ A k j ∪ B k j
  have hE_meas : ∀ k j, MeasurableSet (E k j) := fun k j ↦ (hA_meas k j).union (hB_meas k j)
  have hE_sum : ∀ k, Summable (fun j ↦ M (E k j)) := by
    intro k
    exact Summable.of_nonneg_of_le (fun j ↦ hM.nonneg (hE_meas k j))
      (fun j ↦ hM.measure_union_le (hA_meas k j) (hB_meas k j))
      ((h_sum_riesz k).add (h_sum_osc k))
  let N : Set Γ := ⋃ k : ℕ, ⋂ m : ℕ, ⋃ j ≥ m, E k j
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion fun k ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      hE_meas k j
  have hN_zero : M N = 0 := by
    have h_each : ∀ k : ℕ, M (⋂ m : ℕ, ⋃ j ≥ m, E k j) = 0 := fun k ↦
      hM.borel_cantelli (E k) (hE_meas k) (hE_sum k)
    have h_le := hM.measure_iUnion_le (fun k ↦ ⋂ m : ℕ, ⋃ j ≥ m, E k j)
      (fun k ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ ↦ hE_meas k j)
      (by simp [h_each, summable_zero])
    simp only [h_each, tsum_zero] at h_le
    exact le_antisymm h_le (hM.nonneg hN_meas)
  refine ⟨Nᶜ, hN_meas.compl,
    (hM.measure_eq_one_iff_compl_eq_zero hN_meas.compl).mpr (by simpa using hN_zero),
    fun γ hγ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hγ_not_K : γ ∉ ⋂ m : ℕ, ⋃ j ≥ m, E K j := fun hmem ↦ hγ (mem_iUnion.mpr ⟨K, hmem⟩)
  simp only [mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hγ_not_K
  obtain ⟨J₀, hJ₀⟩ := hγ_not_K
  refine ⟨2 ^ J₀, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos J₀) hn
  let j : ℕ := Nat.log 2 n
  have hj_ge : J₀ ≤ j := Nat.le_log_of_pow_le (by norm_num) hn
  have h_pow_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have h_lt_pow : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hγ_not_Ej : γ ∉ E K j := hJ₀ j hj_ge
  have hγ_not_A : γ ∉ A K j := fun hmem ↦ hγ_not_Ej (Or.inl hmem)
  have hγ_not_B : γ ∉ B K j := fun hmem ↦ hγ_not_Ej (Or.inr hmem)
  simp only [A, mem_ofPred_eq, not_le] at hγ_not_A
  simp only [B, mem_ofPred_eq, not_exists, not_and, not_le] at hγ_not_B
  have h_osc := hγ_not_B n (Finset.mem_Icc.mpr ⟨h_pow_le, h_lt_pow.le⟩)
  rw [Real.dist_eq]
  have h_tri : |ξs n γ - ξ γ| ≤
      |ξs n γ - rieszTransform p ξs (2 ^ j) γ| + |rieszTransform p ξs (2 ^ j) γ - ξ γ| := by
    calc |ξs n γ - ξ γ|
        = |(ξs n γ - rieszTransform p ξs (2 ^ j) γ) +
            (rieszTransform p ξs (2 ^ j) γ - ξ γ)| := by
          congr 1; ring
      _ ≤ |ξs n γ - rieszTransform p ξs (2 ^ j) γ| +
            |rieszTransform p ξs (2 ^ j) γ - ξ γ| := abs_add_le _ _
  have h_inv : 1 / ((K : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    linarith
  have h_two_halves : 1 / (2 * ((K : ℝ) + 1)) + 1 / (2 * ((K : ℝ) + 1)) = 1 / ((K : ℝ) + 1) := by
    field_simp
    ring
  linarith

end Erratum2Tauberian

/-! ### Erratum 3: Counterexample to `m ⊆ m_A` and `m ⊆ m_R` for Unbounded Sequences -/

section Erratum3MeasureInclusion

private lemma four_mul_le_two_pow {j : ℕ} (hj : 8 ≤ j) : 4 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- **Counterexample to Proposition 4.1 (`m ⊆ m_A`, line 576) and Table 1 (`m ⊆ m_R`, lines 537
and 697)**: On `(ℝ, volume.restrict (Icc 0 1))` with unit weights `p_k = 1` (the Cesàro matrix),
there exists a sequence `(ξ_n)` of measurable uncertain variables converging in measure to `0`
(`ConvMeasure M ξs 0`), yet failing to be Cesàro-convergent in measure
(`¬ RieszConvMeasure M p ξs 0`). -/
theorem counterexample_convMeasure_not_cesaro :
    ∃ (M : Set ℝ → ℝ) (p : ℕ → ℝ) (ξs : ℕ → ℝ → ℝ),
      IsUncertaintyMeasure M ∧ IsRieszWeights p ∧ (∀ k, Measurable (ξs k)) ∧
        ConvMeasure M ξs 0 ∧ ¬ RieszConvMeasure M p ξs 0 := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let M : Set ℝ → ℝ := μ.real
  let p : ℕ → ℝ := fun _ ↦ 1
  let block : ℕ → ℕ := fun k ↦ Nat.log 2 k
  let ξs : ℕ → ℝ → ℝ := fun k γ ↦
    if 2 ≤ block k then
      (Icc (((k % block k : ℕ) : ℝ) / (block k : ℝ))
        ((((k % block k : ℕ) + 1 : ℝ) / (block k : ℝ)))).indicator
        (fun _ ↦ (k : ℝ) + 1) γ
    else 0
  have hM : IsUncertaintyMeasure M := isUncertaintyMeasure_measureReal μ
  have hp : IsRieszWeights p :=
    ⟨fun _ ↦ zero_lt_one, by simpa [p] using tendsto_natCast_atTop_atTop⟩
  have h_meas : ∀ k, Measurable (ξs k) := by
    intro k
    dsimp only [ξs]
    split_ifs
    · exact measurable_const.indicator measurableSet_Icc
    · exact measurable_const
  have h_conv_m : ConvMeasure M ξs 0 := by
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
    refine ⟨2 ^ (max J 2), fun k hk ↦ ?_⟩
    have hj_ge : max J 2 ≤ block k := Nat.le_log_of_pow_le (by norm_num) hk
    have hj2 : 2 ≤ block k := le_trans (le_max_right J 2) hj_ge
    have hj_pos : (0 : ℝ) < (block k : ℝ) := Nat.cast_pos.mpr (by omega)
    let I_k : Set ℝ :=
      Icc (((k % block k : ℕ) : ℝ) / (block k : ℝ))
        ((((k % block k : ℕ) + 1 : ℝ) / (block k : ℝ)))
    have h_sub : {γ : ℝ | ε ≤ |ξs k γ - (0 : ℝ → ℝ) γ|} ⊆ I_k := by
      intro γ hγ
      simp only [Pi.zero_apply, sub_zero, mem_ofPred_eq, ξs, hj2, ↓reduceIte] at hγ
      by_contra hγ_not
      change γ ∉ I_k at hγ_not
      rw [indicator_of_notMem hγ_not, abs_zero] at hγ
      linarith
    have h_meas_lhs : MeasurableSet {γ : ℝ | ε ≤ |ξs k γ - (0 : ℝ → ℝ) γ|} :=
      measurableSet_le measurable_const ((h_meas k).sub measurable_const).norm
    have h_le_Ik : M {γ : ℝ | ε ≤ |ξs k γ - (0 : ℝ → ℝ) γ|} ≤ M I_k :=
      hM.mono h_meas_lhs measurableSet_Icc h_sub
    have h_MIk : M I_k ≤ 1 / (block k : ℝ) := by
      have h_vol : μ I_k ≤ volume I_k := by
        dsimp only [μ]
        rw [Measure.restrict_apply measurableSet_Icc]
        exact measure_mono inter_subset_left
      have h_Ik_vol : volume I_k = ENNReal.ofReal (1 / (block k : ℝ)) := by
        simp only [I_k, Real.volume_Icc]
        congr 1
        field_simp [hj_pos.ne']
        ring
      rw [h_Ik_vol] at h_vol
      have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_vol
      rw [ENNReal.toReal_ofReal (by positivity)] at h_toReal
      exact h_toReal
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg h_meas_lhs)]
    refine (h_le_Ik.trans h_MIk).trans_lt ?_
    rw [div_lt_iff₀ hj_pos]
    have hJ' : 1 < (J : ℝ) * δ := (div_lt_iff₀ hδ).mp hJ
    have h_le_bk : (J : ℝ) ≤ (block k : ℝ) := by
      exact_mod_cast le_trans (le_max_left J 2) hj_ge
    nlinarith
  refine ⟨M, p, ξs, hM, hp, h_meas, h_conv_m, fun h_riesz_m ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (h_riesz_m 1 zero_lt_one)) (1 / 2) (by norm_num)
  let j : ℕ := max N₀ 8
  let n : ℕ := 2 ^ (j + 1)
  have hn_ge : N₀ ≤ n :=
    le_trans (le_max_left N₀ 8)
      (le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
  have hj_ge8 : 8 ≤ j := le_max_right N₀ 8
  have h4j : 4 * j ≤ 2 ^ j := four_mul_le_two_pow hj_ge8
  have h_pow_succ : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_all_big : Icc (0 : ℝ) 1 ⊆ {γ : ℝ | 1 ≤ |rieszTransform p ξs n γ - (0 : ℝ → ℝ) γ|} := by
    intro γ hγ
    simp only [Pi.zero_apply, sub_zero, mem_ofPred_eq]
    have hγ0 : 0 ≤ γ := (mem_Icc.mp hγ).1
    have hγ1 : γ ≤ 1 := (mem_Icc.mp hγ).2
    let r : ℕ := min ⌊γ * (j : ℝ)⌋₊ (j - 1)
    have hr_lt : r < j := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (by omega) zero_lt_one)
    have hγ_in_r : γ ∈ Icc (((r : ℕ) : ℝ) / (j : ℝ)) ((((r + 1 : ℕ) : ℝ) / (j : ℝ))) := by
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hj_pos]
        have hr_le : (r : ℝ) ≤ γ * (j : ℝ) := by
          have : r ≤ ⌊γ * (j : ℝ)⌋₊ := Nat.min_le_left _ _
          exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le (mul_nonneg hγ0 hj_pos.le))
        exact hr_le
      · rw [le_div_iff₀ hj_pos]
        by_cases h_min : ⌊γ * (j : ℝ)⌋₊ ≤ j - 1
        · have hr_eq : r = ⌊γ * (j : ℝ)⌋₊ := Nat.min_eq_left h_min
          rw [hr_eq]
          push_cast
          exact (Nat.lt_floor_add_one (γ * (j : ℝ))).le
        · have hr_eq : r = j - 1 := Nat.min_eq_right (le_of_not_ge h_min)
          have hr1 : r + 1 = j := by omega
          rw [hr1]
          nlinarith
    have h_nonneg_term : ∀ k ∈ Finset.range n, 0 ≤ p k * ξs k γ := by
      intro k _
      simp only [p, one_mul, ξs]
      split_ifs
      · exact indicator_nonneg (fun _ _ ↦ by positivity) _
      · exact le_rfl
    let hit : Finset ℕ := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k ↦ k % j = r)
    have h_hit_sub : hit ⊆ Finset.range n := by
      intro k hk
      have hk_ico := (Finset.mem_filter.mp hk).1
      rw [Finset.mem_Ico] at hk_ico
      exact Finset.mem_range.mpr hk_ico.2
    have h_hit_term : ∀ k ∈ hit, ((2 ^ j : ℕ) : ℝ) ≤ p k * ξs k γ := by
      intro k hk
      obtain ⟨hk_ico, hk_mod⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_Ico] at hk_ico
      have hk_pos : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos j) hk_ico.1)
      have h_bk : block k = j := le_antisymm
        (Nat.le_pred_of_lt (Nat.log_lt_of_lt_pow hk_pos hk_ico.2))
        (Nat.le_log_of_pow_le (by norm_num) hk_ico.1)
      simp only [p, one_mul, ξs, h_bk, show 2 ≤ j by omega, ↓reduceIte, hk_mod]
      have hγ_in_r' : γ ∈ Icc (((r : ℕ) : ℝ) / (j : ℝ)) ((((r : ℕ) : ℝ) + 1) / (j : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_one] using hγ_in_r
      rw [indicator_of_mem hγ_in_r']
      exact_mod_cast le_trans hk_ico.1 (Nat.le_succ k)
    let q : ℕ := 2 ^ j / j - 2
    have h_hit_card : q ≤ hit.card := by
      let b : ℕ := 2 ^ j / j + 1
      let f : ℕ → ℕ := fun t ↦ (b + t) * j + r
      have hf_inj : Set.InjOn f (Finset.range q) := by
        intro t₁ _ t₂ _ h_eq
        have h_mul : (b + t₁) * j = (b + t₂) * j := Nat.add_right_cancel h_eq
        exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right (by omega : 0 < j) h_mul)
      have hf_mem : ∀ t ∈ Finset.range q, f t ∈ hit := by
        intro t ht
        have ht_lt : t < q := Finset.mem_range.mp ht
        have hj_pos_nat : 0 < j := by omega
        have h_lt_bj : 2 ^ j < b * j := by
          simpa [b, Nat.succ_mul] using Nat.lt_div_mul_add hj_pos_nat
        have h_f_lo : 2 ^ j ≤ f t := by
          have h1 : b * j ≤ (b + t) * j := Nat.mul_le_mul_right j (Nat.le_add_right b t)
          exact le_trans h_lt_bj.le (le_trans h1 (Nat.le_add_right _ r))
        have hq4 : 4 ≤ 2 ^ j / j := (Nat.le_div_iff_mul_le hj_pos_nat).mpr h4j
        have h_bt_le : b + t ≤ 2 ^ j / j + (2 ^ j / j - 2) - 1 + 1 := by
          have : t + 1 ≤ 2 ^ j / j - 2 := ht_lt
          omega
        have h_le_two_div : b + t + 1 ≤ 2 * (2 ^ j / j) := by
          dsimp only [b, q] at ht_lt ⊢
          omega
        have h_f_hi : f t < 2 ^ (j + 1) := by
          have h_mul_le : (b + t) * j + j ≤ 2 * (2 ^ j / j) * j := by
            have h1 : (b + t + 1) * j ≤ (2 * (2 ^ j / j)) * j :=
              Nat.mul_le_mul_right j h_le_two_div
            simpa [Nat.succ_mul] using h1
          have h_two_mul : 2 * (2 ^ j / j) * j ≤ 2 ^ (j + 1) := by
            calc 2 * (2 ^ j / j) * j = 2 * ((2 ^ j / j) * j) := by ring
              _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
              _ = 2 ^ j + 2 ^ j := two_mul (2 ^ j)
              _ = 2 ^ (j + 1) := h_pow_succ.symm
          exact lt_of_lt_of_le (Nat.add_lt_add_left hr_lt _) (h_mul_le.trans h_two_mul)
        have h_f_mod : f t % j = r := by
          have h_add : f t = r + (b + t) * j := by dsimp only [f]; ring
          rw [h_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h_f_lo, h_f_hi⟩, h_f_mod⟩
      calc q = (Finset.range q).card := (Finset.card_range q).symm
        _ ≤ hit.card := Finset.card_le_card_of_injOn (f := f) hf_mem hf_inj
    have h_sum_ge : (q : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range n, p k * ξs k γ := by
      have h1 : ∑ k ∈ hit, ((2 ^ j : ℕ) : ℝ) ≤ ∑ k ∈ hit, p k * ξs k γ :=
        Finset.sum_le_sum h_hit_term
      have h2 : ∑ k ∈ hit, p k * ξs k γ ≤ ∑ k ∈ Finset.range n, p k * ξs k γ :=
        Finset.sum_le_sum_of_subset_of_nonneg h_hit_sub (fun k hk _ ↦ h_nonneg_term k hk)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h3 : (q : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (hit.card : ℝ) * ((2 ^ j : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_hit_card) (Nat.cast_nonneg _)
      exact h3.trans (h1.trans h2)
    have h_riesz_ge : 1 ≤ rieszTransform p ξs n γ := by
      rw [rieszTransform_eq_inv_mul_sum]
      have hPn : rieszPartialSum p n = (n : ℝ) := by simp [rieszPartialSum_def, p]
      rw [hPn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos (j + 1))
      rw [← div_eq_inv_mul, le_div_iff₀ hn_pos, one_mul]
      have h_q_ge2 : 2 ≤ q := by
        have hq4 : 4 ≤ 2 ^ j / j := (Nat.le_div_iff_mul_le (by omega)).mpr h4j
        dsimp only [q]
        omega
      have h_nat_ineq : n ≤ q * 2 ^ j :=
        calc n = 2 ^ j + 2 ^ j := h_pow_succ
          _ = 2 * 2 ^ j := (two_mul (2 ^ j)).symm
          _ ≤ q * 2 ^ j := Nat.mul_le_mul_right _ h_q_ge2
      have h_cast : (n : ℝ) ≤ (q : ℝ) * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h_nat_ineq
      exact h_cast.trans h_sum_ge
    exact h_riesz_ge.trans (le_abs_self _)
  have h_meas_big : MeasurableSet {γ : ℝ | 1 ≤ |rieszTransform p ξs n γ - (0 : ℝ → ℝ) γ|} := by
    have h_eq : rieszTransform p ξs n =
        fun γ ↦ (rieszPartialSum p n)⁻¹ * ∑ k ∈ Finset.range n, p k * ξs k γ := by
      ext γ; exact rieszTransform_eq_inv_mul_sum p ξs n γ
    rw [h_eq]
    exact measurableSet_le measurable_const
      ((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (h_meas k))).sub measurable_const).norm
  have hM_ge : 1 ≤ M {γ : ℝ | 1 ≤ |rieszTransform p ξs n γ - (0 : ℝ → ℝ) γ|} := by
    have hMIcc : M (Icc (0 : ℝ) 1) = 1 := by
      simp [M, μ, Measure.real, Real.volume_Icc]
    calc 1 = M (Icc (0 : ℝ) 1) := hMIcc.symm
      _ ≤ M {γ : ℝ | 1 ≤ |rieszTransform p ξs n γ - (0 : ℝ → ℝ) γ|} :=
        hM.mono measurableSet_Icc h_meas_big h_all_big
  have h_small := hN₀ n hn_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg h_meas_big)] at h_small
  linarith

end Erratum3MeasureInclusion

end Papers.arxiv_2509_03756
