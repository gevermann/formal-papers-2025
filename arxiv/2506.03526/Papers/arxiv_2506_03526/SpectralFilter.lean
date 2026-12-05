module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2506_03526.TikhonovTransform

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spectral Decay Assumption, Filter Integral Bound, and Variance Expectation (Section 5)

This module formalizes the spectral decay hypothesis, the integral spectral-filter bound, the
uncorrelated second-moment projection bound, and the filter-to-expectation reduction from
Section 5 of Cen, Zhang, and Zhong, *A randomized progressive iterative regularization method for
data fitting problems* (`arXiv:2506.03526`):

1. **Polynomial eigenvalue decay (`SpectralDecayAssumption`)**:
   `ρ_k ≤ C * (k + 1) ^ (-α)` for the sorted eigenvalues `ρ_0 ≥ ρ_1 ≥ ...` of `Qᵀ * Q`.
2. **Integral spectral filter bound (`spectralFilterSum_le_rpow`)**:
   for `1 < α` and `0 < lam ≤ C`, proves
   `∑ k, ρ_k / (ρ_k + lam) ≤ C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1)) * lam ^ (-(1 / α))`,
   separating the head indices `k < ⌊(lam / C)^(-1/α)⌋` from the integrable tail `k ≥ N`.
3. **Uncorrelated noise second-moment bound (`integral_sq_dotProduct_add_le`)** and
   **filter-to-expectation reduction (`integral_euclidNormSq_tikhonov_sub_le_of_filter`)**.

## Main declarations

- `Papers.arxiv_2506_03526.SpectralDecayAssumption`
- `Papers.arxiv_2506_03526.spectralDecayAssumption_def`
- `Papers.arxiv_2506_03526.spectralFilterSum_le_rpow`
- `Papers.arxiv_2506_03526.integral_sq_dotProduct_add_le`
- `Papers.arxiv_2506_03526.integral_euclidNormSq_tikhonov_sub_le_of_filter`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 5 (`Assumption \ref{ass-1}`, lines 444–449;
  `Theorem \ref{Th-sto-1}` variance and integral steps, lines 501–535, eqs. `(501)`–`(530)`).

## Formalization Notes

- Equations `(525)`–`(529)` require `1 < α` for convergence of `∫_1^∞ (1 + lam * t^α)⁻¹ dt` and
  omit the `k = 1` summand; `spectralFilterSum_le_rpow` requires `1 < α` and bounds the head and
  tail separately. Bias sums use the full `m`-dimensional norm `euclidNormSq eps`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03526

open MeasureTheory Real Set Filter
open scoped Matrix

/-! ### 1. Polynomial spectral decay assumption -/

section SpectralDecay

/-- Polynomial decay condition on the sorted eigenvalues `ρ_0 ≥ ρ_1 ≥ ...` of `Qᵀ * Q`:
`0 < C` and `spectralEigenvalue Q k ≤ C * (k + 1) ^ (-α)` for every `k : Fin (Fintype.card n)`.
-/
def SpectralDecayAssumption {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (C α : ℝ) : Prop :=
  0 < C ∧
    ∀ k : Fin (Fintype.card n),
      spectralEigenvalue Q k ≤ C * ((k : ℕ) + 1 : ℝ) ^ (-α)

/-- Definitional unfolding of `SpectralDecayAssumption`. -/
theorem spectralDecayAssumption_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (C α : ℝ) :
    SpectralDecayAssumption Q C α ↔
      0 < C ∧
        ∀ k : Fin (Fintype.card n),
          spectralEigenvalue Q k ≤ C * ((k : ℕ) + 1 : ℝ) ^ (-α) := Iff.rfl

end SpectralDecay

/-! ### 2. Integral spectral filter bound and expectation reduction -/

section SpectralFilterBounds

private lemma rpow_neg_le_integral_sub_one {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-α) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact (Real.continuousAt_rpow_const t (-α)
      (Or.inl (lt_of_lt_of_le hk_pos ht.1).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    hcont.intervalIntegrable
  have hconst : ((k + 1 : ℕ) : ℝ) ^ (-α) =
      ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff, one_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
  exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by linarith)

private lemma sum_Ico_rpow_integral {N n : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) (α : ℝ) :
    ∑ k ∈ Finset.Ico N n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-α) =
      ∫ t in (N : ℝ)..(n : ℝ), t ^ (-α) := by
  induction n, hNn using Nat.le_induction with
  | base => simp
  | succ n hNn' ih =>
    rw [Finset.sum_Ico_succ_top hNn', ih]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume (N : ℝ) (n : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hNn')]
      intro t ht
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      exact (Real.continuousAt_rpow_const t (-α)
        (Or.inl (lt_of_lt_of_le hNpos ht.1).ne')).continuousWithinAt
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
      intro t ht
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN hNn')
      exact (Real.continuousAt_rpow_const t (-α)
        (Or.inl (lt_of_lt_of_le hn_pos ht.1).ne')).continuousWithinAt
    exact intervalIntegral.integral_add_adjacent_intervals h1 h2

private lemma sum_rpow_neg_tail_le {n N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 1 < α) :
    ∑ k ∈ (Finset.range n).filter (fun k ↦ N ≤ k), ((k + 1 : ℕ) : ℝ) ^ (-α) ≤
      ((N : ℝ) ^ (1 - α)) / (α - 1) := by
  by_cases hlt : N < n
  · have hsub : (Finset.range n).filter (fun k ↦ N ≤ k) = Finset.Ico N n := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsub]
    have hint_bound : ∀ k ∈ Finset.Ico N n,
        ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-α) :=
      fun k hk ↦ rpow_neg_le_integral_sub_one (le_trans hN (Finset.mem_Ico.mp hk).1)
        (zero_lt_one.trans hα)
    have hsum_le : ∑ k ∈ Finset.Ico N n, ((k + 1 : ℕ) : ℝ) ^ (-α) ≤
        ∑ k ∈ Finset.Ico N n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-α) :=
      Finset.sum_le_sum hint_bound
    have hsum_eq := sum_Ico_rpow_integral hN hlt.le α
    have heval : ∫ t in (N : ℝ)..(n : ℝ), t ^ (-α) =
        ((N : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / (α - 1) := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hne : -α ≠ -1 := by linarith
      have h0not : (0 : ℝ) ∉ Set.uIcc (N : ℝ) (n : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hlt.le)]
        intro hmem
        exact not_lt.mpr hmem.1 hNpos
      rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
      have h1 : -α + 1 = 1 - α := by ring
      rw [h1]
      have hsub_ne : (1 - α : ℝ) ≠ 0 := by linarith
      have hα_ne : (α - 1 : ℝ) ≠ 0 := by linarith
      field_simp [hsub_ne, hα_ne]
      ring
    have hn_nonneg : 0 ≤ (n : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hbound : ((N : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / (α - 1) ≤
        ((N : ℝ) ^ (1 - α)) / (α - 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ hn_nonneg) (by linarith)
    exact (hsum_le.trans_eq (hsum_eq.trans heval)).trans hbound
  · have hempty : (Finset.range n).filter (fun k ↦ N ≤ k) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by linarith)

/-- Spectral filter bound: under `SpectralDecayAssumption Q C α` with `1 < α`, for all
`0 < lam ≤ C`,
`∑ k, ρ_k / (ρ_k + lam) ≤ (C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))) * lam ^ (-(1 / α))`. -/
theorem spectralFilterSum_le_rpow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) {C α : ℝ} (hAssump : SpectralDecayAssumption Q C α) (hα : 1 < α)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ C) :
    ∑ k : Fin (Fintype.card n), spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤
      (C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))) * lam ^ (-(1 / α)) := by
  rcases hAssump with ⟨hC, hdecay⟩
  have ha_pos : 0 < lam / C := div_pos hlam hC
  have ha_le : lam / C ≤ 1 := (div_le_one hC).mpr hlam1
  let X : ℝ := (lam / C) ^ (-(1 / α))
  have hX_ge : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (lam / C)⁻¹ := (one_le_inv₀ ha_pos).mpr ha_le
    have hpow : X = ((lam / C)⁻¹) ^ (1 / α) := by
      dsimp only [X]
      rw [Real.rpow_neg ha_pos.le, Real.inv_rpow ha_pos.le]
    rw [hpow]
    exact Real.one_le_rpow h1 (by positivity)
  let N : ℕ := Nat.floor X
  have hN_ge : 1 ≤ N := (Nat.one_le_floor_iff X).mpr hX_ge
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hX_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hX_le2N : X ≤ 2 * (N : ℝ) := by
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge
    linarith
  have hterm : ∀ k : Fin (Fintype.card n),
      spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤
        if (k : ℕ) < N then 1 else (C / lam) * ((k : ℕ) + 1 : ℝ) ^ (-α) := by
    intro k
    have hρnn : 0 ≤ spectralEigenvalue Q k := spectralEigenvalue_nonneg Q k
    have hden_pos : 0 < spectralEigenvalue Q k + lam := by linarith
    split_ifs with hk
    · exact (div_le_one hden_pos).mpr (by linarith)
    · have hk_le : spectralEigenvalue Q k ≤ C * ((k : ℕ) + 1 : ℝ) ^ (-α) := hdecay k
      have h1 : spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤
          spectralEigenvalue Q k / lam :=
        div_le_div_of_nonneg_left hρnn hlam (by linarith)
      have h2 : spectralEigenvalue Q k / lam ≤ (C * ((k : ℕ) + 1 : ℝ) ^ (-α)) / lam :=
        div_le_div_of_nonneg_right hk_le hlam.le
      exact (h1.trans h2).trans_eq (by ring)
  have hcard_range : ∑ k : Fin (Fintype.card n),
        (if (k : ℕ) < N then (1 : ℝ) else (C / lam) * ((k : ℕ) + 1 : ℝ) ^ (-α)) =
      ∑ k ∈ Finset.range (Fintype.card n),
        if k < N then (1 : ℝ) else (C / lam) * ((k + 1 : ℕ) : ℝ) ^ (-α) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ if k < N then (1 : ℝ) else (C / lam) * ((k + 1 : ℕ) : ℝ) ^ (-α))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hsplit_sum :
      (∑ k ∈ Finset.range (Fintype.card n),
        if k < N then (1 : ℝ) else (C / lam) * ((k + 1 : ℕ) : ℝ) ^ (-α)) ≤
      (N : ℝ) + (C / lam) * (((N : ℝ) ^ (1 - α)) / (α - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Fintype.card n)) (fun k ↦ k < N)]
    refine add_le_add ?_ ?_
    · have hleft_eq : (∑ k ∈ (Finset.range (Fintype.card n)).filter (fun k ↦ k < N),
          if k < N then (1 : ℝ) else (C / lam) * ((k + 1 : ℕ) : ℝ) ^ (-α)) =
          ∑ _ ∈ (Finset.range (Fintype.card n)).filter (fun k ↦ k < N), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter] at hk
        simp [hk.2]
      rw [hleft_eq]
      have hsub : (Finset.range (Fintype.card n)).filter (fun k ↦ k < N) ⊆ Finset.range N := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact hk.2
      have hcard : ((Finset.range (Fintype.card n)).filter (fun k ↦ k < N)).card ≤ N := by
        simpa using Finset.card_le_card hsub
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    · have hright_eq : (∑ k ∈ (Finset.range (Fintype.card n)).filter (fun k ↦ ¬ k < N),
          if k < N then (1 : ℝ) else (C / lam) * ((k + 1 : ℕ) : ℝ) ^ (-α)) =
          ∑ k ∈ (Finset.range (Fintype.card n)).filter (fun k ↦ N ≤ k),
            (C / lam) * ((k + 1 : ℕ) : ℝ) ^ (-α) := by
        have hfilt : (Finset.range (Fintype.card n)).filter (fun k ↦ ¬ k < N) =
            (Finset.range (Fintype.card n)).filter (fun k ↦ N ≤ k) := by
          ext k; simp only [Finset.mem_filter, not_lt]
        rw [hfilt]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter] at hk
        simp [not_lt.mpr hk.2]
      rw [hright_eq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_neg_tail_le hN_ge hα) (div_nonneg hC.le hlam.le)
  have hX_pow : X = C ^ (1 / α) * lam ^ (-(1 / α)) := by
    dsimp only [X]
    rw [div_eq_mul_inv, Real.mul_rpow hlam.le (inv_nonneg.mpr hC.le),
      Real.inv_rpow hC.le, ← Real.rpow_neg hC.le, neg_neg, mul_comm]
  have hN_pow : (N : ℝ) ^ (1 - α) ≤ (X / 2) ^ (1 - α) := by
    have hX2_pos : 0 < X / 2 := by positivity
    have hle : X / 2 ≤ (N : ℝ) := by linarith
    exact Real.rpow_le_rpow_of_nonpos hX2_pos hle (by linarith)
  have htail_val : (C / lam) * ((X / 2) ^ (1 - α) / (α - 1)) =
      C ^ (1 / α) * (2 ^ (α - 1) / (α - 1)) * lam ^ (-(1 / α)) := by
    have h2_pow : (X / 2) ^ (1 - α) = 2 ^ (α - 1) * X ^ (1 - α) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      have hexp : -(1 - α) = α - 1 := by ring
      rw [hexp, mul_comm]
    have hX_1a : X ^ (1 - α) = (lam / C) ^ (1 - 1 / α) := by
      dsimp only [X]
      rw [← Real.rpow_mul ha_pos.le]
      have hexp : -(1 / α) * (1 - α) = 1 - 1 / α := by
        have hα0 : α ≠ 0 := by linarith
        field_simp
        ring
      rw [hexp]
    have hprod : (C / lam) * X ^ (1 - α) = C ^ (1 / α) * lam ^ (-(1 / α)) := by
      rw [hX_1a, div_eq_mul_inv, div_eq_mul_inv, Real.mul_rpow hlam.le (inv_nonneg.mpr hC.le),
        Real.inv_rpow hC.le]
      have hlam_eq : lam⁻¹ * lam ^ (1 - 1 / α) = lam ^ (-(1 / α)) := by
        rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
        congr 1; ring
      have hC_eq : C * (C ^ (1 - 1 / α))⁻¹ = C ^ (1 / α) := by
        rw [← Real.rpow_neg hC.le]
        conv_lhs => enter [1]; rw [← Real.rpow_one C]
        rw [← Real.rpow_add hC]
        congr 1; ring
      calc (C * lam⁻¹) * (lam ^ (1 - 1 / α) * (C ^ (1 - 1 / α))⁻¹)
          = (C * (C ^ (1 - 1 / α))⁻¹) * (lam⁻¹ * lam ^ (1 - 1 / α)) := by ring
        _ = C ^ (1 / α) * lam ^ (-(1 / α)) := by rw [hC_eq, hlam_eq]
    rw [h2_pow]
    calc (C / lam) * (2 ^ (α - 1) * X ^ (1 - α) / (α - 1))
        = ((C / lam) * X ^ (1 - α)) * (2 ^ (α - 1) / (α - 1)) := by ring
      _ = (C ^ (1 / α) * lam ^ (-(1 / α))) * (2 ^ (α - 1) / (α - 1)) := by rw [hprod]
      _ = C ^ (1 / α) * (2 ^ (α - 1) / (α - 1)) * lam ^ (-(1 / α)) := by ring
  have hcombine : (N : ℝ) + (C / lam) * (((N : ℝ) ^ (1 - α)) / (α - 1)) ≤
      (C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))) * lam ^ (-(1 / α)) := by
    have h1 : (N : ℝ) + (C / lam) * (((N : ℝ) ^ (1 - α)) / (α - 1)) ≤
        X + (C / lam) * ((X / 2) ^ (1 - α) / (α - 1)) := by
      gcongr
    refine h1.trans ?_
    rw [htail_val, hX_pow]
    have heq : C ^ (1 / α) * lam ^ (-(1 / α)) +
        C ^ (1 / α) * (2 ^ (α - 1) / (α - 1)) * lam ^ (-(1 / α)) =
        C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1)) * lam ^ (-(1 / α)) := by ring
    exact heq.le
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans
    (hcard_range.trans_le (hsplit_sum.trans hcombine))

/-- Second-moment bound for the linear projection `((eps + noise) ⬝ᵥ ψ)` onto any deterministic
vector `ψ : m → ℝ` with `euclidNormSq ψ ≤ 1` when `noise : Ω → m → ℝ` has zero-mean,
uncorrelated coordinates with variance bounded by `σSq`. -/
theorem integral_sq_dotProduct_add_le {Ω m : Type*} [Fintype m] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (eps : m → ℝ) (noise : Ω → m → ℝ) (σSq : ℝ)
    (hσ : 0 ≤ σSq)
    (hmem : ∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    (huncorr : ∀ i j : m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0)
    (ψ : m → ℝ) (hψ : euclidNormSq ψ ≤ 1) :
    ∫ ω, ((eps + noise ω) ⬝ᵥ ψ) ^ 2 ∂μ ≤ 2 * σSq + 2 * euclidNormSq eps := by
  have hsq_le : ∀ ω, ((eps + noise ω) ⬝ᵥ ψ) ^ 2 ≤
      2 * (noise ω ⬝ᵥ ψ) ^ 2 + 2 * (eps ⬝ᵥ ψ) ^ 2 := by
    intro ω
    have hsplit : (eps + noise ω) ⬝ᵥ ψ = noise ω ⬝ᵥ ψ + eps ⬝ᵥ ψ := by
      rw [add_dotProduct, add_comm]
    rw [hsplit]
    nlinarith [sq_nonneg (noise ω ⬝ᵥ ψ - eps ⬝ᵥ ψ)]
  have hint_noise_sq : ∀ i j : m, Integrable (fun ω ↦ noise ω i * noise ω j) μ := fun i j ↦
    (hmem i).integrable_mul (hmem j)
  have hint_dot_sq : Integrable (fun ω ↦ (noise ω ⬝ᵥ ψ) ^ 2) μ := by
    have hsum : (fun ω ↦ (noise ω ⬝ᵥ ψ) ^ 2) =
        fun ω ↦ ∑ i : m, ∑ j : m, (ψ i * ψ j) * (noise ω i * noise ω j) := by
      ext ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_noise_sq i j).const_mul (ψ i * ψ j)
  have hint_lhs : Integrable (fun ω ↦ ((eps + noise ω) ⬝ᵥ ψ) ^ 2) μ := by
    have hsum : (fun ω ↦ ((eps + noise ω) ⬝ᵥ ψ) ^ 2) =
        fun ω ↦ (noise ω ⬝ᵥ ψ) ^ 2 + 2 * (eps ⬝ᵥ ψ) * (noise ω ⬝ᵥ ψ) + (eps ⬝ᵥ ψ) ^ 2 := by
      ext ω
      rw [add_dotProduct]
      ring
    rw [hsum]
    have hint_dot : Integrable (fun ω ↦ noise ω ⬝ᵥ ψ) μ := by
      simp only [dotProduct]
      exact integrable_finsetSum _ fun i _ ↦ ((hmem i).integrable one_le_two).mul_const (ψ i)
    exact (hint_dot_sq.add (hint_dot.const_mul _)).add (integrable_const _)
  have hint_rhs : Integrable (fun ω ↦ 2 * (noise ω ⬝ᵥ ψ) ^ 2 + 2 * (eps ⬝ᵥ ψ) ^ 2) μ :=
    (hint_dot_sq.const_mul 2).add (integrable_const _)
  have hmono : ∫ ω, ((eps + noise ω) ⬝ᵥ ψ) ^ 2 ∂μ ≤
      ∫ ω, (2 * (noise ω ⬝ᵥ ψ) ^ 2 + 2 * (eps ⬝ᵥ ψ) ^ 2) ∂μ :=
    integral_mono hint_lhs hint_rhs hsq_le
  have hrhs_eq : ∫ ω, (2 * (noise ω ⬝ᵥ ψ) ^ 2 + 2 * (eps ⬝ᵥ ψ) ^ 2) ∂μ =
      2 * (∫ ω, (noise ω ⬝ᵥ ψ) ^ 2 ∂μ) + 2 * (eps ⬝ᵥ ψ) ^ 2 := by
    rw [integral_add (hint_dot_sq.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hnoise_exp : ∫ ω, (noise ω ⬝ᵥ ψ) ^ 2 ∂μ ≤ σSq := by
    have hsum : (fun ω ↦ (noise ω ⬝ᵥ ψ) ^ 2) =
        fun ω ↦ ∑ i : m, ∑ j : m, (ψ i * ψ j) * (noise ω i * noise ω j) := by
      ext ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_noise_sq i j).const_mul (ψ i * ψ j)]
    have hrow : ∀ i : m,
        (∫ ω, ∑ j : m, (ψ i * ψ j) * (noise ω i * noise ω j) ∂μ) =
          (ψ i) ^ 2 * ∫ ω, (noise ω i) ^ 2 ∂μ := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦ (hint_noise_sq i j).const_mul (ψ i * ψ j)]
      rw [Finset.sum_eq_single i]
      · rw [integral_const_mul]
        have hsq_eq : (fun ω ↦ noise ω i * noise ω i) = fun ω ↦ (noise ω i) ^ 2 := by
          ext ω; ring
        rw [hsq_eq]
        ring
      · intro j _ hji
        rw [integral_const_mul, huncorr i j hji.symm, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    simp_rw [hrow]
    calc ∑ i : m, (ψ i) ^ 2 * ∫ ω, (noise ω i) ^ 2 ∂μ
        ≤ ∑ i : m, (ψ i) ^ 2 * σSq :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)
      _ = euclidNormSq ψ * σSq := by rw [← Finset.sum_mul, euclidNormSq_def]
      _ ≤ 1 * σSq := mul_le_mul_of_nonneg_right hψ hσ
      _ = σSq := one_mul _
  have heps_cs : (eps ⬝ᵥ ψ) ^ 2 ≤ euclidNormSq eps := by
    have hcs : (eps ⬝ᵥ ψ) ^ 2 ≤ euclidNormSq eps * euclidNormSq ψ := by
      simpa [euclidNormSq_def, dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m) eps ψ
    exact hcs.trans (by nlinarith [euclidNormSq_nonneg eps])
  linarith

private lemma integrable_euclidNormSq_tikhonov_sub {Ω m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Matrix m n ℝ) (pBar : n → ℝ) (eps : m → ℝ) (noise : Ω → m → ℝ) (lam : ℝ)
    (hmem : ∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ) :
    Integrable (fun ω ↦
      euclidNormSq (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar))) μ := by
  let M : Matrix m m ℝ := Q * (Qᵀ * Q + lam • (1 : Matrix n n ℝ))⁻¹ * Qᵀ
  have hdiff : ∀ ω, Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar) =
      (M *ᵥ (Q *ᵥ pBar + eps) - Q *ᵥ pBar) + M *ᵥ noise ω := by
    intro ω
    simp only [tikhonovTransformedSol_def]
    calc Q *ᵥ ((Qᵀ * Q + lam • (1 : Matrix n n ℝ))⁻¹ *ᵥ
            (Qᵀ *ᵥ (Q *ᵥ pBar + eps + noise ω)) - pBar)
        = M *ᵥ (Q *ᵥ pBar + eps + noise ω) - Q *ᵥ pBar := by
            simp only [M, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (M *ᵥ (Q *ᵥ pBar + eps) - Q *ᵥ pBar) + M *ᵥ noise ω := by
            rw [Matrix.mulVec_add]; abel
  have hcoord : ∀ i : m, MemLp (fun ω ↦
      (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) i) 2 μ := by
    intro i
    have heq : (fun ω ↦
          (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) i) =
        fun ω ↦ (M *ᵥ (Q *ᵥ pBar + eps) - Q *ᵥ pBar) i + ∑ j : m, M i j * noise ω j := by
      ext ω
      rw [hdiff ω, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine (memLp_const _).add ?_
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul (M i j)
  simp only [euclidNormSq_def]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have h := (hcoord i).integrable_mul (hcoord i)
  rwa [show (fun ω ↦
      ((Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) i) ^ 2) =
      (fun ω ↦ (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) i) *
      (fun ω ↦ (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) i) by
    ext ω; simp [sq]]

/-- General filter-to-expectation reduction: any upper bound `B` on the spectral filter sum
`∑ k, ρ_k / (ρ_k + lam)` yields the expected Tikhonov squared prediction-error bound
`2 * lam * ‖pBar‖₂² + 4 * B * (σSq + ‖eps‖₂²)`. -/
theorem integral_euclidNormSq_tikhonov_sub_le_of_filter {Ω m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Matrix m n ℝ) (pBar : n → ℝ) (eps : m → ℝ) (noise : Ω → m → ℝ) (σSq : ℝ)
    (hσ : 0 ≤ σSq) (hmem : ∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    (huncorr : ∀ i j : m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0)
    {lam B : ℝ} (hlam : 0 < lam)
    (hfilter : ∑ k : Fin (Fintype.card n),
      spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤ B) :
    ∫ ω, euclidNormSq
        (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ ≤
      2 * lam * euclidNormSq pBar + 4 * B * (σSq + euclidNormSq eps) := by
  have hint_lhs : Integrable (fun ω ↦
      euclidNormSq (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar))) μ :=
    integrable_euclidNormSq_tikhonov_sub Q pBar eps noise lam hmem
  have hint_term : ∀ k : Fin (Fintype.card n),
      Integrable (fun ω ↦ ((eps + noise ω) ⬝ᵥ spectralImageUnitVec Q k) ^ 2) μ := by
    intro k
    set ψ := spectralImageUnitVec Q k
    have hdot_mem : MemLp (fun ω ↦ (eps + noise ω) ⬝ᵥ ψ) 2 μ := by
      have heq : (fun ω ↦ (eps + noise ω) ⬝ᵥ ψ) =
          fun ω ↦ eps ⬝ᵥ ψ + ∑ i : m, ψ i * noise ω i := by
        ext ω; rw [add_dotProduct]; congr 1; simp [dotProduct, mul_comm]
      rw [heq]
      exact (memLp_const _).add (memLp_finsetSum Finset.univ fun i _ ↦ (hmem i).const_mul _)
    have hmul := hdot_mem.integrable_mul hdot_mem
    rwa [show (fun ω ↦ ((eps + noise ω) ⬝ᵥ ψ) ^ 2) =
      (fun ω ↦ (eps + noise ω) ⬝ᵥ ψ) * (fun ω ↦ (eps + noise ω) ⬝ᵥ ψ) by ext ω; simp [sq]]
  have hint_rhs : Integrable (fun ω ↦
      2 * lam * euclidNormSq pBar +
        2 * ∑ k : Fin (Fintype.card n),
          (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            ((eps + noise ω) ⬝ᵥ spectralImageUnitVec Q k) ^ 2) μ :=
    (integrable_const _).add ((integrable_finsetSum _ fun k _ ↦
      (hint_term k).const_mul _).const_mul 2)
  have hmono : ∫ ω,
      euclidNormSq (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ ≤
      ∫ ω, (2 * lam * euclidNormSq pBar +
        2 * ∑ k : Fin (Fintype.card n),
          (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            ((eps + noise ω) ⬝ᵥ spectralImageUnitVec Q k) ^ 2) ∂μ :=
    integral_mono hint_lhs hint_rhs fun ω ↦
      euclidNormSq_tikhonovTransformed_sub_le Q pBar eps (noise ω) hlam
  have hrhs_eq : ∫ ω, (2 * lam * euclidNormSq pBar +
        2 * ∑ k : Fin (Fintype.card n),
          (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            ((eps + noise ω) ⬝ᵥ spectralImageUnitVec Q k) ^ 2) ∂μ =
      2 * lam * euclidNormSq pBar +
        2 * ∑ k : Fin (Fintype.card n),
          (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            ∫ ω, ((eps + noise ω) ⬝ᵥ spectralImageUnitVec Q k) ^ 2 ∂μ := by
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k _ ↦
      (hint_term k).const_mul _).const_mul 2), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_finsetSum _ fun k _ ↦ (hint_term k).const_mul _]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hsum_le : ∑ k : Fin (Fintype.card n),
        (spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
          ∫ ω, ((eps + noise ω) ⬝ᵥ spectralImageUnitVec Q k) ^ 2 ∂μ ≤
      (∑ k : Fin (Fintype.card n), spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
        (2 * σSq + 2 * euclidNormSq eps) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (integral_sq_dotProduct_add_le eps noise σSq hσ hmem hvar huncorr
        (spectralImageUnitVec Q k) (euclidNormSq_spectralImageUnitVec_le_one Q k))
      (div_nonneg (spectralEigenvalue_nonneg Q k) (by linarith [spectralEigenvalue_nonneg Q k]))
  have hfinal_sum :
      2 * (∑ k : Fin (Fintype.card n),
          spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
          (2 * σSq + 2 * euclidNormSq eps) ≤ 4 * B * (σSq + euclidNormSq eps) := by
    have hnn : 0 ≤ 2 * σSq + 2 * euclidNormSq eps := by
      have := euclidNormSq_nonneg eps; linarith
    have h1 := mul_le_mul_of_nonneg_right hfilter hnn
    calc 2 * (∑ k : Fin (Fintype.card n),
            spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            (2 * σSq + 2 * euclidNormSq eps)
        = 2 * ((∑ k : Fin (Fintype.card n),
              spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)) *
            (2 * σSq + 2 * euclidNormSq eps)) := by ring
      _ ≤ 2 * (B * (2 * σSq + 2 * euclidNormSq eps)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * B * (σSq + euclidNormSq eps) := by ring
  linarith [hmono, hrhs_eq, hsum_le, hfinal_sum]

end SpectralFilterBounds

end Papers.arxiv_2506_03526
