module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.ProductCLT

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Asymptotic Normality of `ΔGJS_n` (Theorem D.14)

Formalization of the repaired Theorem D.14 (`thm:asymptotic-normality`) establishing asymptotic
normality of both the normalized statistic `deltaGJS` and the unnormalized statistic
`deltaGJSUnnorm` under `H₀` and `H₁` for `arXiv:2510.07500v1` under standard Lean axioms.

## Main declarations

* `deltaGJS_asymptotic_normality_H0`: asymptotic normality of `deltaGJS` under `H₀` (`M_T = M_P`).
* `deltaGJS_asymptotic_normality_H1`: asymptotic normality of `deltaGJS` under `H₁` (`M_T = M_Q`).
* `deltaGJSUnnorm_asymptotic_normality_H0`: unnormalized `H₀` asymptotic normality.
* `deltaGJSUnnorm_asymptotic_normality_H1`: unnormalized `H₁` asymptotic normality.

## Source correspondence

* `example_paper.tex`: Appendix D.3.3, Theorem D.14
  (`\label{thm:asymptotic-normality}`, L1867–2062).
* Companion errata counterexamples and joint intended-domain witness live in
  `Papers/arxiv-2510.07500/DecisionAsymptoticsErrata.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### Repaired Asymptotic Normality under `H₀`, `H₁`, and Unnormalized Forms -/

section RepairedTheoremC13

private lemma markovGJS_diff_rem_le {k N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ} {π₁ π₂ : Fin k → ℝ} {α δ v : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 0 < v)
    (hπ₁ : IsProbDist π₁) (hπ₁_pos : ∀ s, 0 < π₁ s)
    (hπ₂ : IsProbDist π₂) (hπ₂_pos : ∀ s, 0 < π₂ s)
    (hM₁_ge : ∀ s a, 2 * δ ≤ M₁ s a) (hM₂_ge : ∀ s a, 2 * δ ≤ M₂ s a)
    (hN_leδ : Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) ≤ δ)
    (hn_leδ : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ δ)
    (p₁ p₂ p_T : ℕ → Fin k)
    (htyp1 : (fun i : Fin (N + 1) ↦ p₁ i.1) ∈ typicalTransitionSet M₁)
    (htyp2 : (fun i : Fin (N + 1) ↦ p₂ i.1) ∈ typicalTransitionSet M₂)
    (htypT : (fun i : Fin (n + 1) ↦ p_T i.1) ∈ typicalTransitionSet M₂)
    (hfreq1 : ∀ s, |empStateFreq (fun i : Fin (N + 1) ↦ p₁ i.1) s - π₁ s| ≤
      π₁ s * Real.sqrt (Real.log (N : ℝ) / (N : ℝ)))
    (hfreqT : ∀ s, |empStateFreq (fun i : Fin (n + 1) ↦ p_T i.1) s - π₂ s| ≤
      π₂ s * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    let ι₁ : Fin k → Fin k → ℝ :=
      fun s a ↦ gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a
    let ι₂ : Fin k → Fin k → ℝ :=
      fun s a ↦ gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a
    let ι₂w : Fin k → Fin k → ℝ := fun s a ↦ (π₁ s / π₂ s) * ι₂ s a
    let W_val := Real.sqrt (n : ℝ) *
      ((markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p₁ i.1))
          (empTransitionMatrix (fun i : Fin (n + 1) ↦ p_T i.1)) ((N : ℝ) / (n : ℝ)) π₁ -
        markovGJS M₁ M₂ α π₁) -
        markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p₂ i.1))
          (empTransitionMatrix (fun i : Fin (n + 1) ↦ p_T i.1)) ((N : ℝ) / (n : ℝ)) π₂) /
      Real.sqrt v
    let lin_val := ((α / (1 + α)) * Real.sqrt ((n : ℝ) / (N : ℝ)) / Real.sqrt v) *
        ((1 / Real.sqrt (N : ℝ)) * ∑ t ∈ Finset.range N,
          (ι₁ (p₁ t) (p₁ (t + 1)) - ∑ a' : Fin k, M₁ (p₁ t) a' * ι₁ (p₁ t) a')) +
      ((1 / (1 + α)) / Real.sqrt v) *
        ((1 / Real.sqrt (n : ℝ)) * ∑ t ∈ Finset.range n,
          (ι₂w (p_T t) (p_T (t + 1)) - ∑ a' : Fin k, M₂ (p_T t) a' * ι₂w (p_T t) a'))
    |W_val - lin_val| ≤
      ((k : ℝ) * (3 * |Real.log δ| + 1 / δ) * (Real.sqrt (n : ℝ) * |(N : ℝ) / (n : ℝ) - α|) +
        (2 * ((k : ℝ) / δ)) *
          (Real.sqrt (n : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) +
            Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
        ((∑ s : Fin k, ∑ a : Fin k, π₁ s * |ι₁ s a|) *
            (Real.sqrt (n : ℝ) * (Real.log (N : ℝ) / (N : ℝ))) +
          (∑ s : Fin k, ∑ a : Fin k, π₁ s * |ι₂ s a|) *
            (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))) / Real.sqrt v := by
  intro ι₁ ι₂ ι₂w W_val lin_val
  have hN_pos : 0 < N := by omega
  have hn_pos : 0 < n := by omega
  let a₁ : Fin (N + 1) → Fin k := fun i ↦ p₁ i.1
  let a₂ : Fin (N + 1) → Fin k := fun i ↦ p₂ i.1
  let a_T : Fin (n + 1) → Fin k := fun i ↦ p_T i.1
  let α_m : ℝ := (N : ℝ) / (n : ℝ)
  have h1α_pos : 0 < 1 + α := by linarith
  have hα_m_pos : 0 < α_m := div_pos (Nat.cast_pos.mpr hN_pos) (Nat.cast_pos.mpr hn_pos)
  have hhat_bd {K : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {p : ℕ → Fin k}
      (hge : ∀ s a, 2 * δ ≤ M s a) (hK : Real.sqrt (Real.log (K : ℝ) / (K : ℝ)) ≤ δ)
      (htyp : (fun i : Fin (K + 1) ↦ p i.1) ∈ typicalTransitionSet M) (s a : Fin k) :
      δ ≤ empTransitionMatrix (fun i : Fin (K + 1) ↦ p i.1) s a ∧
        empTransitionMatrix (fun i : Fin (K + 1) ↦ p i.1) s a ≤ 1 :=
    ⟨by linarith [(abs_le.mp ((mem_typicalTransitionSet_iff M _).mp htyp s a)).1, hge s a, hK],
      empTransitionMatrix_le_one _ s a⟩
  have hlip := markovGJS_abs_sub_alpha_le hδ hδ1 hα_m_pos.le hα.le hπ₁
    (hhat_bd hM₁_ge hN_leδ htyp1) (hhat_bd hM₂_ge hn_leδ htypT)
  have hquad1 := markovGJS_typical_quad_le hN hn hα hδ hπ₁ (fun s a ↦ by linarith [hM₁_ge s a])
    (fun s a ↦ by linarith [hM₂_ge s a]) htyp1 htypT
    (fun s a ↦ (hhat_bd hM₁_ge hN_leδ htyp1 s a).1)
    (fun s a ↦ (hhat_bd hM₂_ge hn_leδ htypT s a).1)
  have hquad2 := markovGJS_typical_quad_le hN hn hα_m_pos hδ hπ₂
    (fun s a ↦ by linarith [hM₂_ge s a]) (fun s a ↦ by linarith [hM₂_ge s a]) htyp2 htypT
    (fun s a ↦ (hhat_bd hM₂_ge hN_leδ htyp2 s a).1)
    (fun s a ↦ (hhat_bd hM₂_ge hn_leδ htypT s a).1)
  have htay2_zero :
      ∑ s : Fin k, π₂ s *
        ((α_m / (1 + α_m)) * ∑ a : Fin k, (empTransitionMatrix a₂ s a - M₂ s a) *
            gjsInfoDensityLeft (fun b ↦ M₂ s b) (fun b ↦ M₂ s b) α_m a +
          (1 / (1 + α_m)) * ∑ a : Fin k, (empTransitionMatrix a_T s a - M₂ s a) *
            gjsInfoDensityRight (fun b ↦ M₂ s b) (fun b ↦ M₂ s b) α_m a) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      have h0 (a : Fin k) : gjsInfoDensityLeft (fun b ↦ M₂ s b) (fun b ↦ M₂ s b) α_m a = 0 :=
        gjsInfoDensityLeft_self (by linarith) (by linarith [hM₂_ge s a])
      have h0' (a : Fin k) : gjsInfoDensityRight (fun b ↦ M₂ s b) (fun b ↦ M₂ s b) α_m a = 0 :=
        gjsInfoDensityRight_self (by linarith) (by linarith [hM₂_ge s a])
      simp only [h0, h0', mul_zero, Finset.sum_const_zero, add_zero]
  rw [show markovGJS M₂ M₂ α_m π₂ = 0 by simp [markovGJS_def], htay2_zero, sub_zero, sub_zero]
    at hquad2
  have hlin1 := sum_weighted_row_sub_eq_edge_sum hN_pos M₁ (fun s ↦ (hπ₁_pos s).ne') ι₁ p₁
    (w := π₁)
  have hlin2 := sum_weighted_row_sub_eq_edge_sum hn_pos M₂ (fun s ↦ (hπ₂_pos s).ne') ι₂ p_T
    (w := π₁)
  have herr1_bd := empStateFreq_row_sub_le hN hπ₁_pos hπ₁.nonneg htyp1 hfreq1 ι₁
  have herr2_bd := empStateFreq_row_sub_le hn hπ₂_pos hπ₁.nonneg htypT hfreqT ι₂
  have hN_p : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_p : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlin_id : lin_val = Real.sqrt (n : ℝ) *
      ((α / (1 + α)) * ((1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
          ((π₁ (p₁ t) / π₁ (p₁ t)) * ι₁ (p₁ t) (p₁ (t + 1)) -
            ∑ b : Fin k, M₁ (p₁ t) b * ((π₁ (p₁ t) / π₁ (p₁ t)) * ι₁ (p₁ t) b))) +
        (1 / (1 + α)) * ((1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          (ι₂w (p_T t) (p_T (t + 1)) - ∑ b : Fin k, M₂ (p_T t) b * ι₂w (p_T t) b))) /
      Real.sqrt v := by
    have hdiv1 (t : ℕ) : π₁ (p₁ t) / π₁ (p₁ t) = 1 := div_self (hπ₁_pos _).ne'
    simp only [lin_val, hdiv1, one_mul]; rw [Real.sqrt_div hn_p.le]
    field_simp [(Real.sqrt_pos.mpr hv).ne', (Real.sqrt_pos.mpr hN_p).ne',
      (Real.sqrt_pos.mpr hn_p).ne']
    rw [Real.sq_sqrt hN_p.le, Real.sq_sqrt hn_p.le]; ring
  set S₁ := ∑ s : Fin k, π₁ s * ∑ b : Fin k, (empTransitionMatrix a₁ s b - M₁ s b) * ι₁ s b
  set S₂ := ∑ s : Fin k, π₁ s * ∑ b : Fin k, (empTransitionMatrix a_T s b - M₂ s b) * ι₂ s b
  set E₁ := ∑ s : Fin k, (π₁ s / π₁ s) * (π₁ s - empStateFreq a₁ s) *
    ∑ b : Fin k, (empTransitionMatrix a₁ s b - M₁ s b) * ι₁ s b
  set E₂ := ∑ s : Fin k, (π₁ s / π₂ s) * (π₂ s - empStateFreq a_T s) *
    ∑ b : Fin k, (empTransitionMatrix a_T s b - M₂ s b) * ι₂ s b
  have hlin1_sub : (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
      ((π₁ (p₁ t) / π₁ (p₁ t)) * ι₁ (p₁ t) (p₁ (t + 1)) -
        ∑ b : Fin k, M₁ (p₁ t) b * ((π₁ (p₁ t) / π₁ (p₁ t)) * ι₁ (p₁ t) b)) = S₁ - E₁ := by
    dsimp only [S₁, E₁]; dsimp only at hlin1; rw [hlin1]; ring
  have hlin2_sub : (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
      ((π₁ (p_T t) / π₂ (p_T t)) * ι₂ (p_T t) (p_T (t + 1)) -
        ∑ b : Fin k, M₂ (p_T t) b * ((π₁ (p_T t) / π₂ (p_T t)) * ι₂ (p_T t) b)) = S₂ - E₂ := by
    dsimp only [S₂, E₂]; dsimp only at hlin2; rw [hlin2]; ring
  have hnum_eq : W_val - lin_val =
      (Real.sqrt (n : ℝ) *
        ((markovGJS (empTransitionMatrix a₁) (empTransitionMatrix a_T) α_m π₁ -
            markovGJS (empTransitionMatrix a₁) (empTransitionMatrix a_T) α π₁) +
          (markovGJS (empTransitionMatrix a₁) (empTransitionMatrix a_T) α π₁ -
            markovGJS M₁ M₂ α π₁ - ((α / (1 + α)) * S₁ + (1 / (1 + α)) * S₂)) +
          ((α / (1 + α)) * E₁ + (1 / (1 + α)) * E₂) -
          markovGJS (empTransitionMatrix a₂) (empTransitionMatrix a_T) α_m π₂)) / Real.sqrt v := by
    dsimp only [W_val]; rw [hlin_id]; dsimp only [ι₂w]; rw [hlin1_sub, hlin2_sub]; ring
  have hlin_err : |(α / (1 + α)) * E₁ + (1 / (1 + α)) * E₂| ≤
      (∑ s : Fin k, ∑ a : Fin k, π₁ s * |ι₁ s a|) * (Real.log (N : ℝ) / (N : ℝ)) +
        (∑ s : Fin k, ∑ a : Fin k, π₁ s * |ι₂ s a|) * (Real.log (n : ℝ) / (n : ℝ)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (div_nonneg hα.le h1α_pos.le)]
      exact (mul_le_mul ((div_le_one h1α_pos).mpr (by linarith)) herr1_bd (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one h1α_pos.le)]
      exact (mul_le_mul ((div_le_one h1α_pos).mpr (by linarith)) herr2_bd (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  have hquad1' : |markovGJS (empTransitionMatrix a₁) (empTransitionMatrix a_T) α π₁ -
      markovGJS M₁ M₂ α π₁ - ((α / (1 + α)) * S₁ + (1 / (1 + α)) * S₂)| ≤
      ((k : ℝ) / δ) * (Real.log (N : ℝ) / (N : ℝ) + Real.log (n : ℝ) / (n : ℝ)) := by
    simpa only [S₁, S₂, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib, mul_left_comm] using
      hquad1
  have htri := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hlip hquad1'))
      hlin_err)) hquad2)
  rw [hnum_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr hv)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq_div : Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) =
      Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    rw [← mul_div_assoc, div_eq_div_iff hn_p.ne' (Real.sqrt_pos.mpr hn_p).ne']
    calc Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ)
        = Real.log (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = Real.log (n : ℝ) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_p.le]
  refine (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_eq ?_
  dsimp only [α_m]; rw [← hsq_div]; ring

private lemma markovGJS_diff_asymptotic_normality {k : ℕ}
    {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ} {π₁ π₂ φ₁ φ₂ φ_T : Fin k → ℝ}
    (hM₁ : IsStochasticMatrix M₁) (hM₁_pos : ∀ s a : Fin k, 0 < M₁ s a)
    (hM₂ : IsStochasticMatrix M₂) (hM₂_pos : ∀ s a : Fin k, 0 < M₂ s a)
    (hne : M₁ ≠ M₂) (hπ₁ : IsProbDist π₁) (hstat₁ : IsStationaryMeasure M₁ π₁)
    (hπ₂ : IsProbDist π₂) (hstat₂ : IsStationaryMeasure M₂ π₂)
    (hφ₁ : IsProbDist φ₁) (hφ₂ : IsProbDist φ₂) (hφ_T : IsProbDist φ_T)
    {α : ℝ} (hα : 0 < α) {N n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN_pos : ∀ m, 0 < N m) (hn_pos : ∀ m, 0 < n m)
    (hα_lim : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let σ₁_sq := edgeMartingaleVar M₁ π₁
      (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a)
    let σ₂_sq := edgeMartingaleVar M₂ π₂
      (fun s a ↦ (π₁ s / π₂ s) * gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a)
    let v := (α / (1 + α) ^ 2) * σ₁_sq + (1 / (1 + α) ^ 2) * σ₂_sq
    let P_joint := (markovPathLaw hφ₁ hM₁).prod
      ((markovPathLaw hφ₂ hM₂).prod (markovPathLaw hφ_T hM₂))
    TendstoInDistribution
      (fun m (p : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) ↦
        Real.sqrt (n m : ℝ) *
          ((markovGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
              (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
              ((N m : ℝ) / (n m : ℝ)) π₁ -
            markovGJS M₁ M₂ α π₁) -
            markovGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
              (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
              ((N m : ℝ) / (n m : ℝ)) π₂) / Real.sqrt v)
      atTop Z (fun _ ↦ P_joint) P' := by
  intro σ₁_sq σ₂_sq v P_joint
  have hπ₁_pos : ∀ s, 0 < π₁ s := stationary_pos_of_pos hM₁_pos hπ₁ hstat₁
  have hπ₂_pos : ∀ s, 0 < π₂ s := stationary_pos_of_pos hM₂_pos hπ₂ hstat₂
  have hσ₁_pos : 0 < σ₁_sq :=
    edgeMartingaleVar_pos_gjsInfoDensityLeft hα hM₁ hM₂ hM₁_pos hM₂_pos hne hπ₁ hπ₁_pos
  have hσ₂_pos : 0 < σ₂_sq :=
    edgeMartingaleVar_pos_gjsInfoDensityRight hα hM₁ hM₂ hM₁_pos hM₂_pos hne hπ₂ hπ₂_pos
      fun s ↦ div_pos (hπ₁_pos s) (hπ₂_pos s)
  have h1α_pos : 0 < 1 + α := by linarith
  have hv_pos : 0 < v := add_pos (mul_pos (div_pos hα (sq_pos_of_pos h1α_pos)) hσ₁_pos)
    (mul_pos (div_pos zero_lt_one (sq_pos_of_pos h1α_pos)) hσ₂_pos)
  obtain ⟨hratio, hN_top, hlogN_sqrt, hlogn_sqrt, hlogN_div, hlogn_div⟩ :=
    tendsto_sqrt_mul_log_div_zero hα hn hN_pos hn_pos hα_lim
  let P₁ := markovPathLaw hφ₁ hM₁; let P₂ := markovPathLaw hφ₂ hM₂
  let P_T := markovPathLaw hφ_T hM₂
  let ι₁ : Fin k → Fin k → ℝ :=
    fun s a ↦ gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a
  let ι₂ : Fin k → Fin k → ℝ :=
    fun s a ↦ gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a
  let ι₂w : Fin k → Fin k → ℝ := fun s a ↦ (π₁ s / π₂ s) * ι₂ s a
  let X₁ : ℕ → (ℕ → Fin k) → ℝ := fun m ω ↦ (1 / Real.sqrt (N m : ℝ)) *
    ∑ t ∈ Finset.range (N m), (ι₁ (ω t) (ω (t + 1)) - ∑ a' : Fin k, M₁ (ω t) a' * ι₁ (ω t) a')
  let X₂ : ℕ → (ℕ → Fin k) → ℝ := fun m ω ↦ (1 / Real.sqrt (n m : ℝ)) *
    ∑ t ∈ Finset.range (n m), (ι₂w (ω t) (ω (t + 1)) - ∑ a' : Fin k, M₂ (ω t) a' * ι₂w (ω t) a')
  have hX₁_clt := tendstoInDistribution_comp_nat
    (edge_martingale_clt hM₁ hM₁_pos hπ₁ hstat₁ hφ₁ ι₁
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk σ₁_sq hσ₁_pos.le)))) hN_top
  have hX₂_clt := tendstoInDistribution_comp_nat
    (edge_martingale_clt hM₂ hM₂_pos hπ₂ hstat₂ hφ_T ι₂w
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk σ₂_sq hσ₂_pos.le)))) hn
  let c : ℕ → ℝ := fun m ↦ (α / (1 + α)) * Real.sqrt ((n m : ℝ) / (N m : ℝ)) / Real.sqrt v
  let d : ℕ → ℝ := fun _ ↦ (1 / (1 + α)) / Real.sqrt v
  let c₀ : ℝ := (α / (1 + α)) * Real.sqrt α⁻¹ / Real.sqrt v
  let d₀ : ℝ := (1 / (1 + α)) / Real.sqrt v
  have hc_lim : Tendsto c atTop (𝓝 c₀) :=
    (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto α⁻¹).comp
      (by simpa [inv_div] using hratio.inv₀ hα.ne'))).div_const (Real.sqrt v)
  have hv_id : c₀ ^ 2 * σ₁_sq + d₀ ^ 2 * σ₂_sq = 1 := by
    dsimp only [c₀, d₀]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα.le), Real.sq_sqrt hv_pos.le]
    dsimp only [v]; field_simp [hα.ne', h1α_pos.ne', hv_pos.ne']
  have hZ_unit : HasLaw Z (gaussianReal 0 (NNReal.mk (c₀ ^ 2 * σ₁_sq + d₀ ^ 2 * σ₂_sq)
      (add_nonneg (mul_nonneg (sq_nonneg _) hσ₁_pos.le)
        (mul_nonneg (sq_nonneg _) hσ₂_pos.le)))) P' :=
    (NNReal.eq hv_id.symm : (1 : ℝ≥0) = NNReal.mk (c₀ ^ 2 * σ₁_sq + d₀ ^ 2 * σ₂_sq) _) ▸ hZ
  let Y_sum : ℕ → (ℕ → Fin k) × (ℕ → Fin k) → ℝ := fun m q ↦ c m * X₁ m q.1 + d m * X₂ m q.2
  have hY_sum_clt := tendstoInDistribution_add_mul_prod hσ₁_pos.le hσ₂_pos.le
    hX₁_clt (HasLaw.id (μ := gaussianReal 0 (NNReal.mk σ₁_sq hσ₁_pos.le)))
    hX₂_clt (HasLaw.id (μ := gaussianReal 0 (NNReal.mk σ₂_sq hσ₂_pos.le)))
    hc_lim tendsto_const_nhds hZ_unit
  let proj₁T : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k) → (ℕ → Fin k) × (ℕ → Fin k) :=
    fun p ↦ (p.1, p.2.2)
  have hproj_law : HasLaw proj₁T (P₁.prod P_T) P_joint := by
    refine ⟨(measurable_fst.prodMk measurable_snd.snd).aemeasurable,
      (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) (hs.prod ht),
      show proj₁T ⁻¹' (s ×ˢ t) = s ×ˢ (Set.univ ×ˢ t) by ext p; simp [proj₁T],
      Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  have hlin_clt := tendstoInDistribution_of_hasLaw_map hproj_law hY_sum_clt
  let W : ℕ → (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k) → ℝ := fun m p ↦
    Real.sqrt (n m : ℝ) *
      ((markovGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
          (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1)) ((N m : ℝ) / (n m : ℝ)) π₁ -
        markovGJS M₁ M₂ α π₁) -
        markovGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
          (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1)) ((N m : ℝ) / (n m : ℝ)) π₂) /
      Real.sqrt v
  have hW_meas (m : ℕ) : AEMeasurable (W m) P_joint := by
    let g_fin :
        (Fin (N m + 1) → Fin k) × (Fin (N m + 1) → Fin k) × (Fin (n m + 1) → Fin k) → ℝ :=
      fun q ↦ Real.sqrt (n m : ℝ) * ((markovGJS (empTransitionMatrix q.1)
        (empTransitionMatrix q.2.2) ((N m : ℝ) / (n m : ℝ)) π₁ - markovGJS M₁ M₂ α π₁) -
        markovGJS (empTransitionMatrix q.2.1) (empTransitionMatrix q.2.2)
          ((N m : ℝ) / (n m : ℝ)) π₂) / Real.sqrt v
    have hm1 : Measurable fun p : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k) ↦
        ((fun i : Fin (N m + 1) ↦ p.1 i.1),
         ((fun i : Fin (N m + 1) ↦ p.2.1 i.1), (fun i : Fin (n m + 1) ↦ p.2.2 i.1))) :=
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
        ((measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply i.1).comp measurable_snd.fst).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd.snd))
    exact ((measurable_of_finite_dom g_fin).comp hm1).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_clt hW_meas fun ε hε ↦ ?_
  have : Nonempty (Fin k) := hπ₁.nonempty; obtain ⟨s₀⟩ := (inferInstance : Nonempty (Fin k))
  let M_min : ℝ := min (Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k × Fin k ↦ M₁ q.1 q.2))
    (Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k × Fin k ↦ M₂ q.1 q.2))
  have hM_min_pos : 0 < M_min := lt_min ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hM₁_pos q.1 q.2)
    ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hM₂_pos q.1 q.2)
  have hM₁_ge (s a : Fin k) : M_min ≤ M₁ s a :=
    (min_le_left _ _).trans (Finset.inf'_le (f := fun q : Fin k × Fin k ↦ M₁ q.1 q.2)
      (Finset.mem_univ (s, a)))
  have hM₂_ge (s a : Fin k) : M_min ≤ M₂ s a :=
    (min_le_right _ _).trans (Finset.inf'_le (f := fun q : Fin k × Fin k ↦ M₂ q.1 q.2)
      (Finset.mem_univ (s, a)))
  have hM₁_le1 (s a : Fin k) : M₁ s a ≤ 1 :=
    (Finset.single_le_sum (fun b _ ↦ hM₁.nonneg s b) (Finset.mem_univ a)).trans_eq (hM₁.row_sum s)
  let δ := M_min / 2
  have hδ_pos : 0 < δ := half_pos hM_min_pos
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith [hM₁_ge s₀ s₀, hM₁_le1 s₀ s₀, hM_min_pos]
  let remBound : ℕ → ℝ := fun m ↦
    ((k : ℝ) * (3 * |Real.log δ| + 1 / δ) * (Real.sqrt (n m : ℝ) * |(N m : ℝ) / (n m : ℝ) - α|) +
      (2 * ((k : ℝ) / δ)) *
        (Real.sqrt (n m : ℝ) * (Real.log (N m : ℝ) / (N m : ℝ)) +
          Real.log (n m : ℝ) / Real.sqrt (n m : ℝ)) +
      ((∑ s : Fin k, ∑ a : Fin k, π₁ s * |ι₁ s a|) *
          (Real.sqrt (n m : ℝ) * (Real.log (N m : ℝ) / (N m : ℝ))) +
        (∑ s : Fin k, ∑ a : Fin k, π₁ s * |ι₂ s a|) *
          (Real.log (n m : ℝ) / Real.sqrt (n m : ℝ)))) / Real.sqrt v
  have hrem_lim : Tendsto remBound atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ((k : ℝ) * (3 * |Real.log δ| + 1 / δ)) *
        (Real.sqrt (n m : ℝ) * |(N m : ℝ) / (n m : ℝ) - α|)) atTop (𝓝 0) := by
      have h_eq : (fun m ↦ ((k : ℝ) * (3 * |Real.log δ| + 1 / δ)) *
            (Real.sqrt (n m : ℝ) * |(N m : ℝ) / (n m : ℝ) - α|)) =
          fun m ↦ ((k : ℝ) * (3 * |Real.log δ| + 1 / δ)) *
            |Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)| :=
        funext fun m ↦ by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [h_eq]; simpa using hα_lim.abs.const_mul _
    simpa only [remBound, mul_zero, add_zero, zero_div] using
      ((h1.add ((hlogN_sqrt.add hlogn_sqrt).const_mul (2 * ((k : ℝ) / δ)))).add
        ((hlogN_sqrt.const_mul (∑ s, ∑ a, π₁ s * |ι₁ s a|)).add
          (hlogn_sqrt.const_mul (∑ s, ∑ a, π₁ s * |ι₂ s a|)))).div_const _
  let sP (m : ℕ) : Set (ℕ → Fin k) :=
    {ω | (fun i : Fin (N m + 1) ↦ ω i.1) ∉ typicalTransitionSet M₁}
  let sQ (m : ℕ) : Set (ℕ → Fin k) :=
    {ω | (fun i : Fin (N m + 1) ↦ ω i.1) ∉ typicalTransitionSet M₂}
  let sT (m : ℕ) : Set (ℕ → Fin k) :=
    {ω | (fun i : Fin (n m + 1) ↦ ω i.1) ∉ typicalTransitionSet M₂}
  let sF₁ (m : ℕ) : Set (ℕ → Fin k) := {ω | ∃ s : Fin k,
    π₁ s * Real.sqrt (Real.log (N m : ℝ) / (N m : ℝ)) <
      |empStateFreq (fun i : Fin (N m + 1) ↦ ω i.1) s - π₁ s|}
  let sFT (m : ℕ) : Set (ℕ → Fin k) := {ω | ∃ s : Fin k,
    π₂ s * Real.sqrt (Real.log (n m : ℝ) / (n m : ℝ)) <
      |empStateFreq (fun i : Fin (n m + 1) ↦ ω i.1) s - π₂ s|}
  let bad₁ (m : ℕ) : Set ((ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) :=
    (sP m ∪ sF₁ m) ×ˢ (Set.univ ×ˢ Set.univ)
  let bad₂ (m : ℕ) : Set ((ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) :=
    Set.univ ×ˢ (sQ m ×ˢ Set.univ)
  let bad₃ (m : ℕ) : Set ((ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) :=
    Set.univ ×ˢ (Set.univ ×ˢ (sT m ∪ sFT m))
  have hmix₁ := primitive_exists_maxTvDist_le_eighth hM₁ hM₁_pos hπ₁ hstat₁
  have hmix₂ := primitive_exists_maxTvDist_le_eighth hM₂ hM₂_pos hπ₂ hstat₂
  have hbad_sum_lim : Tendsto
      (fun m ↦ P_joint.real (bad₁ m) + P_joint.real (bad₂ m) + P_joint.real (bad₃ m))
      atTop (𝓝 0) := by
    have h1 (m : ℕ) : P_joint.real (bad₁ m) = P₁.real (sP m ∪ sF₁ m) := by
      simp only [P_joint, P₁, bad₁, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    have h2 (m : ℕ) : P_joint.real (bad₂ m) = P₂.real (sQ m) := by
      simp only [P_joint, P₂, bad₂, Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul]
    have h3 (m : ℕ) : P_joint.real (bad₃ m) = P_T.real (sT m ∪ sFT m) := by
      simp only [P_joint, P_T, bad₃, Measure.real, Measure.prod_prod, measure_univ, one_mul]
    have ht1 : Tendsto (fun m ↦ P_joint.real (bad₁ m)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun m ↦ (h1 m) ▸ measureReal_union_le (μ := P₁) (sP m) (sF₁ m)) <| by
        simpa only [Function.comp_def, add_zero] using
          ((tendsto_prob_not_mem_typicalTransitionSet_zero
            hM₁ hπ₁ hstat₁ hπ₁_pos hφ₁ hmix₁).comp hN_top).add
            (tendsto_prob_empStateFreq_dev_zero hM₁ hM₁_pos hπ₁ hstat₁ hφ₁ hN_top)
    have ht2 : Tendsto (fun m ↦ P_joint.real (bad₂ m)) atTop (𝓝 0) := by
      simp_rw [h2]
      exact (tendsto_prob_not_mem_typicalTransitionSet_zero
        hM₂ hπ₂ hstat₂ hπ₂_pos hφ₂ hmix₂).comp hN_top
    have ht3 : Tendsto (fun m ↦ P_joint.real (bad₃ m)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun m ↦ (h3 m) ▸ measureReal_union_le (μ := P_T) (sT m) (sFT m)) <| by
        simpa only [Function.comp_def, add_zero] using
          ((tendsto_prob_not_mem_typicalTransitionSet_zero
            hM₂ hπ₂ hstat₂ hπ₂_pos hφ_T hmix₂).comp hn).add
            (tendsto_prob_empStateFreq_dev_zero hM₂ hM₂_pos hπ₂ hstat₂ hφ_T hn)
    simpa only [add_zero] using (ht1.add ht2).add ht3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbad_sum_lim
  filter_upwards [hN_top.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop 1),
    (hlogN_div.eventually (gt_mem_nhds hδ_pos)).mono (fun _ h ↦ h.le),
    (hlogn_div.eventually (gt_mem_nhds hδ_pos)).mono (fun _ h ↦ h.le),
    hrem_lim.eventually (gt_mem_nhds hε)] with m hNm1 hnm1 hN_leδ hn_leδ hrem_lt
  have hsub : {p | ε ≤ dist (W m p) (Y_sum m (proj₁T p))} ⊆ bad₁ m ∪ bad₂ m ∪ bad₃ m := by
    intro p hp_bad; by_contra hnot
    have hnot₁ : ¬ (p.1 ∈ sP m ∪ sF₁ m) :=
      fun h ↦ hnot (Or.inl (Or.inl ⟨h, ⟨Set.mem_univ _, Set.mem_univ _⟩⟩))
    have hnot₂ : p.2.1 ∉ sQ m :=
      fun h ↦ hnot (Or.inl (Or.inr ⟨Set.mem_univ _, h, Set.mem_univ _⟩))
    have hnot₃ : ¬ (p.2.2 ∈ sT m ∪ sFT m) :=
      fun h ↦ hnot (Or.inr ⟨Set.mem_univ _, Set.mem_univ _, h⟩)
    have htyp1 : (fun i : Fin (N m + 1) ↦ p.1 i.1) ∈ typicalTransitionSet M₁ :=
      not_not.mp fun h ↦ hnot₁ (Or.inl h)
    have htyp2 : (fun i : Fin (N m + 1) ↦ p.2.1 i.1) ∈ typicalTransitionSet M₂ :=
      not_not.mp fun h ↦ hnot₂ h
    have htypT : (fun i : Fin (n m + 1) ↦ p.2.2 i.1) ∈ typicalTransitionSet M₂ :=
      not_not.mp fun h ↦ hnot₃ (Or.inl h)
    have hfreq1 : ∀ s, |empStateFreq (fun i : Fin (N m + 1) ↦ p.1 i.1) s - π₁ s| ≤
        π₁ s * Real.sqrt (Real.log (N m : ℝ) / (N m : ℝ)) := by
      by_contra! h; exact hnot₁ (Or.inr h)
    have hfreqT : ∀ s, |empStateFreq (fun i : Fin (n m + 1) ↦ p.2.2 i.1) s - π₂ s| ≤
        π₂ s * Real.sqrt (Real.log (n m : ℝ) / (n m : ℝ)) := by
      by_contra! h; exact hnot₃ (Or.inr h)
    have hM_min_eq : 2 * δ = M_min := by dsimp only [δ]; ring
    have hcore := markovGJS_diff_rem_le hNm1 hnm1 hα hδ_pos hδ_le1 hv_pos hπ₁ hπ₁_pos hπ₂ hπ₂_pos
      (fun s a ↦ hM_min_eq ▸ hM₁_ge s a) (fun s a ↦ hM_min_eq ▸ hM₂_ge s a)
      hN_leδ hn_leδ p.1 p.2.1 p.2.2 htyp1 htyp2 htypT hfreq1 hfreqT
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hp_bad
    dsimp only [W, Y_sum, proj₁T, c, d, X₁, X₂] at hp_bad; dsimp only at hcore
    exact lt_irrefl ε (lt_of_le_of_lt hp_bad (hcore.trans_lt hrem_lt))
  calc P_joint.real {p | ε ≤ dist (W m p) (Y_sum m (proj₁T p))}
      ≤ P_joint.real (bad₁ m ∪ bad₂ m ∪ bad₃ m) := measureReal_mono hsub
    _ ≤ _ := by linarith [measureReal_union_le (μ := P_joint) (bad₁ m ∪ bad₂ m) (bad₃ m),
          measureReal_union_le (μ := P_joint) (bad₁ m) (bad₂ m)]

/-- Asymptotic normality of `deltaGJS` under `H₀` (`M_T = M_P`):
`μ_H0 = -markovGJS M_Q M_P α π_Q < 0`, `v_H0 = (α / (1 + α)²) σ₁₀² + (1 / (1 + α)²) σ₂₀² > 0`, and
`√(n m) * (ΔGJS_m - μ_H0) / √v_H0 → 𝒩(0, 1)`. -/
theorem deltaGJS_asymptotic_normality_H0 {k : ℕ}
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_P π_Q φ_P φ_Q φ_T : Fin k → ℝ}
    (hMP : IsStochasticMatrix M_P) (hMP_pos : ∀ s a : Fin k, 0 < M_P s a)
    (hMQ : IsStochasticMatrix M_Q) (hMQ_pos : ∀ s a : Fin k, 0 < M_Q s a) (hne : M_P ≠ M_Q)
    (hπP : IsProbDist π_P) (hstatP : IsStationaryMeasure M_P π_P)
    (hπQ : IsProbDist π_Q) (hstatQ : IsStationaryMeasure M_Q π_Q)
    (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (hφT : IsProbDist φ_T)
    {α : ℝ} (hα : 0 < α) {N n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN_pos : ∀ m, 0 < N m) (hn_pos : ∀ m, 0 < n m)
    (hα_lim : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ_H0 := -markovGJS M_Q M_P α π_Q
    let σ₁₀_sq := edgeMartingaleVar M_Q π_Q
      (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a)
    let σ₂₀_sq := edgeMartingaleVar M_P π_P
      (fun s a ↦ (π_Q s / π_P s) * gjsInfoDensityRight (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a)
    let v_H0 := (α / (1 + α) ^ 2) * σ₁₀_sq + (1 / (1 + α) ^ 2) * σ₂₀_sq
    let P_joint := (markovPathLaw hφP hMP).prod
      ((markovPathLaw hφQ hMQ).prod (markovPathLaw hφT hMP))
    μ_H0 < 0 ∧ 0 < v_H0 ∧
      TendstoInDistribution
        (fun m (p : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) ↦
          Real.sqrt (n m : ℝ) *
            (deltaGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
              μ_H0) / Real.sqrt v_H0)
        atTop Z (fun _ ↦ P_joint) P' := by
  intro μ_H0 σ₁₀_sq σ₂₀_sq v_H0 P_joint
  have hπP_pos : ∀ s, 0 < π_P s := stationary_pos_of_pos hMP_pos hπP hstatP
  have hπQ_pos : ∀ s, 0 < π_Q s := stationary_pos_of_pos hMQ_pos hπQ hstatQ
  have h1α_pos : 0 < 1 + α := by linarith
  have hv_pos : 0 < v_H0 := add_pos
    (mul_pos (div_pos hα (sq_pos_of_pos h1α_pos))
      (edgeMartingaleVar_pos_gjsInfoDensityLeft hα hMQ hMP hMQ_pos hMP_pos hne.symm hπQ hπQ_pos))
    (mul_pos (div_pos zero_lt_one (sq_pos_of_pos h1α_pos))
      (edgeMartingaleVar_pos_gjsInfoDensityRight hα hMQ hMP hMQ_pos hMP_pos hne.symm hπP hπP_pos
        fun s ↦ div_pos (hπQ_pos s) (hπP_pos s)))
  refine ⟨neg_lt_zero.mpr (markovGJS_pos_of_ne hα hMQ hMP hπQ hπQ_pos hne.symm), hv_pos, ?_⟩
  have hraw := markovGJS_diff_asymptotic_normality hMQ hMQ_pos hMP hMP_pos hne.symm
    hπQ hstatQ hπP hstatP hφQ hφP hφT hα hn hN_pos hn_pos hα_lim hZ
  let swap12 : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k) →
      (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k) := fun p ↦ (p.2.1, p.1, p.2.2)
  have hswap_meas : Measurable swap12 :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have hswap_law : HasLaw swap12
      ((markovPathLaw hφQ hMQ).prod ((markovPathLaw hφP hMP).prod (markovPathLaw hφT hMP)))
      P_joint := by
    refine ⟨hswap_meas.aemeasurable, (Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_).symm⟩
    rw [Measure.map_apply hswap_meas (hs.prod (ht.prod hu)),
      show swap12 ⁻¹' (s ×ˢ t ×ˢ u) = t ×ˢ s ×ˢ u by ext p; simp [swap12, and_left_comm],
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_left_comm]
  have hZ_neg : HasLaw (fun ω' ↦ -Z ω') (gaussianReal 0 1) P' := by
    have h := hasLaw_const_mul_gaussianReal zero_le_one hZ (-1)
    have h1 : NNReal.mk ((-1 : ℝ) ^ 2 * 1) (mul_nonneg (sq_nonneg _) zero_le_one) = 1 :=
      NNReal.eq (by norm_num)
    simpa only [neg_one_mul, h1] using h
  have hpull := (tendstoInDistribution_of_hasLaw_map hswap_law hraw).continuous_comp continuous_neg
  refine tendstoInDistribution_congr_law (hpull.congr (fun m ↦ .of_forall fun p ↦ ?_) .rfl)
    hZ.aemeasurable (hZ_neg.map_eq.trans hZ.map_eq.symm)
  dsimp only [Function.comp_def, swap12, μ_H0, v_H0, σ₁₀_sq, σ₂₀_sq]; rw [deltaGJS_def]; ring

/-- Asymptotic normality of `deltaGJS` under `H₁` (`M_T = M_Q`):
`μ_H1 = markovGJS M_P M_Q α π_P > 0`, `v_H1 = (α / (1 + α)²) σ₁₁² + (1 / (1 + α)²) σ₂₁² > 0`, and
`√(n m) * (ΔGJS_m - μ_H1) / √v_H1 → 𝒩(0, 1)`. -/
theorem deltaGJS_asymptotic_normality_H1 {k : ℕ}
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_P π_Q φ_P φ_Q φ_T : Fin k → ℝ}
    (hMP : IsStochasticMatrix M_P) (hMP_pos : ∀ s a : Fin k, 0 < M_P s a)
    (hMQ : IsStochasticMatrix M_Q) (hMQ_pos : ∀ s a : Fin k, 0 < M_Q s a) (hne : M_P ≠ M_Q)
    (hπP : IsProbDist π_P) (hstatP : IsStationaryMeasure M_P π_P)
    (hπQ : IsProbDist π_Q) (hstatQ : IsStationaryMeasure M_Q π_Q)
    (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (hφT : IsProbDist φ_T)
    {α : ℝ} (hα : 0 < α) {N n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN_pos : ∀ m, 0 < N m) (hn_pos : ∀ m, 0 < n m)
    (hα_lim : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ_H1 := markovGJS M_P M_Q α π_P
    let σ₁₁_sq := edgeMartingaleVar M_P π_P
      (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_P s b) (fun b ↦ M_Q s b) α a)
    let σ₂₁_sq := edgeMartingaleVar M_Q π_Q
      (fun s a ↦ (π_P s / π_Q s) * gjsInfoDensityRight (fun b ↦ M_P s b) (fun b ↦ M_Q s b) α a)
    let v_H1 := (α / (1 + α) ^ 2) * σ₁₁_sq + (1 / (1 + α) ^ 2) * σ₂₁_sq
    let P_joint := (markovPathLaw hφP hMP).prod
      ((markovPathLaw hφQ hMQ).prod (markovPathLaw hφT hMQ))
    0 < μ_H1 ∧ 0 < v_H1 ∧
      TendstoInDistribution
        (fun m (p : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) ↦
          Real.sqrt (n m : ℝ) *
            (deltaGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
              μ_H1) / Real.sqrt v_H1)
        atTop Z (fun _ ↦ P_joint) P' := by
  intro μ_H1 σ₁₁_sq σ₂₁_sq v_H1 P_joint
  have hπP_pos : ∀ s, 0 < π_P s := stationary_pos_of_pos hMP_pos hπP hstatP
  have hπQ_pos : ∀ s, 0 < π_Q s := stationary_pos_of_pos hMQ_pos hπQ hstatQ
  have h1α_pos : 0 < 1 + α := by linarith
  have hv_pos : 0 < v_H1 := add_pos
    (mul_pos (div_pos hα (sq_pos_of_pos h1α_pos))
      (edgeMartingaleVar_pos_gjsInfoDensityLeft hα hMP hMQ hMP_pos hMQ_pos hne hπP hπP_pos))
    (mul_pos (div_pos zero_lt_one (sq_pos_of_pos h1α_pos))
      (edgeMartingaleVar_pos_gjsInfoDensityRight hα hMP hMQ hMP_pos hMQ_pos hne hπQ hπQ_pos
        fun s ↦ div_pos (hπP_pos s) (hπQ_pos s)))
  refine ⟨markovGJS_pos_of_ne hα hMP hMQ hπP hπP_pos hne, hv_pos, ?_⟩
  refine (markovGJS_diff_asymptotic_normality hMP hMP_pos hMQ hMQ_pos hne
    hπP hstatP hπQ hstatQ hφP hφQ hφT hα hn hN_pos hn_pos hα_lim hZ).congr
    (fun m ↦ .of_forall fun p ↦ ?_) .rfl
  dsimp only [μ_H1, v_H1, σ₁₁_sq, σ₂₁_sq]; rw [deltaGJS_def]; ring

private lemma tendstoInDistribution_unnorm_of_norm
    {k : ℕ} {P_joint : Measure ((ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k))}
    [IsProbabilityMeasure P_joint]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    {N n : ℕ → ℕ} {α μ v : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hn : Tendsto n atTop atTop) (hn_pos : ∀ m, 0 < n m)
    (hα_lim : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0))
    {f : ℕ → ((ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) → ℝ}
    (hf : TendstoInDistribution
      (fun m p ↦ Real.sqrt (n m : ℝ) * (f m p - μ) / Real.sqrt v)
      atTop Z (fun _ ↦ P_joint) P') :
    TendstoInDistribution
      (fun m p ↦ Real.sqrt (n m : ℝ) * ((1 + (N m : ℝ) / (n m : ℝ)) * f m p - (1 + α) * μ) /
        Real.sqrt ((1 + α) ^ 2 * v))
      atTop Z (fun _ ↦ P_joint) P' := by
  have h1α_pos : 0 < 1 + α := by linarith
  have hsqrt_eq : Real.sqrt ((1 + α) ^ 2 * v) = (1 + α) * Real.sqrt v := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1α_pos.le]
  have hratio : Tendsto (fun m ↦ (N m : ℝ) / (n m : ℝ)) atTop (𝓝 α) := by
    have hmul := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))).mul hα_lim
    rw [mul_zero] at hmul
    have hsub : Tendsto (fun m ↦ (N m : ℝ) / (n m : ℝ) - α) atTop (𝓝 0) :=
      hmul.congr' ((hn.eventually (eventually_ge_atTop 1)).mono fun m _ ↦ by
        dsimp only [Function.comp_def]
        field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn_pos m))).ne'])
    simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := α))
  let S : ℕ → ℝ × ℝ := fun m ↦ ((1 + (N m : ℝ) / (n m : ℝ)) / (1 + α),
    (μ / Real.sqrt ((1 + α) ^ 2 * v)) * (Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)))
  have h1 : Tendsto (fun m ↦ (S m).1) atTop (𝓝 1) := by
    simpa only [S, div_self h1α_pos.ne'] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hratio).div_const (1 + α)
  have h2 : Tendsto (fun m ↦ (S m).2) atTop (𝓝 0) := by
    simpa only [S, mul_zero] using hα_lim.const_mul (μ / Real.sqrt ((1 + α) ^ 2 * v))
  have hcomp := hf.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun m _ ↦ S m) (c := (1, 0)) (g := fun q : ℝ × ℝ × ℝ ↦ q.2.1 * q.1 + q.2.2)
    ((continuous_snd.fst.mul continuous_fst).add continuous_snd.snd)
    (fun _ ↦ aemeasurable_const)
    fun _ hε ↦ tendsto_prob_const_dist_ge P_joint (h1.prodMk_nhds h2) hε
  refine hcomp.congr (fun m ↦ .of_forall fun p ↦ ?_) (.of_forall fun ω' ↦ by simp)
  dsimp only [S]; rw [hsqrt_eq]
  field_simp [h1α_pos.ne', (Real.sqrt_pos.mpr hv).ne', (Nat.cast_pos.mpr (hn_pos m)).ne']; ring

/-- Asymptotic normality of the unnormalized statistic `deltaGJSUnnorm` under `H₀`. -/
theorem deltaGJSUnnorm_asymptotic_normality_H0 {k : ℕ}
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_P π_Q φ_P φ_Q φ_T : Fin k → ℝ}
    (hMP : IsStochasticMatrix M_P) (hMP_pos : ∀ s a : Fin k, 0 < M_P s a)
    (hMQ : IsStochasticMatrix M_Q) (hMQ_pos : ∀ s a : Fin k, 0 < M_Q s a) (hne : M_P ≠ M_Q)
    (hπP : IsProbDist π_P) (hstatP : IsStationaryMeasure M_P π_P)
    (hπQ : IsProbDist π_Q) (hstatQ : IsStationaryMeasure M_Q π_Q)
    (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (hφT : IsProbDist φ_T)
    {α : ℝ} (hα : 0 < α) {N n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN_pos : ∀ m, 0 < N m) (hn_pos : ∀ m, 0 < n m)
    (hα_lim : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ_H0 := -markovGJSUnnorm M_Q M_P α π_Q
    let σ₁₀_sq := edgeMartingaleVar M_Q π_Q
      (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a)
    let σ₂₀_sq := edgeMartingaleVar M_P π_P
      (fun s a ↦ (π_Q s / π_P s) * gjsInfoDensityRight (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a)
    let v_H0 := α * σ₁₀_sq + σ₂₀_sq
    let P_joint := (markovPathLaw hφP hMP).prod
      ((markovPathLaw hφQ hMQ).prod (markovPathLaw hφT hMP))
    μ_H0 < 0 ∧ 0 < v_H0 ∧
      TendstoInDistribution
        (fun m (p : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) ↦
          Real.sqrt (n m : ℝ) *
            (deltaGJSUnnorm (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
              μ_H0) / Real.sqrt v_H0)
        atTop Z (fun _ ↦ P_joint) P' := by
  intro μ_H0 σ₁₀_sq σ₂₀_sq v_H0 P_joint
  obtain ⟨hμ_neg, hv_norm_pos, hclt_norm⟩ := deltaGJS_asymptotic_normality_H0 hMP hMP_pos hMQ
    hMQ_pos hne hπP hstatP hπQ hstatQ hφP hφQ hφT hα hn hN_pos hn_pos hα_lim hZ
  have h1α_pos : 0 < 1 + α := by linarith
  have hv_eq : v_H0 = (1 + α) ^ 2 *
      ((α / (1 + α) ^ 2) * σ₁₀_sq + (1 / (1 + α) ^ 2) * σ₂₀_sq) := by
    dsimp only [v_H0]; field_simp [h1α_pos.ne']
  have hμ_eq : μ_H0 = (1 + α) * (-markovGJS M_Q M_P α π_Q) := by
    dsimp only [μ_H0]; rw [markovGJSUnnorm_eq_one_add_mul_markovGJS _ _ h1α_pos.ne']; ring
  refine ⟨hμ_eq ▸ mul_neg_of_pos_of_neg h1α_pos hμ_neg,
    hv_eq ▸ mul_pos (sq_pos_of_pos h1α_pos) hv_norm_pos, ?_⟩
  refine (tendstoInDistribution_unnorm_of_norm hα hv_norm_pos hn hn_pos hα_lim
    hclt_norm).congr (fun m ↦ .of_forall fun p ↦ ?_) .rfl
  have h1m : 1 + (N m : ℝ) / (n m : ℝ) ≠ 0 := by
    have : 0 < (N m : ℝ) / (n m : ℝ) := div_pos (Nat.cast_pos.mpr (hN_pos m))
      (Nat.cast_pos.mpr (hn_pos m))
    linarith
  dsimp only [μ_H0, v_H0, σ₁₀_sq, σ₂₀_sq] at hμ_eq hv_eq ⊢
  rw [deltaGJSUnnorm_eq_one_add_mul_deltaGJS _ _ _ h1m, hμ_eq, hv_eq]

/-- Asymptotic normality of the unnormalized statistic `deltaGJSUnnorm` under `H₁`. -/
theorem deltaGJSUnnorm_asymptotic_normality_H1 {k : ℕ}
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_P π_Q φ_P φ_Q φ_T : Fin k → ℝ}
    (hMP : IsStochasticMatrix M_P) (hMP_pos : ∀ s a : Fin k, 0 < M_P s a)
    (hMQ : IsStochasticMatrix M_Q) (hMQ_pos : ∀ s a : Fin k, 0 < M_Q s a) (hne : M_P ≠ M_Q)
    (hπP : IsProbDist π_P) (hstatP : IsStationaryMeasure M_P π_P)
    (hπQ : IsProbDist π_Q) (hstatQ : IsStationaryMeasure M_Q π_Q)
    (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (hφT : IsProbDist φ_T)
    {α : ℝ} (hα : 0 < α) {N n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN_pos : ∀ m, 0 < N m) (hn_pos : ∀ m, 0 < n m)
    (hα_lim : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ_H1 := markovGJSUnnorm M_P M_Q α π_P
    let σ₁₁_sq := edgeMartingaleVar M_P π_P
      (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_P s b) (fun b ↦ M_Q s b) α a)
    let σ₂₁_sq := edgeMartingaleVar M_Q π_Q
      (fun s a ↦ (π_P s / π_Q s) * gjsInfoDensityRight (fun b ↦ M_P s b) (fun b ↦ M_Q s b) α a)
    let v_H1 := α * σ₁₁_sq + σ₂₁_sq
    let P_joint := (markovPathLaw hφP hMP).prod
      ((markovPathLaw hφQ hMQ).prod (markovPathLaw hφT hMQ))
    0 < μ_H1 ∧ 0 < v_H1 ∧
      TendstoInDistribution
        (fun m (p : (ℕ → Fin k) × (ℕ → Fin k) × (ℕ → Fin k)) ↦
          Real.sqrt (n m : ℝ) *
            (deltaGJSUnnorm (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
              μ_H1) / Real.sqrt v_H1)
        atTop Z (fun _ ↦ P_joint) P' := by
  intro μ_H1 σ₁₁_sq σ₂₁_sq v_H1 P_joint
  obtain ⟨hμ_pos, hv_norm_pos, hclt_norm⟩ := deltaGJS_asymptotic_normality_H1 hMP hMP_pos hMQ
    hMQ_pos hne hπP hstatP hπQ hstatQ hφP hφQ hφT hα hn hN_pos hn_pos hα_lim hZ
  have h1α_pos : 0 < 1 + α := by linarith
  have hv_eq : v_H1 = (1 + α) ^ 2 *
      ((α / (1 + α) ^ 2) * σ₁₁_sq + (1 / (1 + α) ^ 2) * σ₂₁_sq) := by
    dsimp only [v_H1]; field_simp [h1α_pos.ne']
  have hμ_eq : μ_H1 = (1 + α) * markovGJS M_P M_Q α π_P := by
    dsimp only [μ_H1]; exact markovGJSUnnorm_eq_one_add_mul_markovGJS _ _ h1α_pos.ne' _
  refine ⟨hμ_eq ▸ mul_pos h1α_pos hμ_pos, hv_eq ▸ mul_pos (sq_pos_of_pos h1α_pos) hv_norm_pos, ?_⟩
  refine (tendstoInDistribution_unnorm_of_norm hα hv_norm_pos hn hn_pos hα_lim
    hclt_norm).congr (fun m ↦ .of_forall fun p ↦ ?_) .rfl
  have h1m : 1 + (N m : ℝ) / (n m : ℝ) ≠ 0 := by
    have : 0 < (N m : ℝ) / (n m : ℝ) := div_pos (Nat.cast_pos.mpr (hN_pos m))
      (Nat.cast_pos.mpr (hn_pos m))
    linarith
  dsimp only [μ_H1, v_H1, σ₁₁_sq, σ₂₁_sq] at hμ_eq hv_eq ⊢
  rw [deltaGJSUnnorm_eq_one_add_mul_deltaGJS _ _ _ h1m, hμ_eq, hv_eq]

end RepairedTheoremC13

end Papers.arxiv_2510_07500
