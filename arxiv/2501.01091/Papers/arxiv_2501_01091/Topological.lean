module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01091.Examples
public import Papers.arxiv_2501_01091.Patterns

import Mathlib.Data.Finset.Union
import Mathlib.Topology.MetricSpace.Basic

/-!
# Topological `1`-Spread Models, `0`-Block Spread Rates, and Window Limits

This module formalizes the topological `1`-spread model and `0`-block projected spread-rate theory
from Section 2.1 of *Projected Spread Models* (`arXiv:2501.01091v1`) under standard Lean axioms,
together with primitive Perron–Frobenius row-ratio convergence, reusable finset-alphabet
restriction lemmas for `1`-spread models, and the end-to-end instantiation of the `(m, k) = (1, 0)`
worked topological model from Subsection 4.1.1. Higher-order `k`-block and `m`-spread models
(Sections 2.2–2.4 and Subsections 4.1.2–4.1.3) are formalized in
`Papers/arxiv_2501_01091/HigherSpread.lean`.

## Main declarations

* `Papers.arxiv_2501_01091.IsValidWindowSeq`,
  `Papers.arxiv_2501_01091.tendsto_add_div_add_of_tendsto_div`,
  `Papers.arxiv_2501_01091.tendsto_sum_div_sum_of_tendsto_div`, and
  `Papers.arxiv_2501_01091.tendsto_windowSum_div_windowSum`: sequence ratio combination,
  Stolz–Cesàro summation, and shell-window averaging over `Finset.Ico (partialSum kseq n)
  (partialSum kseq (n + 1))`.
* `Papers.arxiv_2501_01091.existsUnique_perronLeftVec_of_isPrimitive`,
  `Papers.arxiv_2501_01091.eq_of_perronLeftVec`,
  `Papers.arxiv_2501_01091.tendsto_weighted_rowRatio_of_isPrimitive`,
  `Papers.arxiv_2501_01091.isPrimitive_reindex_iff`,
  `Papers.arxiv_2501_01091.perronRoot_and_vec_reindex`, and
  `Papers.arxiv_2501_01091.IsSpreadModel.rootBijective_of_isPrimitive`: primitive
  Perron–Frobenius row-ratio convergence, reindexing invariance, and automatic root-bijectivity of
  primitive `1`-spread models.
* `Papers.arxiv_2501_01091.hasSpreadRate_oneSpread` and
  `Papers.arxiv_2501_01091.hasProjectedSpreadRate_oneSpread_zeroBlock`: spread rates and
  `0`-block projected spread rates for primitive `1`-spread models.
* `Papers.arxiv_2501_01091.existsUnique_root_of_isPrimitive_finset`,
  `Papers.arxiv_2501_01091.hasSpreadRate_of_isPrimitive_finset`,
  `Papers.arxiv_2501_01091.hasProjectedSpreadRate_of_isPrimitive_finset`,
  `Papers.arxiv_2501_01091.hasProjectedSpreadRate_of_mem_finset`, and
  `Papers.arxiv_2501_01091.kBlockMap_eq_projectedTree_of_inducedInf_eq`: finset-alphabet
  restriction and projection reductions for `1`-spread and higher-order induced spread models.
* `Papers.arxiv_2501_01091.witnessS411_xiMatrix_eq`,
  `Papers.arxiv_2501_01091.witnessS411_hasSpreadRate`, and
  `Papers.arxiv_2501_01091.witnessS411_hasProjectedSpreadRate`: verification of the concrete
  `(m, k) = (1, 0)` three-type topological spread model `witnessS411` (`witnessP2` representing
  `p_3 = (b; a^1, a^2)`).

## Source correspondence

Corresponds to `arXiv:2501.01091v1`:
* Section 2.1 (`1`-spread model and `0`-block code):
  - Theorem 2.1: `hasSpreadRate_oneSpread`.
  - Lemma 2.2: `tendsto_add_div_add_of_tendsto_div` and
    `tendsto_sum_div_sum_of_tendsto_div`.
  - Theorem 2.3: `hasProjectedSpreadRate_oneSpread_zeroBlock`.
* Subsection 4.1.1 (`(m, k) = (1, 0)`): `witnessS411_xiMatrix_eq`,
  `witnessS411_hasSpreadRate`, and `witnessS411_hasProjectedSpreadRate`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2501_01091/Errata.lean` (positivity
`0 < b_n` in Lemma 2.2 and primitivity of the associated `\xi`-matrices so the normalized
positive left Perron eigenvector is unique and matrix powers converge projectively).
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2501_01091

/-! ### Sequence ratio combination, Stolz–Cesàro summation, and window averaging -/

section SequenceLimits

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∑ x ∈ s, f x n) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma partialSum_eq_sum (kseq : ℕ → ℕ) (n : ℕ) :
    partialSum kseq n = ∑ i ∈ Finset.range n, kseq i := by rfl

/-- Admissible shell-window step sequence `{k_n}`: either constant `k_n = k` with `k ≥ 1`, or
diverging `k_n → ∞` as `n → ∞`. -/
def IsValidWindowSeq (kseq : ℕ → ℕ) : Prop :=
  (∃ k ≥ 1, ∀ n, kseq n = k) ∨ Tendsto kseq atTop atTop

theorem isValidWindowSeq_def (kseq : ℕ → ℕ) :
    IsValidWindowSeq kseq = ((∃ k ≥ 1, ∀ n, kseq n = k) ∨ Tendsto kseq atTop atTop) := by rfl

@[simp]
theorem isValidWindowSeq_iff {kseq : ℕ → ℕ} :
    IsValidWindowSeq kseq ↔ (∃ k ≥ 1, ∀ n, kseq n = k) ∨ Tendsto kseq atTop atTop := by rfl

/-- Every positive constant step sequence `fun _ ↦ k` (`1 ≤ k`) is admissible. -/
theorem IsValidWindowSeq.const {k : ℕ} (hk : 1 ≤ k) : IsValidWindowSeq (fun _ ↦ k) :=
  Or.inl ⟨k, hk, fun _ ↦ rfl⟩

/-- Every sequence diverging to `atTop` is an admissible window step sequence. -/
theorem IsValidWindowSeq.of_tendsto {kseq : ℕ → ℕ} (hk : Tendsto kseq atTop atTop) :
    IsValidWindowSeq kseq := Or.inr hk

/-- Every admissible window step sequence is eventually at least `1`. -/
theorem IsValidWindowSeq.eventually_one_le {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    ∀ᶠ n in atTop, 1 ≤ kseq n := by
  rcases hk with ⟨k, hk1, hconst⟩ | htop
  · exact Filter.Eventually.of_forall fun n ↦ by rw [hconst n]; exact hk1
  · exact htop.eventually_ge_atTop 1

/-- Under `IsValidWindowSeq kseq`, the cumulative window boundary `partialSum kseq` diverges to
`atTop`. -/
theorem IsValidWindowSeq.tendsto_partialSum {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    Tendsto (partialSum kseq) atTop atTop := by
  rw [Filter.tendsto_atTop]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hk.eventually_one_le
  intro M
  refine Filter.eventually_atTop.mpr ⟨N₀ + M, fun n hn ↦ ?_⟩
  have hle : N₀ ≤ n := by omega
  have hsplit := Finset.sum_range_add_sum_Ico kseq hle
  have hico : n - N₀ ≤ ∑ i ∈ Finset.Ico N₀ n, kseq i := by
    calc n - N₀ = ∑ _i ∈ Finset.Ico N₀ n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.Ico N₀ n, kseq i :=
          Finset.sum_le_sum fun i hi ↦ hN₀ i (Finset.mem_Ico.mp hi).1
  rw [partialSum_eq_sum]
  omega

/-- Ratio combination for positive-denominator sequences sharing a common limit `Q`. -/
theorem tendsto_add_div_add_of_tendsto_div {a b c d : ℕ → ℝ} {Q : ℝ}
    (hb : ∀ n, 0 < b n) (hd : ∀ n, 0 < d n)
    (hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 Q))
    (hcd : Tendsto (fun n ↦ c n / d n) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ (a n + c n) / (b n + d n)) atTop (𝓝 Q) := by
  rw [Metric.tendsto_atTop] at hab hcd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hab ε hε
  obtain ⟨N₂, hN₂⟩ := hcd ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN₁ n (le_of_max_le_left hn))
  have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN₂ n (le_of_max_le_right hn))
  have hbn := hb n; have hdn := hd n; have hbd : 0 < b n + d n := add_pos hbn hdn
  have ha_lo : (Q - ε) * b n < a n := (lt_div_iff₀ hbn).mp (by linarith : Q - ε < a n / b n)
  have ha_hi : a n < (Q + ε) * b n := (div_lt_iff₀ hbn).mp (by linarith : a n / b n < Q + ε)
  have hc_lo : (Q - ε) * d n < c n := (lt_div_iff₀ hdn).mp (by linarith : Q - ε < c n / d n)
  have hc_hi : c n < (Q + ε) * d n := (div_lt_iff₀ hdn).mp (by linarith : c n / d n < Q + ε)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlo := (lt_div_iff₀ hbd).mpr (by linarith : (Q - ε) * (b n + d n) < a n + c n)
    linarith
  · have hhi := (div_lt_iff₀ hbd).mpr (by linarith : a n + c n < (Q + ε) * (b n + d n))
    linarith

/-- Stolz–Cesàro ratio limit for partial sums when `0 < b n` and `∑_{j ≤ n} b j → ∞`. -/
theorem tendsto_sum_div_sum_of_tendsto_div {a b : ℕ → ℝ} {Q : ℝ}
    (hb : ∀ n, 0 < b n)
    (hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 Q))
    (hsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), b j) atTop atTop) :
    Tendsto (fun n ↦
        (∑ j ∈ Finset.range (n + 1), a j) / (∑ j ∈ Finset.range (n + 1), b j))
      atTop (𝓝 Q) := by
  rw [Metric.tendsto_atTop] at hab ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hab (ε / 2) (half_pos hε)
  let C : ℝ := ∑ j ∈ Finset.range N, |a j - Q * b j|
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hsum.eventually_gt_atTop ((2 * (C + 1)) / ε))
  refine ⟨max N M, fun n hn ↦ ?_⟩
  let B : ℝ := ∑ j ∈ Finset.range (n + 1), b j
  have hB_pos : 0 < B :=
    Finset.sum_pos (fun j _ ↦ hb j) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  have hCB : C / B < ε / 2 := by
    rw [div_lt_iff₀ hB_pos]
    have hmul : 2 * (C + 1) < B * ε := (div_lt_iff₀ hε).mp (hM n (le_of_max_le_right hn))
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hle : N ≤ n + 1 := Nat.le_succ_of_le (le_of_max_le_left hn)
  have hdiff : (∑ j ∈ Finset.range (n + 1), a j) / B - Q =
      (∑ j ∈ Finset.range (n + 1), (a j - Q * b j)) / B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum (Finset.range (n + 1)) b Q, sub_div,
      mul_div_cancel_right₀ Q hB_pos.ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hB_pos,
    ← Finset.sum_range_add_sum_Ico (fun j ↦ a j - Q * b j) hle]
  have htail : |∑ j ∈ Finset.Ico N (n + 1), (a j - Q * b j)| ≤
      (ε / 2) * ∑ j ∈ Finset.Ico N (n + 1), b j := by
    calc |∑ j ∈ Finset.Ico N (n + 1), (a j - Q * b j)|
        ≤ ∑ j ∈ Finset.Ico N (n + 1), |a j - Q * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico N (n + 1), (ε / 2) * b j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hbj := hb j
          have hj_lt : |a j / b j - Q| < ε / 2 :=
            by simpa [Real.dist_eq] using hN j (Finset.mem_Ico.mp hj).1
          have heq : a j - Q * b j = (a j / b j - Q) * b j := by field_simp [hbj.ne']
          rw [heq, abs_mul, abs_of_pos hbj]
          exact (mul_lt_mul_of_pos_right hj_lt hbj).le
      _ = (ε / 2) * ∑ j ∈ Finset.Ico N (n + 1), b j := (Finset.mul_sum _ _ _).symm
  have htail_le_B : ∑ j ∈ Finset.Ico N (n + 1), b j ≤ B := by
    have hsplit := Finset.sum_range_add_sum_Ico b hle
    have hhead : 0 ≤ ∑ j ∈ Finset.range N, b j := Finset.sum_nonneg fun j _ ↦ (hb j).le
    change ∑ j ∈ Finset.Ico N (n + 1), b j ≤ ∑ j ∈ Finset.range (n + 1), b j
    linarith
  have hnum_le : |∑ j ∈ Finset.range N, (a j - Q * b j) +
      ∑ j ∈ Finset.Ico N (n + 1), (a j - Q * b j)| ≤ C + (ε / 2) * B := by
    have h1 := abs_add_le (∑ j ∈ Finset.range N, (a j - Q * b j))
      (∑ j ∈ Finset.Ico N (n + 1), (a j - Q * b j))
    have h2 : |∑ j ∈ Finset.range N, (a j - Q * b j)| ≤ C := Finset.abs_sum_le_sum_abs _ _
    have h3 := mul_le_mul_of_nonneg_left htail_le_B (half_pos hε).le
    linarith
  calc |∑ j ∈ Finset.range N, (a j - Q * b j) +
        ∑ j ∈ Finset.Ico N (n + 1), (a j - Q * b j)| / B
      ≤ (C + (ε / 2) * B) / B := div_le_div_of_nonneg_right hnum_le hB_pos.le
    _ = C / B + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ hB_pos.ne']
    _ < ε := by linarith

/-- Shell-window ratio convergence: if `0 < den r` for all `r`, `num r / den r → Q`, and `kseq`
is an admissible window sequence, then the window ratios over `Ico (partialSum kseq n)
(partialSum kseq (n + 1))` also converge to `Q`. -/
theorem tendsto_windowSum_div_windowSum {num den : ℕ → ℝ} {Q : ℝ} {kseq : ℕ → ℕ}
    (hden : ∀ r, 0 < den r)
    (hratio : Tendsto (fun r ↦ num r / den r) atTop (𝓝 Q))
    (hk : IsValidWindowSeq kseq) :
    Tendsto (fun n ↦
        (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)), num r) /
          (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)), den r))
      atTop (𝓝 Q) := by
  rw [Metric.tendsto_atTop] at hratio ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := hratio ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hk.eventually_one_le
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hk.tendsto_partialSum.eventually_ge_atTop R)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hk_ge : 1 ≤ kseq n := hN₁ n (le_of_max_le_left hn)
  have hp_ge : R ≤ partialSum kseq n := hN₂ n (le_of_max_le_right hn)
  let W := Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1))
  have hW_ne : W.Nonempty := by rw [Finset.nonempty_Ico, partialSum_succ]; omega
  let D : ℝ := ∑ r ∈ W, den r
  have hD_pos : 0 < D := Finset.sum_pos (fun r _ ↦ hden r) hW_ne
  have hlo : (Q - ε) * D < ∑ r ∈ W, num r := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hW_ne fun r hr ↦ ?_
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hR r (hp_ge.trans (Finset.mem_Ico.mp hr).1))
    exact (lt_div_iff₀ (hden r)).mp (by linarith : Q - ε < num r / den r)
  have hhi : ∑ r ∈ W, num r < (Q + ε) * D := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hW_ne fun r hr ↦ ?_
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hR r (hp_ge.trans (Finset.mem_Ico.mp hr).1))
    exact (div_lt_iff₀ (hden r)).mp (by linarith : num r / den r < Q + ε)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by have := (lt_div_iff₀ hD_pos).mpr hlo; linarith,
    by have := (div_lt_iff₀ hD_pos).mpr hhi; linarith⟩

end SequenceLimits

/-! ### Primitive Perron–Frobenius row-ratio limits and reindexing -/

section PerronRatios

private lemma vecMul_pow_eq_pow_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {w : ι → ℝ} {ρ : ℝ} (hw : w ᵥ* M = ρ • w) (t : ℕ) :
    w ᵥ* (M ^ t) = (ρ ^ t) • w := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hw, smul_smul, pow_succ]

/-- Every primitive real matrix on a nonempty finite type admits a unique normalized positive left
Perron eigenvector `w` (`∀ i, 0 < w i`, `∑ i, w i = 1`, and `w ᵥ* M = M.perronRoot • w`). -/
theorem existsUnique_perronLeftVec_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsPrimitive) :
    ∃! w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* M = M.perronRoot • w := by
  obtain ⟨u, v, hρ, hu, hv, _, _, hvM, hlim⟩ := Matrix.exists_perronProjection_of_isPrimitive hM
  let s : ℝ := ∑ i, v i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  refine ⟨s⁻¹ • v, ⟨fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv i), ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  · rw [Matrix.smul_vecMul, hvM, smul_comm]
  · rintro w ⟨_, hw_sum, hw_eig⟩
    have hconst : ∀ t : ℕ, ∀ j : ι,
        ∑ i, w i * (((M.perronRoot⁻¹ ^ t) • M ^ t) i j) = w j := by
      intro t j
      have hpow := congrFun (vecMul_pow_eq_pow_smul hw_eig t) j
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hpow ⊢
      calc ∑ i, w i * (M.perronRoot⁻¹ ^ t * (M ^ t) i j)
          = M.perronRoot⁻¹ ^ t * ∑ i, w i * (M ^ t) i j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = M.perronRoot⁻¹ ^ t * (M.perronRoot ^ t * w j) := by rw [hpow]
        _ = (M.perronRoot⁻¹ ^ t * M.perronRoot ^ t) * w j := by ring
        _ = (M.perronRoot⁻¹ * M.perronRoot) ^ t * w j := by rw [← mul_pow]
        _ = w j := by rw [inv_mul_cancel₀ hρ.ne', one_pow, one_mul]
    have hw_eq : ∀ j : ι, w j = (∑ i, w i * u i) * v j := by
      intro j
      have htend : Tendsto (fun t : ℕ ↦ ∑ i, w i * (((M.perronRoot⁻¹ ^ t) • M ^ t) i j))
          atTop (𝓝 (∑ i, w i * (u i * v j))) := by
        refine tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_const_nhds.mul ?_
        simpa [Matrix.vecMulVec_apply] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i)) j
      have h1 : Tendsto (fun _ : ℕ ↦ w j) atTop (𝓝 (∑ i, w i * (u i * v j))) := by
        simpa only [hconst] using htend
      rw [tendsto_nhds_unique tendsto_const_nhds h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hwu_sum : (∑ i, w i * u i) * s = 1 := by
      calc (∑ i, w i * u i) * s = ∑ j, (∑ i, w i * u i) * v j := Finset.mul_sum _ _ _
        _ = ∑ j, w j := Finset.sum_congr rfl fun j _ ↦ (hw_eq j).symm
        _ = 1 := hw_sum
    have hwu : ∑ i, w i * u i = s⁻¹ := eq_inv_of_mul_eq_one_left hwu_sum
    ext j; simp [hw_eq j, hwu]

/-- Uniqueness of the normalized positive left Perron eigenvector of a primitive matrix. -/
theorem eq_of_perronLeftVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPrimitive) {w₁ w₂ : ι → ℝ}
    (hw₁_pos : ∀ i, 0 < w₁ i) (hw₁_sum : ∑ i, w₁ i = 1) (hw₁_eig : w₁ ᵥ* M = M.perronRoot • w₁)
    (hw₂_pos : ∀ i, 0 < w₂ i) (hw₂_sum : ∑ i, w₂ i = 1) (hw₂_eig : w₂ ᵥ* M = M.perronRoot • w₂) :
    w₁ = w₂ :=
  (existsUnique_perronLeftVec_of_isPrimitive hM).unique
    ⟨hw₁_pos, hw₁_sum, hw₁_eig⟩ ⟨hw₂_pos, hw₂_sum, hw₂_eig⟩

private lemma nonneg_pow_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hnn : ∀ i j, 0 ≤ M i j) : ∀ (n : ℕ) (i j : ι), 0 ≤ (M ^ n) i j
  | 0, i, j => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (nonneg_pow_of_nonneg hnn n i k) (hnn k j)

/-- Every row sum of every power `M ^ n` of a primitive matrix on a nonempty finite type is
strictly positive. -/
theorem rowSum_pow_pos_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPrimitive) (b : ι) (n : ℕ) :
    0 < ∑ c, (M ^ n) b c := by
  have hrow1 : ∀ i : ι, ∃ j : ι, 0 < M i j := by
    intro i
    obtain ⟨k, hk, hpos⟩ := hM.exists_pos_pow
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hij := hpos i j₀
    rw [show k = 1 + (k - 1) by omega, pow_add, pow_one, Matrix.mul_apply] at hij
    by_contra! hall
    have hzero : ∑ x, M i x * (M ^ (k - 1)) x j₀ ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hall x) (nonneg_pow_of_nonneg hM.nonneg (k - 1) x j₀)
    linarith
  have hpow_ex : ∀ (r : ℕ) (i : ι), ∃ j : ι, 0 < (M ^ r) i j := by
    intro r
    induction r with
    | zero => exact fun i ↦ ⟨i, by simp⟩
    | succ r ih =>
      intro i
      obtain ⟨l, hl⟩ := ih i; obtain ⟨j, hj⟩ := hrow1 l
      refine ⟨j, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun x _ ↦ mul_nonneg (nonneg_pow_of_nonneg hM.nonneg r i x) (hM.nonneg x j))
        ⟨l, Finset.mem_univ l, mul_pos hl hj⟩
  obtain ⟨c₀, hc₀⟩ := hpow_ex n b
  exact Finset.sum_pos' (fun c _ ↦ nonneg_pow_of_nonneg hM.nonneg n b c)
    ⟨c₀, Finset.mem_univ c₀, hc₀⟩

/-- Projective row-ratio convergence for a primitive matrix: for every row `b` and weight `f`,
`(∑ c, (M ^ n) b c * f c) / (∑ c, (M ^ n) b c)` converges to `∑ c, w c * f c`. -/
theorem tendsto_weighted_rowRatio_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsPrimitive) {w : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hw_eig : w ᵥ* M = M.perronRoot • w)
    (b : ι) (f : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ c, (M ^ n) b c * f c) / (∑ c, (M ^ n) b c))
      atTop (𝓝 (∑ c, w c * f c)) := by
  obtain ⟨u, v, hρ, hu, hv, _, _, hvM, hlim⟩ := Matrix.exists_perronProjection_of_isPrimitive hM
  let s : ℝ := ∑ c, v c
  have hs_pos : 0 < s := Finset.sum_pos (fun c _ ↦ hv c) Finset.univ_nonempty
  have hw_eq : w = s⁻¹ • v :=
    eq_of_perronLeftVec hM hw_pos hw_sum hw_eig
      (fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv i))
      (by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs_pos.ne')
      (by rw [Matrix.smul_vecMul, hvM, smul_comm])
  have hentry : ∀ c : ι,
      Tendsto (fun n : ℕ ↦ M.perronRoot⁻¹ ^ n * (M ^ n) b c) atTop (𝓝 (u b * v c)) := by
    intro c
    simpa [Matrix.vecMulVec_apply] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim b)) c
  have hnum :=
    tendsto_sum_finset Finset.univ fun c _ ↦ (hentry c).mul (tendsto_const_nhds (x := f c))
  have hden := tendsto_sum_finset Finset.univ fun c _ ↦ hentry c
  have hden_lim_ne : (∑ c, u b * v c) ≠ 0 := by
    rw [← Finset.mul_sum]; exact (mul_pos (hu b) hs_pos).ne'
  have hquot := hnum.div hden hden_lim_ne
  have hlim_eq : (∑ c, (u b * v c) * f c) / (∑ c, u b * v c) = ∑ c, w c * f c := by
    have h1 : (∑ c, (u b * v c) * f c) = u b * ∑ c, v c * f c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    have h2 : (∑ c, u b * v c) = u b * s := (Finset.mul_sum _ _ _).symm
    rw [h1, h2, mul_div_mul_left _ _ (hu b).ne', hw_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hlim_eq] at hquot
  refine hquot.congr fun n ↦ ?_
  change (∑ c, (M.perronRoot⁻¹ ^ n * (M ^ n) b c) * f c) /
      (∑ c, M.perronRoot⁻¹ ^ n * (M ^ n) b c) =
    (∑ c, (M ^ n) b c * f c) / (∑ c, (M ^ n) b c)
  have hscale : M.perronRoot⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hρ.ne')
  have hn1 : (∑ c, (M.perronRoot⁻¹ ^ n * (M ^ n) b c) * f c) =
      M.perronRoot⁻¹ ^ n * ∑ c, (M ^ n) b c * f c := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hd1 : (∑ c, M.perronRoot⁻¹ ^ n * (M ^ n) b c) =
      M.perronRoot⁻¹ ^ n * ∑ c, (M ^ n) b c := (Finset.mul_sum _ _ _).symm
  rw [hn1, hd1, mul_div_mul_left _ _ hscale]

/-- Matrix powers commute with symmetric equivalence reindexing. -/
theorem reindex_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) (n : ℕ) :
    Matrix.reindex e e (M ^ n) = (Matrix.reindex e e M) ^ n := by
  induction n with
  | zero => ext x y; simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]; ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (e.symm.sum_comp fun z ↦ (M ^ n) (e.symm x) z * M z (e.symm y)).symm

/-- Primitivity is invariant under symmetric equivalence reindexing. -/
theorem isPrimitive_reindex_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.reindex e e M).IsPrimitive ↔ M.IsPrimitive := by
  constructor
  · intro h
    refine ⟨fun i j ↦ by simpa using h.nonneg (e i) (e j), ?_⟩
    obtain ⟨k, hk, hpos⟩ := h.exists_pos_pow
    refine ⟨k, hk, fun i j ↦ ?_⟩
    have hij := hpos (e i) (e j); rw [← reindex_pow] at hij; simpa using hij
  · intro h
    refine ⟨fun x y ↦ h.nonneg (e.symm x) (e.symm y), ?_⟩
    obtain ⟨k, hk, hpos⟩ := h.exists_pos_pow
    refine ⟨k, hk, fun x y ↦ ?_⟩
    rw [← reindex_pow]; exact hpos (e.symm x) (e.symm y)

/-- Transporting a normalized positive left Perron eigenvector along `e : ι ≃ κ` preserves the
Perron root and yields the unique normalized positive left Perron eigenvector of the reindexed
matrix. -/
theorem perronRoot_and_vec_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty ι] (e : ι ≃ κ) {M : Matrix ι ι ℝ}
    (hM : M.IsPrimitive) {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hw_eig : w ᵥ* M = M.perronRoot • w) :
    (Matrix.reindex e e M).perronRoot = M.perronRoot ∧
      (∀ x, 0 < w (e.symm x)) ∧
      (∑ x, w (e.symm x) = 1) ∧
      (fun x ↦ w (e.symm x)) ᵥ* Matrix.reindex e e M =
        (Matrix.reindex e e M).perronRoot • (fun x ↦ w (e.symm x)) := by
  classical
  let _ : Nonempty κ := Nonempty.map e ‹Nonempty ι›
  have hM' : (Matrix.reindex e e M).IsPrimitive := (isPrimitive_reindex_iff e M).mpr hM
  obtain ⟨_, _, hρ, _, _, _, _, _, _⟩ := Matrix.exists_perronProjection_of_isPrimitive hM
  have hw'_pos : ∀ x : κ, 0 < w (e.symm x) := fun x ↦ hw_pos (e.symm x)
  have hw'_sum : ∑ x : κ, w (e.symm x) = 1 := by rw [e.symm.sum_comp]; exact hw_sum
  have hw'_eig0 : (fun x ↦ w (e.symm x)) ᵥ* Matrix.reindex e e M =
      M.perronRoot • (fun x ↦ w (e.symm x)) := by
    ext y
    simp only [Matrix.vecMul, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [e.symm.sum_comp fun i ↦ w i * M i (e.symm y)]
    simpa [Matrix.vecMul, dotProduct] using congrFun hw_eig (e.symm y)
  have hmulT : (Matrix.reindex e e M)ᵀ *ᵥ (fun x ↦ w (e.symm x)) =
      M.perronRoot • (fun x ↦ w (e.symm x)) := by rwa [Matrix.mulVec_transpose]
  have hroot : (Matrix.reindex e e M).perronRoot = M.perronRoot := by
    rw [← Matrix.perronRoot_transpose]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hM'.transpose.isIrreducible hρ.le
      hw'_pos hmulT
  exact ⟨hroot, hw'_pos, hw'_sum, hroot ▸ hw'_eig0⟩

/-- If `S` is a `1`-spread model on a nonempty finite alphabet `B` whose `\xi`-matrix is
primitive, then every `b : B` is the root of a unique pattern in `S`. -/
theorem IsSpreadModel.rootBijective_of_isPrimitive {d : ℕ} {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] {S : Finset (TreePattern d 1 B)}
    (hS : IsSpreadModel 1 S) (hprim : (xiMatrix S).IsPrimitive) :
    RootBijective S := by
  intro c
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨k, hk, hpos⟩ := hprim.exists_pos_pow
  have hbc := hpos b₀ c
  rw [show k = (k - 1) + 1 by omega, pow_add, pow_one, Matrix.mul_apply] at hbc
  have hex_b : ∃ b₁ : B, 0 < xiMatrix S b₁ c := by
    by_contra! hall
    have hle : ∑ x, (xiMatrix S ^ (k - 1)) b₀ x * xiMatrix S x c ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (nonneg_pow_of_nonneg hprim.nonneg (k - 1) b₀ x) (hall x)
    linarith
  obtain ⟨b₁, hb₁⟩ := hex_b
  rw [xiMatrix_def] at hb₁
  have hex_p : ∃ p ∈ S, ∃ i : Fin d, p.label (FreeMonoid.of i) = some c := by
    by_contra! hno
    have hzero : (∑ p ∈ S, if p.root = b₁ then
        ((Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some c).card : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      split_ifs
      · have hemp : (Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some c) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ ↦ hno p hp i
        simp [hemp]
      · rfl
    linarith
  obtain ⟨p, hpS, i, hpi⟩ := hex_p
  have hi : (p.label (FreeMonoid.of i)).isSome := by simp [hpi]
  obtain ⟨q, ⟨hqS, hqtr⟩, hq_uniq⟩ := hS.2 p hpS i hi
  have hqr : q.root = c := by
    have hroot := congrArg (fun t : TreePattern d 0 B ↦ some t.root) hqtr
    simp only [TreePattern.truncate_root, TreePattern.subpattern_root_eq, hpi,
      Option.some.injEq] at hroot
    exact hroot
  refine ⟨q, ⟨hqS, hqr⟩, fun r ⟨hrS, hrr⟩ ↦ hq_uniq r ⟨hrS, TreePattern.ext_zero ?_⟩⟩
  rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq, hpi, hrr]

end PerronRatios

/-! ### `1`-spread models and `0`-block codes -/

section OneSpreadZeroBlock

private lemma suppOn_eq_filter {d : ℕ} {A : Type*} (τ : FreeMonoid (Fin d) → Option A)
    (F : Finset (FreeMonoid (Fin d))) : suppOn τ F = F.filter fun g ↦ (τ g).isSome := by rfl

private lemma inducedInf_eq_map {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (g : FreeMonoid (Fin d)) :
    inducedInf S p g = (inducedWalk S p g).map TreePattern.root := by rfl

private lemma kBlockMap_eq_dite {d k : ℕ} {B A : Type*} (Φk : TreePattern d k B → A)
    (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome)
    (g : FreeMonoid (Fin d)) :
    kBlockMap Φk τ hclosed g =
      if hh : (τ g).isSome then some (Φk (infSubpattern τ hclosed g hh k)) else none := by rfl

private lemma spreadRateRatio_eq {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (p : TreePattern d m B) (a : B) (k : ℕ → ℕ) (n : ℕ) :
    spreadRateRatio S p a k n =
      (occCount (inducedInf S p) (deltaAnnulus d (partialSum k n) (partialSum k (n + 1))) a : ℝ) /
        ((suppOn (inducedInf S p)
          (deltaAnnulus d (partialSum k n) (partialSum k (n + 1)))).card : ℝ) := by rfl

private lemma projectedSpreadRateRatio_eq {d m : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φ : B → A) (p : TreePattern d m B) (a : A)
    (k : ℕ → ℕ) (n : ℕ) :
    projectedSpreadRateRatio S Φ p a k n =
      (occCount (projectedTree Φ (inducedInf S p))
          (deltaAnnulus d (partialSum k n) (partialSum k (n + 1))) a : ℝ) /
        ((suppOn (projectedTree Φ (inducedInf S p))
          (deltaAnnulus d (partialSum k n) (partialSum k (n + 1)))).card : ℝ) := by rfl

private lemma occCount_deltaAnnulus_eq_sum_sigmaShell {d : ℕ} {A : Type*} [DecidableEq A]
    (τ : FreeMonoid (Fin d) → Option A) (m n : ℕ) (a : A) :
    occCount τ (deltaAnnulus d m n) a =
      ∑ r ∈ Finset.Ico m n, occCount τ (sigmaShell d r) a := by
  classical
  simp only [occCount_def]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico m n) : Set ℕ)
      (fun r ↦ (sigmaShell d r).filter fun g ↦ τ g = some a) := fun r _ s _ hrs ↦
    Finset.disjoint_left.mpr fun g hgr hgs ↦
      hrs ((mem_sigmaShell.mp (Finset.mem_filter.mp hgr).1).symm.trans
        (mem_sigmaShell.mp (Finset.mem_filter.mp hgs).1))
  have hfilt : ((deltaAnnulus d m n).filter fun g ↦ τ g = some a) =
      (Finset.Ico m n).disjiUnion (fun r ↦ (sigmaShell d r).filter fun g ↦ τ g = some a)
        hdisj := by
    ext g
    simp only [Finset.mem_filter, mem_deltaAnnulus, Finset.mem_disjiUnion, Finset.mem_Ico,
      mem_sigmaShell]
    exact ⟨fun ⟨⟨hm, hn⟩, hτ⟩ ↦ ⟨wordLen g, ⟨hm, hn⟩, rfl, hτ⟩,
      fun ⟨_, ⟨hm, hn⟩, hlen, hτ⟩ ↦ ⟨hlen ▸ ⟨hm, hn⟩, hτ⟩⟩
  rw [hfilt, Finset.card_disjiUnion]

private lemma card_suppOn_deltaAnnulus_eq_sum_sigmaShell {d : ℕ} {A : Type*}
    (τ : FreeMonoid (Fin d) → Option A) (m n : ℕ) :
    (suppOn τ (deltaAnnulus d m n)).card =
      ∑ r ∈ Finset.Ico m n, (suppOn τ (sigmaShell d r)).card := by
  classical
  simp_rw [suppOn_eq_filter]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico m n) : Set ℕ)
      (fun r ↦ (sigmaShell d r).filter fun g ↦ (τ g).isSome) := fun r _ s _ hrs ↦
    Finset.disjoint_left.mpr fun g hgr hgs ↦
      hrs ((mem_sigmaShell.mp (Finset.mem_filter.mp hgr).1).symm.trans
        (mem_sigmaShell.mp (Finset.mem_filter.mp hgs).1))
  have hfilt : ((deltaAnnulus d m n).filter fun g ↦ (τ g).isSome) =
      (Finset.Ico m n).disjiUnion (fun r ↦ (sigmaShell d r).filter fun g ↦ (τ g).isSome)
        hdisj := by
    ext g
    simp only [Finset.mem_filter, mem_deltaAnnulus, Finset.mem_disjiUnion, Finset.mem_Ico,
      mem_sigmaShell]
    exact ⟨fun ⟨⟨hm, hn⟩, hτ⟩ ↦ ⟨wordLen g, ⟨hm, hn⟩, rfl, hτ⟩,
      fun ⟨_, ⟨hm, hn⟩, hlen, hτ⟩ ↦ ⟨hlen ▸ ⟨hm, hn⟩, hτ⟩⟩
  rw [hfilt, Finset.card_disjiUnion]

/-- Spread rate formula for a primitive `1`-spread model: for any `p ∈ S` and hidden symbol
`c : B`, the spread rate of `c` in `\tau_p^\infty` equals `w c`, independent of `p`. -/
theorem hasSpreadRate_oneSpread {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S)
    (hprim : (xiMatrix S).IsPrimitive) {w : B → ℝ}
    (hw_pos : ∀ b, 0 < w b) (hw_sum : ∑ b, w b = 1)
    (hw_eig : w ᵥ* xiMatrix S = (xiMatrix S).perronRoot • w)
    {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d 1 B} (hp : p ∈ S) (c : B) :
    HasSpreadRate S p c kseq (w c) := by
  let _ : Nonempty B := ⟨p.root⟩
  have hInj : RootInjective S := (hS.rootBijective_of_isPrimitive hprim).rootInjective
  have hshell_lim : Tendsto (fun r : ℕ ↦
      (xiMatrix S ^ r) p.root c / ∑ b : B, (xiMatrix S ^ r) p.root b) atTop (𝓝 (w c)) := by
    have h1 := tendsto_weighted_rowRatio_of_isPrimitive hprim hw_pos hw_sum hw_eig p.root
      (fun b ↦ if b = c then 1 else 0)
    have hnum : ∀ r : ℕ, (∑ b : B, (xiMatrix S ^ r) p.root b * (if b = c then 1 else 0)) =
        (xiMatrix S ^ r) p.root c := fun r ↦ by simp
    have hlim : (∑ b : B, w b * (if b = c then 1 else 0)) = w c := by simp
    simpa only [hnum, hlim] using h1
  have hwin := tendsto_windowSum_div_windowSum
    (rowSum_pow_pos_of_isPrimitive hprim p.root) hshell_lim hk
  change Tendsto (spreadRateRatio S p c kseq) atTop (𝓝 (w c))
  refine hwin.congr fun n ↦ ?_
  rw [spreadRateRatio_eq, occCount_deltaAnnulus_eq_sum_sigmaShell,
    card_suppOn_deltaAnnulus_eq_sum_sigmaShell, Nat.cast_sum, Nat.cast_sum]
  congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ xiMatrix_pow_apply_eq_occCount hS hInj hp c r
  · exact Finset.sum_congr rfl fun r _ ↦ xiMatrix_pow_rowSum_eq_card_suppOn hS hInj hp r

/-- Projected spread rate formula for a primitive `1`-spread model and `0`-block code `\Phi`,
establishing both the matrix-power quotient limit and `HasProjectedSpreadRate`. -/
theorem hasProjectedSpreadRate_oneSpread_zeroBlock {d : ℕ} {B A : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S)
    (hprim : (xiMatrix S).IsPrimitive) {w : B → ℝ}
    (hw_pos : ∀ b, 0 < w b) (hw_sum : ∑ b, w b = 1)
    (hw_eig : w ᵥ* xiMatrix S = (xiMatrix S).perronRoot • w)
    (Φ : B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d 1 B} (hp : p ∈ S) (a : A) :
    Tendsto (fun n : ℕ ↦
        ((Pi.single p.root (1 : ℝ) ᵥ* xiMatrix S ^ n) ⬝ᵥ (fun c : B ↦ if Φ c = a then 1 else 0)) /
          ((Pi.single p.root (1 : ℝ) ᵥ* xiMatrix S ^ n) ⬝ᵥ (1 : B → ℝ)))
      atTop (𝓝 (∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a), w c)) ∧
      HasProjectedSpreadRate S Φ p a kseq
        (∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a), w c) := by
  let _ : Nonempty B := ⟨p.root⟩
  have hInj : RootInjective S := (hS.rootBijective_of_isPrimitive hprim).rootInjective
  have hmat : Tendsto (fun n : ℕ ↦
      (∑ c : B, (xiMatrix S ^ n) p.root c * (if Φ c = a then 1 else 0)) /
        (∑ c : B, (xiMatrix S ^ n) p.root c))
      atTop (𝓝 (∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a), w c)) := by
    have h1 := tendsto_weighted_rowRatio_of_isPrimitive hprim hw_pos hw_sum hw_eig p.root
      (fun c ↦ if Φ c = a then 1 else 0)
    have hlim : (∑ c : B, w c * (if Φ c = a then 1 else 0)) =
        ∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a), w c := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
    rwa [hlim] at h1
  have hsingle_vecMul : ∀ (n : ℕ) (c : B),
      (Pi.single p.root (1 : ℝ) ᵥ* xiMatrix S ^ n) c = (xiMatrix S ^ n) p.root c := fun n c ↦ by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hvec_num : ∀ n : ℕ,
      (Pi.single p.root (1 : ℝ) ᵥ* xiMatrix S ^ n) ⬝ᵥ (fun c : B ↦ if Φ c = a then 1 else 0) =
        ∑ c : B, (xiMatrix S ^ n) p.root c * (if Φ c = a then 1 else 0) := fun n ↦ by
    simp [dotProduct, hsingle_vecMul]
  have hvec_den : ∀ n : ℕ,
      (Pi.single p.root (1 : ℝ) ᵥ* xiMatrix S ^ n) ⬝ᵥ (1 : B → ℝ) =
        ∑ c : B, (xiMatrix S ^ n) p.root c := fun n ↦ by
    simp [dotProduct, hsingle_vecMul]
  refine ⟨hmat.congr fun n ↦ by rw [hvec_num, hvec_den], ?_⟩
  have hwin := tendsto_windowSum_div_windowSum
    (rowSum_pow_pos_of_isPrimitive hprim p.root) hmat hk
  change Tendsto (projectedSpreadRateRatio S Φ p a kseq)
    atTop (𝓝 (∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a), w c))
  have hproj_eq : projectedTree Φ (inducedInf S p) = fun g ↦ (inducedInf S p g).map Φ :=
    funext (projectedTree_apply Φ (inducedInf S p))
  refine hwin.congr fun n ↦ ?_
  rw [projectedSpreadRateRatio_eq, hproj_eq, occCount_deltaAnnulus_eq_sum_sigmaShell,
    card_suppOn_deltaAnnulus_eq_sum_sigmaShell, Nat.cast_sum, Nat.cast_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [occCount_map, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← xiMatrix_pow_apply_eq_occCount hS hInj hp c r]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [card_suppOn_map, ← xiMatrix_pow_rowSum_eq_card_suppOn hS hInj hp r]

end OneSpreadZeroBlock

/-! ### Finset-alphabet restriction and projection reductions for `1`-spread models -/

section FinsetOneSpread

private def optionRestrict {C : Type*} {C₀ : Finset C} (o : Option C)
    (ho : ∀ c, o = some c → c ∈ C₀) : Option ↥C₀ :=
  match o, ho with
  | none, _ => none
  | some c, ho => some ⟨c, ho c rfl⟩

private lemma optionRestrict_map_val {C : Type*} {C₀ : Finset C} (o : Option C)
    (ho : ∀ c, o = some c → c ∈ C₀) : (optionRestrict o ho).map Subtype.val = o := by
  cases o <;> rfl

private lemma optionRestrict_eq_none_iff {C : Type*} {C₀ : Finset C} (o : Option C)
    (ho : ∀ c, o = some c → c ∈ C₀) : optionRestrict o ho = none ↔ o = none := by
  cases o <;> simp [optionRestrict]

private lemma optionRestrict_eq_some_iff {C : Type*} {C₀ : Finset C} (o : Option C)
    (ho : ∀ c, o = some c → c ∈ C₀) (y : ↥C₀) :
    optionRestrict o ho = some y ↔ o = some y.1 := by
  cases o <;> simp [optionRestrict, Subtype.ext_iff]

private def restrictOnePattern {d : ℕ} {C : Type*} {C₀ : Finset C}
    (p : TreePattern d 1 C) (hr : p.root ∈ C₀)
    (hc : ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀) :
    TreePattern d 1 ↥C₀ :=
  TreePattern.ofChildren ⟨p.root, hr⟩ fun i ↦ optionRestrict (p.label (FreeMonoid.of i)) (hc i)

private lemma restrictOnePattern_map_val {d : ℕ} {C : Type*} {C₀ : Finset C}
    (p : TreePattern d 1 C) (hr : p.root ∈ C₀)
    (hc : ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀) :
    (restrictOnePattern p hr hc).map Subtype.val = p := by
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  have hglen : wordLen g ≤ 1 := mem_deltaLe.mp hg
  cases hgl : g.toList with
  | nil =>
    have hg1 : g = 1 := FreeMonoid.ext_iff.mpr hgl
    subst hg1; simp [restrictOnePattern]
  | cons i l =>
    have hl0 : l = [] := by
      have : (i :: l).length ≤ 1 := by simpa [wordLen_def, hgl] using hglen
      cases l with | nil => rfl | cons _ _ => simp at this
    have hgi : g = FreeMonoid.of i := FreeMonoid.ext_iff.mpr (by simp [hgl, hl0])
    subst hgi
    rw [TreePattern.map_label, restrictOnePattern, TreePattern.ofChildren_of,
      optionRestrict_map_val]

private lemma eq_of_restrictOnePattern_eq {d : ℕ} {C : Type*} {C₀ : Finset C}
    {p₁ p₂ : TreePattern d 1 C} {hr₁ : p₁.root ∈ C₀}
    {hc₁ : ∀ i : Fin d, ∀ c : C, p₁.label (FreeMonoid.of i) = some c → c ∈ C₀}
    {hr₂ : p₂.root ∈ C₀}
    {hc₂ : ∀ i : Fin d, ∀ c : C, p₂.label (FreeMonoid.of i) = some c → c ∈ C₀}
    (h : restrictOnePattern p₁ hr₁ hc₁ = restrictOnePattern p₂ hr₂ hc₂) : p₁ = p₂ := by
  have hm := congrArg (TreePattern.map Subtype.val) h
  rwa [restrictOnePattern_map_val, restrictOnePattern_map_val] at hm

private def restrictOneSpread {d : ℕ} {C : Type*} [DecidableEq C]
    (S' : Finset (TreePattern d 1 C)) (C₀ : Finset C)
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀) :
    Finset (TreePattern d 1 ↥C₀) :=
  S'.attach.image fun q ↦ restrictOnePattern q.1 (hr q.1 q.2) (hc q.1 q.2)

private lemma xiMatrix_restrictOneSpread {d : ℕ} {C : Type*} [DecidableEq C]
    (S' : Finset (TreePattern d 1 C)) (C₀ : Finset C)
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀) :
    xiMatrix (restrictOneSpread S' C₀ hr hc) =
      Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1 := by
  ext x y
  rw [xiMatrix_def, Matrix.of_apply, xiMatrix_def]
  dsimp only [restrictOneSpread]
  rw [Finset.sum_image fun a _ b _ hab ↦ Subtype.ext (eq_of_restrictOnePattern_eq hab)]
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans (Finset.sum_attach S' fun p ↦
    if p.root = x.1 then
      ((Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some y.1).card : ℝ)
    else 0)
  have hroot : (restrictOnePattern q.1 (hr q.1 q.2) (hc q.1 q.2)).root = x ↔ q.1.root = x.1 := by
    simp [restrictOnePattern, Subtype.ext_iff]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦
      (restrictOnePattern q.1 (hr q.1 q.2) (hc q.1 q.2)).label (FreeMonoid.of i) = some y) =
      (Finset.univ.filter fun i : Fin d ↦ q.1.label (FreeMonoid.of i) = some y.1) := by
    ext i
    simp [restrictOnePattern, optionRestrict_eq_some_iff]
  simp only [hroot, hfilt]

private lemma isSpreadModel_restrictOneSpread {d : ℕ} {C : Type*} [DecidableEq C]
    {S' : Finset (TreePattern d 1 C)} {C₀ : Finset C} (hS' : IsSpreadModel 1 S')
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀) :
    IsSpreadModel 1 (restrictOneSpread S' C₀ hr hc) := by
  refine ⟨le_rfl, fun p_sub hp_sub i hi_sub ↦ ?_⟩
  rcases Finset.mem_image.mp hp_sub with ⟨⟨p, hpS⟩, _, rfl⟩
  have hval := congrArg (fun t ↦ t.label (FreeMonoid.of i))
    (restrictOnePattern_map_val p (hr p hpS) (hc p hpS))
  have hi : (p.label (FreeMonoid.of i)).isSome := by
    rw [← hval, TreePattern.map_label, Option.isSome_map]; exact hi_sub
  obtain ⟨q, ⟨hqS, hqtr⟩, hq_uniq⟩ := hS'.2 p hpS i hi
  let q_sub := restrictOnePattern q (hr q hqS) (hc q hqS)
  have hqr : some q.root = p.label (FreeMonoid.of i) := by
    have h0 := congrArg (fun t ↦ some t.root) hqtr
    simpa [TreePattern.truncate_root, TreePattern.subpattern_root_eq] using h0
  have hmatch : q_sub.truncate 0 =
      (restrictOnePattern p (hr p hpS) (hc p hpS)).subpattern (FreeMonoid.of i) hi_sub 0 := by
    refine TreePattern.ext_zero ?_
    rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq]
    have h1 := hval
    rw [TreePattern.map_label, ← hqr] at h1
    cases hsub : (restrictOnePattern p (hr p hpS) (hc p hpS)).label (FreeMonoid.of i) with
    | none => rw [hsub] at h1; simp at h1
    | some y =>
      rw [hsub] at h1; simp only [Option.map_some, Option.some.injEq] at h1
      simp [q_sub, restrictOnePattern, Subtype.ext_iff, h1]
  refine ⟨q_sub, ⟨Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨q, hqS⟩), hmatch⟩, ?_⟩
  rintro r_sub ⟨hr_sub, hrm⟩
  rcases Finset.mem_image.mp hr_sub with ⟨⟨r, hrS⟩, _, rfl⟩
  have hrr : r.truncate 0 = p.subpattern (FreeMonoid.of i) hi 0 := by
    refine TreePattern.ext_zero ?_
    have h0 := congrArg (fun t ↦ (some t.root).map Subtype.val) (hrm.trans hmatch.symm)
    simp only [TreePattern.truncate_root, Option.map_some, restrictOnePattern,
      TreePattern.ofChildren_root, Option.some.injEq] at h0
    have hq0 := congrArg TreePattern.root hqtr
    simpa [TreePattern.truncate_root] using h0.trans hq0
  have hrq : r = q := hq_uniq r ⟨hrS, hrr⟩
  subst hrq; rfl

private lemma inducedInf_restrictOneSpread {d : ℕ} {C : Type*} [DecidableEq C]
    {S' : Finset (TreePattern d 1 C)} {C₀ : Finset C} (hS' : IsSpreadModel 1 S')
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀)
    {p : TreePattern d 1 C} (hp : p ∈ S') (g : FreeMonoid (Fin d)) :
    (inducedInf (restrictOneSpread S' C₀ hr hc)
        (restrictOnePattern p (hr p hp) (hc p hp)) g).map Subtype.val =
      inducedInf S' p g := by
  have h1 := isSpreadModel_restrictOneSpread hS' hr hc
  have aux : ∀ (l : List (Fin d)) (p : TreePattern d 1 C) (hp : p ∈ S'),
      ((inducedWalkList (restrictOneSpread S' C₀ hr hc)
        (restrictOnePattern p (hr p hp) (hc p hp)) l).map TreePattern.root).map Subtype.val =
        (inducedWalkList S' p l).map TreePattern.root := by
    intro l
    induction l with
    | nil =>
      intro p hp
      change ((some (restrictOnePattern p (hr p hp) (hc p hp))).map TreePattern.root).map
        Subtype.val = (some p).map TreePattern.root
      simp [restrictOnePattern]
    | cons i l ih =>
      intro p hp
      change (((inducedStep (restrictOneSpread S' C₀ hr hc)
          (restrictOnePattern p (hr p hp) (hc p hp)) i).bind _).map TreePattern.root).map
          Subtype.val = ((inducedStep S' p i).bind _).map TreePattern.root
      cases hstep : inducedStep S' p i with
      | none =>
        have hnone := (inducedStep_eq_none_iff hS' hp i).mp hstep
        have hnone' : inducedStep (restrictOneSpread S' C₀ hr hc)
            (restrictOnePattern p (hr p hp) (hc p hp)) i = none := by
          rw [inducedStep_eq_none_iff h1
            (Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨p, hp⟩))]
          simp [restrictOnePattern, optionRestrict_eq_none_iff, hnone]
        rw [hnone']; rfl
      | some q =>
        obtain ⟨hqS, hlab⟩ := (inducedStep_one_eq_some_iff hS' hp i).mp hstep
        have hstep' : inducedStep (restrictOneSpread S' C₀ hr hc)
            (restrictOnePattern p (hr p hp) (hc p hp)) i =
            some (restrictOnePattern q (hr q hqS) (hc q hqS)) := by
          rw [inducedStep_one_eq_some_iff h1
            (Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨p, hp⟩))]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨q, hqS⟩), ?_⟩
          simp [restrictOnePattern, optionRestrict_eq_some_iff, hlab]
        rw [hstep']; exact ih q hqS
  exact aux g.toList p hp

/-- If `S'` is a nonempty `1`-spread model whose root and child labels lie in a finite subset `C₀`
and whose restricted `\xi`-matrix on `↥C₀` is primitive, then every `x ∈ C₀` is the root of a
unique pattern in `S'`. -/
theorem existsUnique_root_of_isPrimitive_finset {d : ℕ} {C : Type*} [DecidableEq C]
    {S' : Finset (TreePattern d 1 C)} {C₀ : Finset C} (hS' : IsSpreadModel 1 S')
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀)
    (hSne : S'.Nonempty)
    (hprim : (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1).IsPrimitive) :
    ∀ x ∈ C₀, ∃! p ∈ S', p.root = x := by
  obtain ⟨p₀, hp₀⟩ := hSne
  let _ : Nonempty ↥C₀ := ⟨⟨p₀.root, hr p₀ hp₀⟩⟩
  have hprim_sub : (xiMatrix (restrictOneSpread S' C₀ hr hc)).IsPrimitive :=
    (xiMatrix_restrictOneSpread S' C₀ hr hc).symm ▸ hprim
  have hBij := (isSpreadModel_restrictOneSpread hS' hr hc).rootBijective_of_isPrimitive hprim_sub
  intro x hx
  obtain ⟨q_sub, ⟨hq_sub, hqr⟩, hq_uniq⟩ := hBij ⟨x, hx⟩
  rcases Finset.mem_image.mp hq_sub with ⟨⟨q, hqS⟩, _, rfl⟩
  have hqx : q.root = x := by simpa [restrictOnePattern, Subtype.ext_iff] using hqr
  refine ⟨q, ⟨hqS, hqx⟩, fun r ⟨hrS, hrx⟩ ↦ ?_⟩
  have heq := hq_uniq (restrictOnePattern r (hr r hrS) (hc r hrS))
    ⟨Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨r, hrS⟩),
      by simp [restrictOnePattern, hrx]⟩
  exact eq_of_restrictOnePattern_eq heq

/-- Spread-rate formula for a `1`-spread model `S'` whose root and child labels lie in a finite
subset `C₀` with primitive restricted `\xi`-matrix on `↥C₀`. -/
theorem hasSpreadRate_of_isPrimitive_finset {d : ℕ} {C : Type*} [DecidableEq C]
    {S' : Finset (TreePattern d 1 C)} {C₀ : Finset C} (hS' : IsSpreadModel 1 S')
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀)
    (hprim : (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1).IsPrimitive)
    {w : ↥C₀ → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1) =
      (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1).perronRoot • w)
    {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d 1 C} (hp : p ∈ S') (x : ↥C₀) :
    HasSpreadRate S' p x.1 kseq (w x) := by
  have hxi := xiMatrix_restrictOneSpread S' C₀ hr hc
  have hprim_sub : (xiMatrix (restrictOneSpread S' C₀ hr hc)).IsPrimitive := hxi.symm ▸ hprim
  have h1 := isSpreadModel_restrictOneSpread hS' hr hc
  have hw_eig_sub : w ᵥ* xiMatrix (restrictOneSpread S' C₀ hr hc) =
      (xiMatrix (restrictOneSpread S' C₀ hr hc)).perronRoot • w := hxi.symm ▸ hw_eig
  let p_sub := restrictOnePattern p (hr p hp) (hc p hp)
  have hp_sub : p_sub ∈ restrictOneSpread S' C₀ hr hc :=
    Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨p, hp⟩)
  have hbase := hasSpreadRate_oneSpread h1 hprim_sub hw_pos hw_sum hw_eig_sub hk hp_sub x
  change Tendsto (spreadRateRatio S' p x.1 kseq) atTop (𝓝 (w x))
  have htau : ∀ g,
      (inducedInf (restrictOneSpread S' C₀ hr hc) p_sub g).map Subtype.val =
        inducedInf S' p g := inducedInf_restrictOneSpread hS' hr hc hp
  refine hbase.congr fun n ↦ ?_
  rw [spreadRateRatio_eq, spreadRateRatio_eq]
  congr 2
  · simp only [occCount_def]; congr 1; ext g
    simp only [Finset.mem_filter, ← htau g]
    cases inducedInf (restrictOneSpread S' C₀ hr hc) p_sub g with
    | none => simp
    | some y => simp only [Option.map_some, Option.some.injEq, Subtype.ext_iff]
  · rw [suppOn_eq_filter, suppOn_eq_filter]; congr 1; ext g
    simp only [Finset.mem_filter, ← htau g, Option.isSome_map]

/-- Projected `0`-block spread-rate formula for a `1`-spread model `S'` whose root and child labels
lie in a finite subset `C₀` with primitive restricted `\xi`-matrix on `↥C₀`. -/
theorem hasProjectedSpreadRate_of_isPrimitive_finset {d : ℕ} {C A : Type*}
    [DecidableEq C] [DecidableEq A]
    {S' : Finset (TreePattern d 1 C)} {C₀ : Finset C} (hS' : IsSpreadModel 1 S')
    (hr : ∀ p ∈ S', p.root ∈ C₀)
    (hc : ∀ p ∈ S', ∀ i : Fin d, ∀ c : C, p.label (FreeMonoid.of i) = some c → c ∈ C₀)
    (hprim : (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1).IsPrimitive)
    {w : ↥C₀ → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1) =
      (Matrix.of fun x y : ↥C₀ ↦ xiMatrix S' x.1 y.1).perronRoot • w)
    (Φ : C → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d 1 C} (hp : p ∈ S') (a : A) :
    HasProjectedSpreadRate S' Φ p a kseq
      (∑ x ∈ Finset.univ.filter (fun x : ↥C₀ ↦ Φ x.1 = a), w x) := by
  have hxi := xiMatrix_restrictOneSpread S' C₀ hr hc
  have hprim_sub : (xiMatrix (restrictOneSpread S' C₀ hr hc)).IsPrimitive := hxi.symm ▸ hprim
  have h1 := isSpreadModel_restrictOneSpread hS' hr hc
  have hw_eig_sub : w ᵥ* xiMatrix (restrictOneSpread S' C₀ hr hc) =
      (xiMatrix (restrictOneSpread S' C₀ hr hc)).perronRoot • w := hxi.symm ▸ hw_eig
  let p_sub := restrictOnePattern p (hr p hp) (hc p hp)
  have hp_sub : p_sub ∈ restrictOneSpread S' C₀ hr hc :=
    Finset.mem_image_of_mem _ (Finset.mem_attach S' ⟨p, hp⟩)
  have hbase := (hasProjectedSpreadRate_oneSpread_zeroBlock h1 hprim_sub hw_pos hw_sum
    hw_eig_sub (fun x : ↥C₀ ↦ Φ x.1) hk hp_sub a).2
  change Tendsto (projectedSpreadRateRatio S' Φ p a kseq) atTop _
  refine hbase.congr fun n ↦ ?_
  have htree : projectedTree (fun x : ↥C₀ ↦ Φ x.1)
      (inducedInf (restrictOneSpread S' C₀ hr hc) p_sub) =
      projectedTree Φ (inducedInf S' p) := by
    ext g
    rw [projectedTree_apply, projectedTree_apply,
      ← inducedInf_restrictOneSpread hS' hr hc hp g, Option.map_map]
    rfl
  rw [projectedSpreadRateRatio_eq, projectedSpreadRateRatio_eq, htree]

private lemma occCount_projectedTree_of_mem_finset {d : ℕ} {C A : Type*}
    [DecidableEq C] [DecidableEq A] {C₀ : Finset C} (Φ : C → A)
    (τ : FreeMonoid (Fin d) → Option C) (hτ : ∀ g c, τ g = some c → c ∈ C₀)
    (F : Finset (FreeMonoid (Fin d))) (a : A) :
    occCount (projectedTree Φ τ) F a =
      ∑ c ∈ C₀.filter (fun c ↦ Φ c = a), occCount τ F c := by
  classical
  have hproj : projectedTree Φ τ = fun g ↦ (τ g).map Φ := funext (projectedTree_apply Φ τ)
  rw [hproj]; simp only [occCount_def]; rw [← Finset.card_biUnion]
  · congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hg, hmap⟩
      cases hτg : τ g with
      | none => simp [hτg] at hmap
      | some c =>
        simp only [hτg, Option.map_some, Option.some.injEq] at hmap
        exact ⟨c, ⟨hτ g c hτg, hmap⟩, hg, rfl⟩
    · rintro ⟨c, ⟨_, hc⟩, hg, hτg⟩
      exact ⟨hg, by simp [hτg, hc]⟩
  · intro c₁ _ c₂ _ hc
    exact Finset.disjoint_left.mpr fun g h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂
      exact hc (Option.some.inj (h₁.2.symm.trans h₂.2))

/-- If every label appearing in `inducedInf S' p'` belongs to a finite set `C₀` and each `c ∈ C₀`
has spread rate `r c`, then any `0`-block code `Φ` has projected spread rate
`∑ c ∈ C₀.filter (fun c ↦ Φ c = a), r c`. -/
theorem hasProjectedSpreadRate_of_mem_finset {d m : ℕ} {C A : Type*}
    [DecidableEq C] [DecidableEq A] {S' : Finset (TreePattern d m C)}
    {p' : TreePattern d m C} {C₀ : Finset C} {kseq : ℕ → ℕ} {r : C → ℝ}
    (hmem : ∀ g c, inducedInf S' p' g = some c → c ∈ C₀)
    (hrate : ∀ c ∈ C₀, HasSpreadRate S' p' c kseq (r c))
    (Φ : C → A) (a : A) :
    HasProjectedSpreadRate S' Φ p' a kseq (∑ c ∈ C₀.filter (fun c ↦ Φ c = a), r c) := by
  have hsum_tend := tendsto_sum_finset (C₀.filter fun c ↦ Φ c = a) fun c hc ↦
    hrate c (Finset.mem_filter.mp hc).1
  change Tendsto (projectedSpreadRateRatio S' Φ p' a kseq) atTop _
  have hproj_eq : projectedTree Φ (inducedInf S' p') = fun g ↦ (inducedInf S' p' g).map Φ :=
    funext (projectedTree_apply Φ _)
  refine hsum_tend.congr fun n ↦ ?_
  simp_rw [spreadRateRatio_eq]
  rw [projectedSpreadRateRatio_eq, ← Finset.sum_div,
    occCount_projectedTree_of_mem_finset Φ _ hmem, Nat.cast_sum]
  congr 1
  rw [hproj_eq, card_suppOn_map]

/-- Whenever `inducedInf S' p'` records the depth-`k` subpattern `inducedIter S q k` along the
induced walk of `(S, p)`, applying the `k`-block code `Φk` to `inducedInf S p` agrees pointwise
with `projectedTree Φk (inducedInf S' p')`. -/
theorem kBlockMap_eq_projectedTree_of_inducedInf_eq {d m m' k : ℕ} {B A : Type*}
    {S : Finset (TreePattern d m B)} {p : TreePattern d m B}
    {S' : Finset (TreePattern d m' (TreePattern d k B))}
    {p' : TreePattern d m' (TreePattern d k B)}
    (hτ : ∀ g, inducedInf S' p' g = (inducedWalk S p g).map fun q ↦ inducedIter S q k)
    (Φk : TreePattern d k B → A) (g : FreeMonoid (Fin d)) :
    kBlockMap Φk (inducedInf S p) (inducedInf_prefix_closed S p) g =
      projectedTree Φk (inducedInf S' p') g := by
  rw [projectedTree_apply, hτ g, kBlockMap_eq_dite]
  cases hwalk : inducedWalk S p g with
  | none =>
    have hnone : inducedInf S p g = none := by rw [inducedInf_eq_map, hwalk]; rfl
    simp [hnone]
  | some q =>
    have hsome : (inducedInf S p g).isSome = true := by rw [inducedInf_eq_map, hwalk]; rfl
    simp only [hsome, ↓reduceDIte, Option.map_some, Option.some.injEq]
    rw [infSubpattern_inducedInf S p g hwalk hsome k]

end FinsetOneSpread

/-! ### Worked `(m, k) = (1, 0)` three-type topological spread model -/

section Witness411

private lemma witnessP2_mem : witnessP2 ∈ witnessS411 :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- The `\xi`-matrix of the concrete three-type `1`-spread model `witnessS411`
(`p₁ = (a¹; a¹, a², b)`, `p₂ = (a²; a¹, a², b)`, `p₃ = (b; a¹, a²)`) equals `ex411Matrix`. -/
theorem witnessS411_xiMatrix_eq : xiMatrix witnessS411 = ex411Matrix := by
  have hInj := witnessS411_rootBijective.rootInjective
  have hp0 : witnessP0 ∈ witnessS411 := Finset.mem_insert_self _ _
  have hp1 : witnessP1 ∈ witnessS411 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc0 (k : Fin 3) : witnessP0.label (FreeMonoid.of k) = some k :=
    TreePattern.ofChildren_of 0 (fun i ↦ some i) k
  have hc1 (k : Fin 3) : witnessP1.label (FreeMonoid.of k) = some k :=
    TreePattern.ofChildren_of 1 (fun i ↦ some i) k
  have hc2 (k : Fin 3) :
      witnessP2.label (FreeMonoid.of k) = if k = 2 then none else some k :=
    TreePattern.ofChildren_of 2 (fun i ↦ if i = 2 then none else some i) k
  have hm : ex411Matrix = Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 0]] := rfl
  rw [hm]; ext i j; fin_cases i
  · change xiMatrix witnessS411 witnessP0.root j = _
    rw [xiMatrix_apply_of_rootInjective hInj hp0, Finset.card_filter, Fin.sum_univ_three]
    simp only [hc0]; fin_cases j <;> norm_num
  · change xiMatrix witnessS411 witnessP1.root j = _
    rw [xiMatrix_apply_of_rootInjective hInj hp1, Finset.card_filter, Fin.sum_univ_three]
    simp only [hc1]; fin_cases j <;> norm_num
  · change xiMatrix witnessS411 witnessP2.root j = _
    rw [xiMatrix_apply_of_rootInjective hInj witnessP2_mem, Finset.card_filter, Fin.sum_univ_three]
    simp only [hc2]; fin_cases j <;> norm_num

/-- Every hidden symbol `c : Fin 3` in `witnessS411` starting from `witnessP2` (`p₃ = (b; a¹, a²)`)
has spread rate `ex411Eigvec c` with respect to the unit window sequence `fun _ ↦ 1`. -/
theorem witnessS411_hasSpreadRate (c : Fin 3) :
    HasSpreadRate witnessS411 witnessP2 c (fun _ ↦ 1) (ex411Eigvec c) := by
  have hprim : (xiMatrix witnessS411).IsPrimitive :=
    witnessS411_xiMatrix_eq.symm ▸ ex411Matrix_isPrimitive
  have hweig : ex411Eigvec ᵥ* xiMatrix witnessS411 =
      (xiMatrix witnessS411).perronRoot • ex411Eigvec := by
    rw [witnessS411_xiMatrix_eq, ex411Matrix_perronRoot]; exact ex411Eigvec_vecMul
  exact hasSpreadRate_oneSpread witnessS411_isSpreadModel hprim ex411Eigvec_pos ex411Eigvec_sum
    hweig (IsValidWindowSeq.const le_rfl) witnessP2_mem c

/-- Projected `0`-block spread rate `√3 - 1` of explicit symbol `0` (`a`) in the three-type
`1`-spread model `witnessS411` starting from `witnessP2` (`p₃ = (b; a¹, a²)`) under `ex411Code`. -/
theorem witnessS411_hasProjectedSpreadRate :
    HasProjectedSpreadRate witnessS411 ex411Code witnessP2 0 (fun _ ↦ 1) (Real.sqrt 3 - 1) := by
  have hprim : (xiMatrix witnessS411).IsPrimitive :=
    witnessS411_xiMatrix_eq.symm ▸ ex411Matrix_isPrimitive
  have hweig : ex411Eigvec ᵥ* xiMatrix witnessS411 =
      (xiMatrix witnessS411).perronRoot • ex411Eigvec := by
    rw [witnessS411_xiMatrix_eq, ex411Matrix_perronRoot]; exact ex411Eigvec_vecMul
  have hbase := (hasProjectedSpreadRate_oneSpread_zeroBlock witnessS411_isSpreadModel hprim
    ex411Eigvec_pos ex411Eigvec_sum hweig ex411Code (IsValidWindowSeq.const le_rfl)
    (p := witnessP2) witnessP2_mem 0).2
  have hf : Finset.univ.filter (fun c : Fin 3 ↦ ex411Code c = 0) = {0, 1} := by decide
  rwa [hf, Finset.sum_pair (by decide), ← ex411_spreadRate_tendsto.2] at hbase

end Witness411

end Papers.arxiv_2501_01091
