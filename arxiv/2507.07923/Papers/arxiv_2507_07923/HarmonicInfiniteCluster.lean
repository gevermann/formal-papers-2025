module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.RealQuantization
public import Papers.arxiv_2507_07923.HarmonicInfinite
public import Papers.arxiv_2507_07923.HarmonicInfiniteTail

/-!
# Dyadic Harmonic Distribution: Cluster/Tail Orthogonal Identities & Bounds (`§5.2`)

This module formalizes the exact cluster and tail orthogonal distortion identities,
the universal unconstrained-to-constrained lower bound, and sharp tail-average estimates for the
dyadic harmonic distribution (`§5.2`, `\label{sec3}` of `arXiv:2507.07923v2`):

## Main declarations

- **Orthogonal cluster and tail distortion identities**:
  `Papers.arxiv_2507_07923.sum_harmCluster_sqDistReal_triRightPt`,
  `Papers.arxiv_2507_07923.sum_harmCluster_sqDistReal_triLeftPt`,
  `Papers.arxiv_2507_07923.tsum_harmTail_sqDistReal_triRightPt`,
  `Papers.arxiv_2507_07923.tsum_harmTail_sqDistReal_triLeftPt`.
- **Unconstrained-to-constrained bridge & tail-average bounds**:
  `Papers.arxiv_2507_07923.harmTriBaseConst_add_quarter_unconstrained_le`,
  `Papers.arxiv_2507_07923.harmTailAv_lt_one_div_opt`,
  `Papers.arxiv_2507_07923.harmTailAv_pos_opt`,
  `Papers.arxiv_2507_07923.one_div_sub_harmTailAv_succ_lt_opt`.
-/

open MeasureTheory Filter Topology Set

public section

namespace Papers.arxiv_2507_07923

/-! ### 1. Exact cluster-variance identities & lower bound -/

/-- Exact cluster distortion identity on `R₁`:
`∑_{m=lo}^{hi} 2^{-m} ρ(1/m, U₁(Av[lo, hi])) = Er[lo, hi] + (3/4) W[lo, hi] (1 - Av[lo, hi])^2`. -/
theorem sum_harmCluster_sqDistReal_triRightPt {lo hi : ℕ} (hle : lo ≤ hi) :
    (∑ m ∈ Finset.Icc lo hi,
      (1 / 2 : ℝ) ^ m * sqDistReal (1 / (m : ℝ)) (triRightPt 1 (harmClusterAv lo hi))) =
      harmClusterEr lo hi +
        (3 / 4 : ℝ) * harmClusterWeight lo hi * (1 - harmClusterAv lo hi) ^ 2 := by
  have hw := harmClusterWeight_pos hle
  have hsum1 : (∑ m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ m / (m : ℝ)) =
      harmClusterWeight lo hi * harmClusterAv lo hi := by
    rw [harmClusterAv_def, mul_div_cancel₀ _ hw.ne']
  have hzero : (∑ m ∈ Finset.Icc lo hi,
      (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi)) = 0 := by
    have heq : (∑ m ∈ Finset.Icc lo hi,
        (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi)) =
        (∑ m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ m / (m : ℝ)) -
          harmClusterAv lo hi * harmClusterWeight lo hi := by
      rw [harmClusterWeight_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hexp : ∀ m ∈ Finset.Icc lo hi,
      (1 / 2 : ℝ) ^ m * sqDistReal (1 / (m : ℝ)) (triRightPt 1 (harmClusterAv lo hi)) =
        (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi) ^ 2 +
          (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (1 - harmClusterAv lo hi) ^ 2 +
          (3 / 2 : ℝ) * (harmClusterAv lo hi - 1) *
            ((1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi)) := by
    intro m _
    rw [sqDistReal_harmU1 (harmClusterAv lo hi) (1 / (m : ℝ))]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← harmClusterEr_def, ← Finset.mul_sum, hzero, mul_zero, add_zero]
  have hsumW : (∑ m ∈ Finset.Icc lo hi, (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m *
      (1 - harmClusterAv lo hi) ^ 2) =
      (3 / 4 : ℝ) * harmClusterWeight lo hi * (1 - harmClusterAv lo hi) ^ 2 := by
    rw [harmClusterWeight_def, Finset.mul_sum, Finset.sum_mul]
  linarith

/-- Exact cluster distortion identity on `R₂`:
`∑_{m=lo}^{hi} 2^{-m} ρ(1/m, U₂(Av[lo, hi])) = Er[lo, hi] + (3/4) W[lo, hi] (Av[lo, hi])^2`. -/
theorem sum_harmCluster_sqDistReal_triLeftPt {lo hi : ℕ} (hle : lo ≤ hi) :
    (∑ m ∈ Finset.Icc lo hi,
      (1 / 2 : ℝ) ^ m * sqDistReal (1 / (m : ℝ)) (triLeftPt 0 (harmClusterAv lo hi))) =
      harmClusterEr lo hi + (3 / 4 : ℝ) * harmClusterWeight lo hi * (harmClusterAv lo hi) ^ 2 := by
  have hw := harmClusterWeight_pos hle
  have hsum1 : (∑ m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ m / (m : ℝ)) =
      harmClusterWeight lo hi * harmClusterAv lo hi := by
    rw [harmClusterAv_def, mul_div_cancel₀ _ hw.ne']
  have hzero : (∑ m ∈ Finset.Icc lo hi,
      (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi)) = 0 := by
    have heq : (∑ m ∈ Finset.Icc lo hi,
        (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi)) =
        (∑ m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ m / (m : ℝ)) -
          harmClusterAv lo hi * harmClusterWeight lo hi := by
      rw [harmClusterWeight_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hexp : ∀ m ∈ Finset.Icc lo hi,
      (1 / 2 : ℝ) ^ m * sqDistReal (1 / (m : ℝ)) (triLeftPt 0 (harmClusterAv lo hi)) =
        (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi) ^ 2 +
          (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (harmClusterAv lo hi) ^ 2 +
          (3 / 2 : ℝ) * harmClusterAv lo hi *
            ((1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - harmClusterAv lo hi)) := by
    intro m _
    rw [sqDistReal_harmU2 (harmClusterAv lo hi) (1 / (m : ℝ))]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← harmClusterEr_def, ← Finset.mul_sum, hzero, mul_zero, add_zero]
  have hsumW : (∑ m ∈ Finset.Icc lo hi, (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m *
      (harmClusterAv lo hi) ^ 2) =
      (3 / 4 : ℝ) * harmClusterWeight lo hi * (harmClusterAv lo hi) ^ 2 := by
    rw [harmClusterWeight_def, Finset.mul_sum, Finset.sum_mul]
  linarith

private theorem summable_half_pow_add_opt (k : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k)) := by
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    ((1 / 2 : ℝ) ^ k)).congr fun j ↦ ?_
  rw [← pow_add]; ring_nf

/-- Exact tail distortion identity on `R₁`:
`∑_{j=0}^∞ 2^{-(j+k)} ρ(1/(j+k), U₁(Av[k, ∞))) = Er[k, ∞) + (3/4) W[k, ∞) (1 - Av[k, ∞))^2`. -/
theorem tsum_harmTail_sqDistReal_triRightPt {k : ℕ} (hk : 1 ≤ k) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) *
      sqDistReal (1 / ((j : ℝ) + k)) (triRightPt 1 (harmTailAv k))) =
      harmTailEr k + (3 / 4 : ℝ) * harmTailWeight k * (1 - harmTailAv k) ^ 2 := by
  have hs1 := summable_harm_tail_div k
  have hs0 := summable_half_pow_add_opt k
  have hs_sub : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) :=
    (hs1.sub (hs0.mul_left (harmTailAv k))).congr fun j ↦ by ring
  have hw_ne : harmTailWeight k ≠ 0 := by rw [harmTailWeight_eq hk]; positivity
  have hzero : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) = 0 := by
    have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) =
        fun j ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) -
          harmTailAv k * (1 / 2 : ℝ) ^ (j + k) := funext fun j ↦ by ring
    have hnum : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) =
        harmTailAv k * harmTailWeight k := by rw [harmTailAv_def, div_mul_cancel₀ _ hw_ne]
    rw [heq, hs1.tsum_sub (hs0.mul_left _), tsum_mul_left, hnum, harmTailWeight_def, sub_self]
  have hsA := summable_harm_tail_sq_sub k (harmTailAv k)
  have hsB := hs0.mul_left ((3 / 4 : ℝ) * (1 - harmTailAv k) ^ 2)
  have hsC := hs_sub.mul_left ((3 / 2 : ℝ) * (harmTailAv k - 1))
  have hexp : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) *
      sqDistReal (1 / ((j : ℝ) + k)) (triRightPt 1 (harmTailAv k))) =
      fun j ↦ ((1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k) ^ 2 +
        (3 / 4 : ℝ) * (1 - harmTailAv k) ^ 2 * (1 / 2 : ℝ) ^ (j + k)) +
        (3 / 2 : ℝ) * (harmTailAv k - 1) *
          ((1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) := by
    ext j; rw [sqDistReal_harmU1 (harmTailAv k) (1 / ((j : ℝ) + k))]; ring
  rw [hexp, (hsA.add hsB).tsum_add hsC, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left,
    hzero, mul_zero, add_zero, ← harmTailEr_def, ← harmTailWeight_def]
  ring

/-- Exact tail distortion identity on `R₂`:
`∑_{j=0}^∞ 2^{-(j+k)} ρ(1/(j+k), U₂(Av[k, ∞))) = Er[k, ∞) + (3/4) W[k, ∞) (Av[k, ∞))^2`. -/
theorem tsum_harmTail_sqDistReal_triLeftPt {k : ℕ} (hk : 1 ≤ k) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) *
      sqDistReal (1 / ((j : ℝ) + k)) (triLeftPt 0 (harmTailAv k))) =
      harmTailEr k + (3 / 4 : ℝ) * harmTailWeight k * (harmTailAv k) ^ 2 := by
  have hs1 := summable_harm_tail_div k
  have hs0 := summable_half_pow_add_opt k
  have hs_sub : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) :=
    (hs1.sub (hs0.mul_left (harmTailAv k))).congr fun j ↦ by ring
  have hw_ne : harmTailWeight k ≠ 0 := by rw [harmTailWeight_eq hk]; positivity
  have hzero : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) = 0 := by
    have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) =
        fun j ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) -
          harmTailAv k * (1 / 2 : ℝ) ^ (j + k) := funext fun j ↦ by ring
    have hnum : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) =
        harmTailAv k * harmTailWeight k := by rw [harmTailAv_def, div_mul_cancel₀ _ hw_ne]
    rw [heq, hs1.tsum_sub (hs0.mul_left _), tsum_mul_left, hnum, harmTailWeight_def, sub_self]
  have hsA := summable_harm_tail_sq_sub k (harmTailAv k)
  have hsB := hs0.mul_left ((3 / 4 : ℝ) * (harmTailAv k) ^ 2)
  have hsC := hs_sub.mul_left ((3 / 2 : ℝ) * harmTailAv k)
  have hexp : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) *
      sqDistReal (1 / ((j : ℝ) + k)) (triLeftPt 0 (harmTailAv k))) =
      fun j ↦ ((1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k) ^ 2 +
        (3 / 4 : ℝ) * (harmTailAv k) ^ 2 * (1 / 2 : ℝ) ^ (j + k)) +
        (3 / 2 : ℝ) * harmTailAv k *
          ((1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) := by
    ext j; rw [sqDistReal_harmU2 (harmTailAv k) (1 / ((j : ℝ) + k))]; ring
  rw [hexp, (hsA.add hsB).tsum_add hsC, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left,
    hzero, mul_zero, add_zero, ← harmTailEr_def, ← harmTailWeight_def]
  ring

/-- Universal lower bound `harmTriBaseConst + (1 / 4) * Q_n^{(u)} ≤ Q_n^{(c)}` for all `n ≥ 1`. -/
theorem harmTriBaseConst_add_quarter_unconstrained_le {n : ℕ} (hn : 1 ≤ n) :
    harmTriBaseConst + (1 / 4 : ℝ) * unconstrainedQuantizationError harmMeasureℝ n ≤
      constrainedQuantizationError harmMeasure harmTriSet n := by
  refine le_constrainedQuantizationError ⟨triRightPt 1 1, triRightPt_mem_harmTriSet
    (by norm_num) le_rfl⟩ hn fun γ hsub h1 hle ↦ ?_
  have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
  have hge := harmTri_distortion_ge hγ hsub
  have hu := unconstrainedQuantizationError_le (μℝ := harmMeasureℝ)
    (Finset.card_pos.2 (hγ.image harmTriPullback)) (Finset.card_image_le.trans hle)
  linarith

/-! ### 2. Tail average bounds (`n ≥ 1`) -/

/-- Strict upper bound `Av[k, ∞) < 1 / k` for `k ≥ 1`. -/
theorem harmTailAv_lt_one_div_opt {k : ℕ} (hk : 1 ≤ k) :
    harmTailAv k < 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hw : harmTailWeight k = (1 / 2 : ℝ) ^ (k - 1) := harmTailWeight_eq hk
  have hs1 := summable_harm_tail_div k
  have hs2 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / (k : ℝ)) := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ k / k)).congr fun j ↦ ?_
    rw [pow_add]; ring
  have hlt : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) <
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / (k : ℝ) := by
    refine hs1.tsum_lt_tsum (fun j ↦ ?_) (i := 1) ?_ hs2
    · exact div_le_div_of_nonneg_left (by positivity) hk_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    · exact div_lt_div_of_pos_left (by positivity) hk_pos (by simp)
  have hrhs : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / (k : ℝ)) = harmTailWeight k / (k : ℝ) := by
    have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / (k : ℝ)) =
        fun j ↦ (1 / (k : ℝ)) * (1 / 2 : ℝ) ^ (j + k) := funext fun j ↦ by ring
    rw [heq, tsum_mul_left, harmTailWeight_def]; ring
  rw [harmTailAv_def]
  have hw_pos : 0 < harmTailWeight k := by rw [hw]; positivity
  rw [div_lt_iff₀ hw_pos]
  linarith [mul_comm (1 / (k : ℝ)) (harmTailWeight k),
    div_eq_mul_one_div (harmTailWeight k) (k : ℝ)]

/-- Positivity `0 < Av[k, ∞)` for `k ≥ 1`. -/
theorem harmTailAv_pos_opt {k : ℕ} (hk : 1 ≤ k) :
    0 < harmTailAv k := by
  have hw : harmTailWeight k = (1 / 2 : ℝ) ^ (k - 1) := harmTailWeight_eq hk
  have hw_pos : 0 < harmTailWeight k := by rw [hw]; positivity
  have hs := summable_harm_tail_div k
  have h0 : 0 < (1 / 2 : ℝ) ^ (0 + k) / ((0 : ℝ) + k) := by positivity
  have hle : (1 / 2 : ℝ) ^ (0 + k) / ((0 : ℝ) + k) ≤
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) := by
    simpa using hs.le_tsum 0 fun j _ ↦ by positivity
  rw [harmTailAv_def, lt_div_iff₀ hw_pos]
  linarith

/-- Sharp upper bound `1 / k - Av[k + 1, ∞) < 2 / (k * (k + 2))` for `k ≥ 1`. -/
theorem one_div_sub_harmTailAv_succ_lt_opt {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) - harmTailAv (k + 1) < 2 / ((k : ℝ) * ((k : ℝ) + 2)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hw : harmTailWeight (k + 1) = (1 / 2 : ℝ) ^ k := by simp [harmTailWeight_eq]
  have hw_pos : 0 < harmTailWeight (k + 1) := by rw [hw]; positivity
  have hs1 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k + 1)) / ((j : ℝ) + (k + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using summable_harm_tail_div (k + 1)
  have hs2 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k + 1)) / ((k : ℝ) + 1)) := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1))).congr fun j ↦ ?_
    rw [pow_add]; ring
  have hsub_tsum : 1 / ((k : ℝ) + 1) - harmTailAv (k + 1) =
      (∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + (k + 1)) / ((k : ℝ) + 1) -
        (1 / 2 : ℝ) ^ (j + (k + 1)) / ((j : ℝ) + (k + 1)))) / harmTailWeight (k + 1) := by
    rw [harmTailAv_def]
    have hrhs : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (k + 1)) / ((k : ℝ) + 1)) =
        harmTailWeight (k + 1) / ((k : ℝ) + 1) := by
      have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k + 1)) / ((k : ℝ) + 1)) =
          fun j ↦ (1 / ((k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (j + (k + 1)) := funext fun j ↦ by ring
      rw [heq, tsum_mul_left, harmTailWeight_def]; ring
    rw [hs2.tsum_sub hs1]
    simp only [Nat.cast_add, Nat.cast_one] at hrhs ⊢
    rw [hrhs]
    field_simp [hw_pos.ne']
  have hs_dom : Summable (fun j : ℕ ↦
      (1 / 2 : ℝ) ^ (j + (k + 1)) * ((j : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := by
    have hs_geom1 : Summable (fun j : ℕ ↦ (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    refine (hs_geom1.mul_left ((1 / 2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))).congr
      fun j ↦ ?_
    rw [pow_add]; ring
  have hlt_num : (∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + (k + 1)) / ((k : ℝ) + 1) -
      (1 / 2 : ℝ) ^ (j + (k + 1)) / ((j : ℝ) + (k + 1)))) <
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (k + 1)) * ((j : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    refine (hs2.sub hs1).tsum_lt_tsum (fun j ↦ ?_) (i := 2) ?_ hs_dom
    · rcases j with _ | m
      · simp
      · have hle_den : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤
            ((k : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + (k + 1)) := by
          have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        have hpos_m : 0 ≤ (1 / 2 : ℝ) ^ ((m + 1) + (k + 1)) * ((m + 1 : ℕ) : ℝ) := by positivity
        have heq_l : (1 / 2 : ℝ) ^ ((m + 1) + (k + 1)) / ((k : ℝ) + 1) -
            (1 / 2 : ℝ) ^ ((m + 1) + (k + 1)) / (((m + 1 : ℕ) : ℝ) + (k + 1)) =
            (1 / 2 : ℝ) ^ ((m + 1) + (k + 1)) * ((m + 1 : ℕ) : ℝ) /
              (((k : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + (k + 1))) := by
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : ((m + 1 : ℕ) : ℝ) + (k + 1) ≠ 0 := by positivity
          field_simp [h1, h2]; ring
        rw [heq_l, mul_div_assoc']
        exact div_le_div_of_nonneg_left hpos_m (by positivity) hle_den
    · have hlt_den : ((k : ℝ) + 1) * ((k : ℝ) + 2) < ((k : ℝ) + 1) * ((2 : ℝ) + (k + 1)) := by
        nlinarith
      have hpos2 : 0 < (1 / 2 : ℝ) ^ (2 + (k + 1)) * (2 : ℝ) := by positivity
      have heq_l : (1 / 2 : ℝ) ^ (2 + (k + 1)) / ((k : ℝ) + 1) -
          (1 / 2 : ℝ) ^ (2 + (k + 1)) / ((2 : ℝ) + (k + 1)) =
          (1 / 2 : ℝ) ^ (2 + (k + 1)) * (2 : ℝ) / (((k : ℝ) + 1) * ((2 : ℝ) + (k + 1))) := by
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (2 : ℝ) + (k + 1) ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      push_cast at heq_l ⊢
      rw [heq_l, mul_div_assoc']
      exact div_lt_div_of_pos_left hpos2 (by positivity) hlt_den
  have hsum_j : (∑' j : ℕ, (j : ℝ) * (1 / 2 : ℝ) ^ j) = 2 := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    rw [h1.tsum_eq]
    norm_num
  have hrhs_val : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (k + 1)) *
      ((j : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
      harmTailWeight (k + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (k + 1)) *
        ((j : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          ((j : ℝ) * (1 / 2 : ℝ) ^ j) := funext fun j ↦ by
      rw [pow_add]
      field_simp [hk1, hk2]
    rw [heq, tsum_mul_left, hsum_j, hw, pow_succ (1 / 2 : ℝ) k]
    field_simp [hk1, hk2]
  have hdiff1 : 1 / ((k : ℝ) + 1) - harmTailAv (k + 1) <
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    rw [hrhs_val] at hlt_num
    have hdiv := div_lt_div_of_pos_right hlt_num hw_pos
    rw [← hsub_tsum, div_div_cancel_left₀ hw_pos.ne'] at hdiv
    simpa [one_div] using hdiv
  have hid : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      2 / ((k : ℝ) * ((k : ℝ) + 2)) := by
    have h0 : (k : ℝ) ≠ 0 := by positivity
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h0, h1, h2]; ring
  linarith

end Papers.arxiv_2507_07923
