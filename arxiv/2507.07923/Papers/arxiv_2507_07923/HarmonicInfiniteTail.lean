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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Dyadic Harmonic Distribution: Triangle Decomposition, `n = 1`, and Tail Bounds (`§5.2`)

This module formalizes the orthogonal decomposition, `n = 1` optimal set, and exact
cluster-vs-tail variance estimates for the dyadic harmonic
distribution under the equilateral-triangle constraint `harmTriSet` (`§5.2` of
`arXiv:2507.07923v2`):

1. **Three-sum orthogonal decomposition & `n = 1`**:
   `harmTri_distortion_decomp`, `harmTri_error_one`, `harmTri_opt_one`, `harmTri_rem11`, and the
   universal lower bound `harmTri_distortion_ge`.
2. **Cluster and tail variance bounds for all `n ≥ 1`**:
   `harmTailEr_two_lt`, `harmTailEr_lt_harmClusterEr_tail_succ` (showing a single tail node
   strictly beats splitting off `n` for `2 ≤ n ≤ 5`), `harmClusterEr_tail_succ_lt` (showing
   splitting off `{n-1, n}` plus tail `[n+1, ∞)` strictly beats `[n-1, ∞)` for all `n ≥ 6`),
   `harmClusterEr_sub_prev_gt_both`, `harmClusterEr_sub_prev_gt_pair_plus_tail`,
   `harmClusterEr_pair_succ_lt`, and `harmPair_shift_lt_two_pairs`.

These bounds feed into `Papers.arxiv_2507_07923.HarmonicInfiniteCluster`,
`HarmonicInfiniteOpt`, `HarmonicInfiniteMain`, and `HarmonicInfiniteResults`, which establish the
orthogonal cluster/tail identities, universal unconstrained optimal sets
(`n ≥ 1`), repaired bridge, and repaired constrained `n`-means
(`\label{propD2}`–`\label{theo1}`).
-/

open MeasureTheory Filter Topology Set

public section

namespace Papers.arxiv_2507_07923

/-! ### 1. Orthogonal three-sum triangle decomposition & `n = 1` (`§5.2`, `propD1`, `rem11`) -/

private theorem half_lt_log2_tail : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hlog : (1 : ℝ) < 2 * Real.log 2 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) hexp
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith

private theorem two_mul_log2_lt_tail : 2 * Real.log 2 < 3 / 2 := by
  have hexp : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ^ 4 < (2.7182818283 : ℝ) ^ (3 : ℕ) := by norm_num
    have h3 : (2.7182818283 : ℝ) ^ (3 : ℕ) < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h1 (by norm_num) (by decide : 3 ≠ 0)
    linarith
  have hlog : 4 * Real.log 2 < 3 := by
    calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ < Real.log (Real.exp 3) := Real.log_lt_log (by positivity) hexp
      _ = 3 := Real.log_exp 3
  linarith

private theorem mem_harmTriSet_x_bounds {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ harmTriSet) :
    0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 := by
  rcases hp with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Measurable nearest-point selector `p : ℕ → ℝ²` for any nonempty finite set `γ`. -/
theorem harmTri_choose_min {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hγ : γ.Nonempty) :
    ∃ p : ℕ → EuclideanSpace ℝ (Fin 2), ∀ k : ℕ, p k ∈ γ ∧
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1))) (γ : Set (EuclideanSpace ℝ (Fin 2))) =
        sqDistReal (1 / ((k : ℝ) + 1)) (p k) := by
  have h : ∀ k : ℕ, ∃ b ∈ γ,
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1))) (γ : Set (EuclideanSpace ℝ (Fin 2))) =
        sqDistReal (1 / ((k : ℝ) + 1)) b := fun k ↦ by
    obtain ⟨b, hb, hmin⟩ := γ.exists_min_image (sqDist2D (toPlane (1 / ((k : ℝ) + 1)))) hγ
    refine ⟨b, hb, ?_⟩
    rw [pointSqDistToSet_finset_eq_inf' _ hγ]
    exact le_antisymm (Finset.inf'_le _ hb) (Finset.le_inf' hγ _ hmin)
  exact Classical.axiom_of_choice h

/-- Three-sum orthogonal decomposition of `distortionError harmMeasure γ` for any nonempty
finite `γ ⊆ harmTriSet`. -/
theorem harmTri_distortion_decomp {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriSet)
    {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ k : ℕ, p k ∈ γ ∧
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1))) (γ : Set (EuclideanSpace ℝ (Fin 2))) =
        sqDistReal (1 / ((k : ℝ) + 1)) (p k)) :
    Summable (fun k : ℕ ↦
      (1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2) ∧
    Summable (fun k : ℕ ↦
      if 1 / 2 ≤ (p k).ofLp 0 then (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) ∧
    distortionError harmMeasure (γ : Set (EuclideanSpace ℝ (Fin 2))) =
      (3 / 4 : ℝ) * (Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2) +
        (1 / 4 : ℝ) * (∑' k : ℕ,
          (1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2) +
        (3 / 4 : ℝ) * (∑' k : ℕ,
          if 1 / 2 ≤ (p k).ofLp 0 then
            (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1))
          else 0) := by
  have hγ : γ.Nonempty := ⟨p 0, (hp 0).1⟩
  let u : ℕ → ℝ := fun k ↦ harmTriPullback (p k)
  let P : ℕ → Prop := fun k ↦ 1 / 2 ≤ (p k).ofLp 0
  have hu_bd : ∀ k : ℕ, |1 / ((k : ℝ) + 1) - u k| ≤ 4 := fun k ↦ by
    have hx0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hx1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hpk := mem_harmTriSet_x_bounds (hsub (hp k).1)
    have hu1 : -3 ≤ u k ∧ u k ≤ 4 := by
      dsimp only [u]; rw [harmTriPullback_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsu : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - u k) ^ 2) := by
    refine .of_norm_bounded (summable_geom_half.mul_left 16) fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : (1 / ((k : ℝ) + 1) - u k) ^ 2 ≤ 4 ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_le.1 (hu_bd k)]) (abs_le.1 (hu_bd k)).2
    have hsq16 : (1 / ((k : ℝ) + 1) - u k) ^ 2 ≤ 16 := by linarith
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
  have hsP : Summable (fun k : ℕ ↦
      if P k then (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) := by
    refine .of_norm_bounded summable_geom_half fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have habs : |1 - 2 / ((k : ℝ) + 1)| ≤ 1 := abs_le.2
      ⟨by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hk1],
       by linarith [show (0 : ℝ) ≤ 2 / ((k : ℝ) + 1) by positivity]⟩
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) habs
    · rw [norm_zero]; positivity
  refine ⟨hsu, hsP, ?_⟩
  rw [distortionError_harmMeasure hγ]
  have hterm : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1))) (γ : Set (EuclideanSpace ℝ (Fin 2)))) =
      fun k : ℕ ↦ ((3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) +
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - u k) ^ 2)) +
        (3 / 4 : ℝ) * (if P k then (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) := by
    ext k
    rw [(hp k).2]
    have hpk_mem := hsub (hp k).1
    by_cases hPk : P k
    · have heq := eq_triRightPt_of_mem_harmTriSet hpk_mem hPk
      conv_lhs => rw [heq, sqDistReal_harmU1]
      split_ifs
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
    · have heq := eq_triLeftPt_of_mem_harmTriSet hpk_mem (not_le.1 hPk)
      conv_lhs => rw [heq, sqDistReal_harmU2]
      split_ifs
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
  have hs0 := summable_harm_dilog.mul_left (3 / 4 : ℝ)
  rw [hterm, (hs0.add (hsu.mul_left _)).tsum_add (hsP.mul_left _), hs0.tsum_add (hsu.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, hasSum_harm_dilog.tsum_eq]

/-- Lower bound `-1 / 2 ≤ ∑' k, if P k then (1 / 2) ^ (k + 1) * (1 - 2 / (k + 1)) else 0` and
exact equality characterization (`P 0` and `∀ k ≥ 2, ¬ P k`). -/
theorem triSideShift_tsum_ge (P : ℕ → Prop) [DecidablePred P] :
    -(1 / 2 : ℝ) ≤ ∑' k : ℕ,
      (if P k then (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) ∧
    ((∑' k : ℕ, if P k then (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) =
      -(1 / 2 : ℝ) ↔ P 0 ∧ ∀ k : ℕ, 2 ≤ k → ¬ P k) := by
  let g : ℕ → ℝ := fun k ↦ if P k then (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0
  have hsg : Summable g := by
    refine .of_norm_bounded summable_geom_half fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have habs : |1 - 2 / ((k : ℝ) + 1)| ≤ 1 := abs_le.2
      ⟨by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hk1],
       by linarith [show (0 : ℝ) ≤ 2 / ((k : ℝ) + 1) by positivity]⟩
    dsimp only [g]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) habs
    · rw [norm_zero]; positivity
  have hsg1 : Summable (fun m : ℕ ↦ g (m + 1)) := (summable_nat_add_iff 1).2 hsg
  have hsg2 : Summable (fun m : ℕ ↦ g (m + 2)) :=
    ((summable_nat_add_iff 1).2 hsg1).congr fun m ↦ by ring_nf
  have hg1 : g 1 = 0 := by dsimp only [g]; split_ifs <;> norm_num
  have hsplit : (∑' k : ℕ, g k) = g 0 + ∑' m : ℕ, g (m + 2) := by
    rw [hsg.tsum_eq_zero_add, hsg1.tsum_eq_zero_add, hg1, zero_add]
  have htail_pos : ∀ m : ℕ, 0 < (1 / 2 : ℝ) ^ (m + 2 + 1) * (1 - 2 / ((m : ℝ) + 2 + 1)) :=
    fun m ↦ mul_pos (by positivity) (sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith)))
  have htail_nonneg : ∀ m : ℕ, 0 ≤ g (m + 2) := fun m ↦ by
    dsimp only [g]; split_ifs
    · simpa using (htail_pos m).le
    · exact le_rfl
  have htsum_tail : 0 ≤ ∑' m : ℕ, g (m + 2) := tsum_nonneg htail_nonneg
  have hg0_ge : -(1 / 2 : ℝ) ≤ g 0 := by dsimp only [g]; split_ifs <;> norm_num
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨hP0, hP2⟩ ↦ ?_⟩⟩
  · have hg0_eq : g 0 = -(1 / 2 : ℝ) := by linarith
    have htail_eq : (∑' m : ℕ, g (m + 2)) = 0 := by linarith
    refine ⟨?_, fun k hk2 hPk ↦ ?_⟩
    · by_contra h0
      dsimp only [g] at hg0_eq
      split_ifs at hg0_eq
      norm_num at hg0_eq
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      have hlt : 0 < g (m + 2) := by
        dsimp only [g]; split_ifs
        · simpa using htail_pos m
      have hle : g (m + 2) ≤ ∑' j : ℕ, g (j + 2) :=
        hsg2.le_tsum m fun j _ ↦ htail_nonneg j
      linarith
  · have hg0_eq : g 0 = -(1 / 2 : ℝ) := by
      dsimp only [g]; split_ifs
      · norm_num
    have htail_eq : (∑' m : ℕ, g (m + 2)) = 0 := by
      have h0 : (fun m : ℕ ↦ g (m + 2)) = fun _ ↦ (0 : ℝ) := funext fun m ↦ by
        dsimp only [g]; split_ifs
        · exact False.elim (hP2 (m + 2) (by omega) ‹_›)
        · rfl
      rw [h0, tsum_zero]
    linarith

private theorem triSideShift_tsum_univ :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1))) = 1 - 2 * Real.log 2 := by
  have h1 := summable_geom_half
  have h2 := summable_harm_log2.mul_left 2
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1))) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) - 2 * ((1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) := by
    ext k; ring
  rw [heq, h1.tsum_sub h2, tsum_mul_left, hasSum_geom_half.tsum_eq, hasSum_harm_log2.tsum_eq]

private theorem harmTri_singleton_distortion {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ harmTriSet) :
    distortionError harmMeasure ({q} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 9 * (Real.log 2) ^ 2) / 12 +
        (1 / 4 : ℝ) * (Real.log 2 - harmTriPullback q) ^ 2 +
        (if 1 / 2 ≤ q.ofLp 0 then (3 / 4 : ℝ) * (1 - 2 * Real.log 2) else 0) := by
  have hq_spec : ∀ k : ℕ, q ∈ ({q} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1)))
        (({q} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        sqDistReal (1 / ((k : ℝ) + 1)) q := fun k ↦ by
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    rw [pointSqDistToSet_finset_eq_inf' _ (Finset.singleton_nonempty _), Finset.inf'_singleton,
      ← sqDistReal_def]
  obtain ⟨_, _, hdec⟩ := harmTri_distortion_decomp (by simpa using hq) hq_spec
  have htail : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
      (1 / ((k : ℝ) + 1) - harmTriPullback q) ^ 2) =
      harmTailEr 1 + (Real.log 2 - harmTriPullback q) ^ 2 := by
    have h := tsum_harm_tail_sq_sub (k := 1) le_rfl (harmTriPullback q)
    rw [harmTailWeight_eq le_rfl, harmTailAv_one] at h
    simpa using h
  rw [htail, harmTailEr_one] at hdec
  rw [hdec]
  split_ifs
  · rw [triSideShift_tsum_univ]; ring
  · simp only [tsum_zero, mul_zero, add_zero]; ring

/-- Base constant `(3 / 4)(π^2 / 12 - (log 2)^2 / 2) - 3 / 8` relating `Q_n^{(c)}` to
`Q_n^{(u)}`. -/
@[expose] noncomputable def harmTriBaseConst : ℝ :=
  (3 / 4 : ℝ) * (Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2) - 3 / 8

/-- Definitional equation for `harmTriBaseConst`. -/
theorem harmTriBaseConst_def :
    harmTriBaseConst = (3 / 4 : ℝ) * (Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2) - 3 / 8 :=
  rfl

/-- Exact `1`st constrained quantization error `Q_1^{(c)}` on `harmTriSet`. -/
theorem harmTri_error_one :
    constrainedQuantizationError harmMeasure harmTriSet 1 =
      (Real.pi ^ 2 - 9 * (-1 + (Real.log 2) ^ 2 + Real.log 4)) / 12 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hmem : triRightPt 1 (Real.log 2) ∈ harmTriSet :=
    triRightPt_mem_harmTriSet (by linarith [half_lt_log2_tail])
      (by linarith [two_mul_log2_lt_tail])
  have hge_half : 1 / 2 ≤ (triRightPt 1 (Real.log 2)).ofLp 0 := by
    rw [triRightPt_ofLp_zero]; linarith [half_lt_log2_tail]
  have hval : distortionError harmMeasure
      (({triRightPt 1 (Real.log 2)} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 9 * (-1 + (Real.log 2) ^ 2 + Real.log 4)) / 12 := by
    rw [harmTri_singleton_distortion hmem,
      harmTriPullback_triRightPt (by linarith [half_lt_log2_tail])]
    split_ifs
    · rw [hlog4]; ring
  refine le_antisymm ?_ ?_
  · rw [← hval]
    exact constrainedQuantizationError_le (by simpa using hmem) le_rfl le_rfl
  · refine le_constrainedQuantizationError ⟨triRightPt 1 (Real.log 2), hmem⟩ le_rfl
      fun β hsub h1 hle ↦ ?_
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hle h1)
    rw [harmTri_singleton_distortion (hsub (Finset.mem_singleton_self q)), hlog4]
    split_ifs
    · nlinarith [sq_nonneg (Real.log 2 - harmTriPullback q)]
    · nlinarith [sq_nonneg (Real.log 2 - harmTriPullback q), half_lt_log2_tail]

/-- Unique constrained optimal `1`-point set on `harmTriSet`. -/
theorem harmTri_opt_one (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet harmMeasure harmTriSet 1 β ↔ β = {triRightPt 1 (Real.log 2)} := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hmem : triRightPt 1 (Real.log 2) ∈ harmTriSet :=
    triRightPt_mem_harmTriSet (by linarith [half_lt_log2_tail])
      (by linarith [two_mul_log2_lt_tail])
  have hge_half : 1 / 2 ≤ (triRightPt 1 (Real.log 2)).ofLp 0 := by
    rw [triRightPt_ofLp_zero]; linarith [half_lt_log2_tail]
  constructor
  · rintro ⟨hsub, _, hcard, hq, _⟩
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hcard
    have hq_mem := hsub (Finset.mem_singleton_self q)
    rw [harmTri_singleton_distortion hq_mem, harmTri_error_one, hlog4] at hq
    by_cases hside : 1 / 2 ≤ q.ofLp 0
    · split_ifs at hq
      have hsq0 : (Real.log 2 - harmTriPullback q) ^ 2 = 0 := by linarith
      have hpull : harmTriPullback q = Real.log 2 := by linarith [sq_eq_zero_iff.1 hsq0]
      rw [eq_triRightPt_of_mem_harmTriSet hq_mem hside, hpull]
    · split_ifs at hq
      exfalso
      nlinarith [sq_nonneg (Real.log 2 - harmTriPullback q), half_lt_log2_tail]
  · rintro rfl
    refine isConstrainedOptimalSet_singleton hmem ?_
    rw [harmTri_singleton_distortion hmem,
      harmTriPullback_triRightPt (by linarith [half_lt_log2_tail])]
    split_ifs
    · rw [harmTri_error_one, hlog4]; ring

/-- The unique constrained optimal `1`-point set lies strictly on `R₁`, whereas the symmetric
point `U₂(log 2)` on `R₂` has distortion `(π^2 - 9(log 2)^2)/12`. -/
theorem harmTri_rem11 :
    triRightPt 1 (Real.log 2) ∈ triRightSide 0 1 ∧
    distortionError harmMeasure ({triLeftPt 0 (Real.log 2)} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 9 * (Real.log 2) ^ 2) / 12 := by
  refine ⟨triRightPt_mem_triRightSide (by linarith [half_lt_log2_tail])
    (by linarith [two_mul_log2_lt_tail]), ?_⟩
  have hmem : triLeftPt 0 (Real.log 2) ∈ harmTriSet :=
    triLeftPt_mem_harmTriSet (by linarith [half_lt_log2_tail])
      (by linarith [two_mul_log2_lt_tail])
  have hlt_half : ¬ (1 / 2 ≤ (triLeftPt 0 (Real.log 2)).ofLp 0) := by
    rw [triLeftPt_ofLp_zero]; linarith [two_mul_log2_lt_tail]
  rw [harmTri_singleton_distortion hmem,
    harmTriPullback_triLeftPt (by linarith [two_mul_log2_lt_tail])]
  split_ifs
  · ring

/-- Universal lower bound on `distortionError harmMeasure γ` for any nonempty finite
`γ ⊆ harmTriSet` in terms of `realDistortionError harmMeasureℝ (γ.image harmTriPullback)`. -/
theorem harmTri_distortion_ge {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hγ : γ.Nonempty)
    (hsub : (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriSet) :
    harmTriBaseConst + (1 / 4 : ℝ) *
        realDistortionError harmMeasureℝ ((γ.image harmTriPullback : Finset ℝ) : Set ℝ) ≤
      distortionError harmMeasure (γ : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨p, hp⟩ := harmTri_choose_min hγ
  obtain ⟨hsu, _, hdec⟩ := harmTri_distortion_decomp hsub hp
  have himg_ne : (γ.image harmTriPullback).Nonempty := hγ.image harmTriPullback
  have hs_real : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
      realPointSqDistToSet (1 / ((k : ℝ) + 1)) ((γ.image harmTriPullback : Finset ℝ) : Set ℝ)) := by
    refine .of_norm_bounded hsu fun k ↦ ?_
    have hnonneg : 0 ≤ realPointSqDistToSet (1 / ((k : ℝ) + 1))
        ((γ.image harmTriPullback : Finset ℝ) : Set ℝ) :=
      Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
      ⟨harmTriPullback (p k), Finset.mem_image_of_mem _ (hp k).1, rfl⟩
  have hreal_le : realDistortionError harmMeasureℝ ((γ.image harmTriPullback : Finset ℝ) : Set ℝ) ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 := by
    rw [realDistortionError_harmMeasureℝ himg_ne]
    refine hs_real.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)) hsu
    exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
      ⟨harmTriPullback (p k), Finset.mem_image_of_mem _ (hp k).1, rfl⟩
  have hshift_le := (triSideShift_tsum_ge (fun k ↦ 1 / 2 ≤ (p k).ofLp 0)).1
  rw [hdec, harmTriBaseConst_def]
  linarith

/-! ### 2. Exact rational tail/cluster bounds & universal unconstrained classification -/

private theorem harmTailAv_lt_one_div {k : ℕ} (hk : 1 ≤ k) :
    harmTailAv k < 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hw : harmTailWeight k = (1 / 2 : ℝ) ^ (k - 1) := harmTailWeight_eq hk
  have hs1 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) :=
    summable_harm_tail_div k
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

private theorem one_div_sub_harmTailAv_succ_lt {k : ℕ} (hk : 1 ≤ k) :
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

/-- Strict tail variance step identity
`Er[k, ∞) - Er[k + 1, ∞) = (1 / 2) ^ (k + 1) * (1 / k - Av[k + 1, ∞)) ^ 2`. -/
theorem harmTailEr_eq_sub_sq {k : ℕ} (hk : 1 ≤ k) :
    harmTailEr k - harmTailEr (k + 1) =
      (1 / 2 : ℝ) ^ (k + 1) * (1 / (k : ℝ) - harmTailAv (k + 1)) ^ 2 := by
  linarith [harmTailEr_eq_succ hk]

/-- Upper bound `Er[2, ∞) < 1 / 48` on the second tail variance. -/
theorem harmTailEr_two_lt : harmTailEr 2 < 1 / 48 := by
  have hpa := tsum_harm_tail_sq_sub (k := 2) (by norm_num) (1 / 3 : ℝ)
  have hs := summable_harm_tail_sq_sub 2 (1 / 3 : ℝ)
  have hs1 := (summable_nat_add_iff 1).2 hs
  have hs2 : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 4) * (1 / ((m : ℝ) + 4) - 1 / 3) ^ 2) :=
    ((summable_nat_add_iff 1).2 hs1).congr fun m ↦ by push_cast; ring_nf
  have hsplit : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2) * (1 / ((j : ℝ) + 2) - 1 / 3) ^ 2) =
      1 / 144 + ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 4) * (1 / ((m : ℝ) + 4) - 1 / 3) ^ 2 := by
    have h0 := hs.tsum_eq_zero_add
    have h1 := hs1.tsum_eq_zero_add
    have htail : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1 + 1 + 2) *
        (1 / (((m + 1 + 1 : ℕ) : ℝ) + 2) - 1 / 3) ^ 2) =
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 4) * (1 / ((m : ℝ) + 4) - 1 / 3) ^ 2 :=
      tsum_congr fun m ↦ by push_cast; ring_nf
    push_cast at h0 h1 htail
    linarith
  have hs_dom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 4) * (1 / 9 : ℝ)) := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ 4 * (1 / 9))).congr fun m ↦ ?_
    rw [pow_add]; ring
  have hlt_tail : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 4) * (1 / ((m : ℝ) + 4) - 1 / 3) ^ 2) <
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 4) * (1 / 9 : ℝ) := by
    refine hs2.tsum_lt_tsum (fun m ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
      (i := 0) ?_ hs_dom
    · have hm4 : (1 / ((m : ℝ) + 4) - 1 / 3) ^ 2 ≤ (1 / 3) ^ 2 := by
        have hpos : 0 < 1 / ((m : ℝ) + 4) := by positivity
        have hle : 1 / ((m : ℝ) + 4) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        nlinarith
      linarith
    · norm_num
  have hrhs : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 4) * (1 / 9 : ℝ)) = 1 / 72 := by
    have heq : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 4) * (1 / 9 : ℝ)) =
        fun m ↦ ((1 / 2 : ℝ) ^ 4 / 9) * (1 / 2 : ℝ) ^ m := funext fun m ↦ by rw [pow_add]; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hw_nn : 0 ≤ harmTailWeight 2 * (harmTailAv 2 - 1 / 3) ^ 2 :=
    mul_nonneg (by rw [harmTailWeight_eq (by norm_num)]; positivity) (sq_nonneg _)
  linarith

private theorem harmTailAv_partial_sum_gt {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + (n + 1))) <
      harmTailAv (n + 1) := by
  have hw : harmTailWeight (n + 1) = (1 / 2 : ℝ) ^ n := by simp [harmTailWeight_eq]
  have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using summable_harm_tail_div (n + 1)
  have hle := hs.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ by positivity)
  rw [Finset.sum_range_succ] at hle
  have hpos_N : 0 < (1 / 2 : ℝ) ^ (N + (n + 1)) / ((N : ℝ) + (n + 1)) := by positivity
  have hlt : (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1))) <
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1)) := by linarith
  rw [harmTailAv_def, hw]
  simp only [Nat.cast_add, Nat.cast_one]
  have hw_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  rw [lt_div_iff₀ hw_pos, Finset.sum_mul]
  refine hlt.trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show j + (n + 1) = (j + 1) + n by omega, pow_add]
  ring

/-- For `2 ≤ n ≤ 5`, splitting off the pair `[n - 1, n]` strictly increases total distortion
compared to keeping `[n - 1]` as a singleton plus tail `[n, ∞)`. -/
theorem harmTailEr_lt_harmClusterEr_tail_succ {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    harmTailEr n < harmClusterEr (n - 1) n + harmTailEr (n + 1) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have h1 : harmTailEr n - harmTailEr (n + 1) =
      (1 / 2 : ℝ) ^ (n + 1) * (1 / (n : ℝ) - harmTailAv (n + 1)) ^ 2 :=
    harmTailEr_eq_sub_sq (by omega)
  have h2 : harmClusterEr (n - 1) n =
      (1 / 2 : ℝ) ^ (n + 1) * (4 / (3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2)) := by
    have hp := harmClusterEr_pair hn1
    rw [show n - 1 + 1 = n by omega] at hp
    rw [hp]
    have hpow : (1 / 2 : ℝ) ^ (n - 1) = 4 * (1 / 2 : ℝ) ^ (n + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = (m + 1) + 2 by omega, pow_add]
      ring
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    rw [hpow, hcast]
    ring
  have hps := harmTailAv_partial_sum_gt (by omega : 1 ≤ n) 7
  have hdiff_pos : 0 < 1 / (n : ℝ) - harmTailAv (n + 1) := by
    have hlt := harmTailAv_lt_one_div (k := n + 1) (by omega)
    push_cast at hlt
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hsq : (1 / (n : ℝ) - harmTailAv (n + 1)) ^ 2 <
      4 / (3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
    have hbound : 1 / (n : ℝ) - harmTailAv (n + 1) <
        1 / (n : ℝ) - ∑ j ∈ Finset.range 7, (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + (n + 1)) := by
      linarith
    have hsq1 : (1 / (n : ℝ) - harmTailAv (n + 1)) ^ 2 <
        (1 / (n : ℝ) - ∑ j ∈ Finset.range 7, (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + (n + 1))) ^ 2 :=
      sq_lt_sq' (by linarith) hbound
    have hrat : (1 / (n : ℝ) - ∑ j ∈ Finset.range 7,
        (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + (n + 1))) ^ 2 <
        4 / (3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
      interval_cases n <;> norm_num [Finset.sum_range_succ]
    linarith
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  nlinarith

private theorem one_div_sub_harmTailAv_succ_tail_gt {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + j + 1))) <
      1 / (n : ℝ) - harmTailAv (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hw : harmTailWeight (n + 1) = (1 / 2 : ℝ) ^ n := by simp [harmTailWeight_eq]
  have hw_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hs1 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using summable_harm_tail_div (n + 1)
  have hs2 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n + 1)) / (n : ℝ)) := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ (n + 1) / n)).congr fun j ↦ ?_
    rw [pow_add]; ring
  have hdiff_tsum : 1 / (n : ℝ) - harmTailAv (n + 1) =
      (∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + (n + 1)) / (n : ℝ) -
        (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1)))) / (1 / 2 : ℝ) ^ n := by
    rw [harmTailAv_def, hw, hs2.tsum_sub hs1]
    have hrhs : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (n + 1)) / (n : ℝ)) = (1 / 2 : ℝ) ^ n / (n : ℝ) := by
      have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (n + 1)) / (n : ℝ)) =
          fun j ↦ ((1 / 2 : ℝ) ^ (n + 1) / n) * (1 / 2 : ℝ) ^ j := funext fun j ↦ by
        rw [pow_add]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    simp only [Nat.cast_add, Nat.cast_one] at hrhs ⊢
    rw [hrhs]
    field_simp [hw_pos.ne']
  have hsum_le := (hs2.sub hs1).sum_le_tsum (Finset.range (N + 1)) (fun j _ ↦ by
    have h1 : (n : ℝ) ≤ (j : ℝ) + (n + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact sub_nonneg.2 (div_le_div_of_nonneg_left (by positivity) hn_pos h1))
  rw [Finset.sum_range_succ] at hsum_le
  have hpos_N : 0 < (1 / 2 : ℝ) ^ (N + (n + 1)) / (n : ℝ) -
      (1 / 2 : ℝ) ^ (N + (n + 1)) / ((N : ℝ) + (n + 1)) := by
    have h1 : (n : ℝ) < (N : ℝ) + (n + 1) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact sub_pos.2 (div_lt_div_of_pos_left (by positivity) hn_pos h1)
  have hsum_gt : (∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ (j + (n + 1)) / (n : ℝ) -
      (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1)))) <
      ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + (n + 1)) / (n : ℝ) -
        (1 / 2 : ℝ) ^ (j + (n + 1)) / ((j : ℝ) + (n + 1))) := by linarith
  rw [hdiff_tsum, lt_div_iff₀ hw_pos, Finset.sum_mul]
  refine hsum_gt.trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
  have h0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : (n : ℝ) + j + 1 ≠ 0 := by positivity
  rw [show j + (n + 1) = (j + 1) + n by omega, pow_add]
  field_simp [h0, h1]
  ring

/-- For every `n ≥ 6`, grouping `[n - 1, n]` together with tail `[n + 1, ∞)` strictly beats
splitting off `[n - 1]` alone with tail `[n, ∞)`. -/
theorem harmClusterEr_tail_succ_lt {n : ℕ} (hn6 : 6 ≤ n) :
    harmClusterEr (n - 1) n + harmTailEr (n + 1) < harmTailEr n := by
  have h1 : harmTailEr n - harmTailEr (n + 1) =
      (1 / 2 : ℝ) ^ (n + 1) * (1 / (n : ℝ) - harmTailAv (n + 1)) ^ 2 :=
    harmTailEr_eq_sub_sq (by omega)
  have h2 : harmClusterEr (n - 1) n =
      (1 / 2 : ℝ) ^ (n + 1) * (4 / (3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2)) := by
    have hp := harmClusterEr_pair (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at hp
    rw [hp]
    have hpow : (1 / 2 : ℝ) ^ (n - 1) = 4 * (1 / 2 : ℝ) ^ (n + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn6
      rw [show m + 6 - 1 = m + 5 by omega, show m + 6 + 1 = (m + 5) + 2 by omega, pow_add]
      ring
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    rw [hpow, hcast]
    ring
  have hsq : 4 / (3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) <
      (1 / (n : ℝ) - harmTailAv (n + 1)) ^ 2 := by
    rcases eq_or_lt_of_le hn6 with rfl | hn7
    · have hps := one_div_sub_harmTailAv_succ_tail_gt (n := 6) (by norm_num) 12
      have hpos_l : 0 ≤ ∑ j ∈ Finset.range 12,
          (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / ((6 : ℝ) * ((6 : ℝ) + j + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsq_l := sq_lt_sq' (by linarith) hps
      have hrat : (4 : ℝ) / (3 * ((6 : ℝ) - 1) ^ 2 * (6 : ℝ) ^ 2) <
          (∑ j ∈ Finset.range 12,
            (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / ((6 : ℝ) * ((6 : ℝ) + j + 1))) ^ 2 := by
        norm_num [Finset.sum_range_succ]
      linarith
    · have hn7' : (7 : ℝ) ≤ n := by exact_mod_cast hn7
      let C7 : ℝ := ∑ j ∈ Finset.range 6, (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / (8 + j)
      have hC7_bd : 4 < 108 * C7 ^ 2 := by norm_num [C7, Finset.sum_range_succ]
      have hps := one_div_sub_harmTailAv_succ_tail_gt (n := n) (by omega) 6
      have hterm_le : 7 * C7 / (n : ℝ) ^ 2 ≤ ∑ j ∈ Finset.range 6,
          (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + j + 1)) := by
        dsimp only [C7]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hnum_nn : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) := by positivity
        have hden : 7 * ((n : ℝ) + j + 1) ≤ (n : ℝ) * (8 + j) := by nlinarith
        have hdiv : 7 / ((n : ℝ) * (8 + j)) ≤ 1 / ((n : ℝ) + j + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc 7 * ((1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / (8 + j)) / (n : ℝ) ^ 2
            = ((1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / (n : ℝ)) * (7 / ((n : ℝ) * (8 + j))) := by
              field_simp
          _ ≤ ((1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / (n : ℝ)) * (1 / ((n : ℝ) + j + 1)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (1 / 2 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + j + 1)) := by
              field_simp
      have hlow : 7 * C7 / (n : ℝ) ^ 2 < 1 / (n : ℝ) - harmTailAv (n + 1) :=
        lt_of_le_of_lt hterm_le hps
      have hC7_pos : 0 < C7 := by norm_num [C7, Finset.sum_range_succ]
      have hratio : (6 : ℝ) / 7 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hratio_sq : (36 : ℝ) / 49 ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
        have h1 := sq_le_sq' (by linarith) hratio
        norm_num at h1
        exact h1
      have hprod : 4 < 3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 * (7 * C7 / (n : ℝ) ^ 2) ^ 2 := by
        have hid : 3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 * (7 * C7 / (n : ℝ) ^ 2) ^ 2 =
            147 * C7 ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]; ring
        rw [hid]
        nlinarith [sq_pos_of_pos hC7_pos]
      have hn0 : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hpos_coeff : 0 < 3 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hn1_pos)) (sq_pos_of_pos hn0)
      have hlow_sq : (7 * C7 / (n : ℝ) ^ 2) ^ 2 < (1 / (n : ℝ) - harmTailAv (n + 1)) ^ 2 := by
        have h0 : 0 ≤ 7 * C7 / (n : ℝ) ^ 2 := by positivity
        nlinarith
      rw [div_lt_iff₀' hpos_coeff]
      nlinarith
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  exact add_lt_of_lt_sub_right (h1 ▸ h2 ▸ mul_lt_mul_of_pos_left hsq hpow_pos)

private theorem harmClusterWeight_pos' {lo hi : ℕ} (hle : lo ≤ hi) :
    0 < harmClusterWeight lo hi := by
  rw [harmClusterWeight_def]
  exact lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_Icc.2 ⟨le_rfl, hle⟩))

private theorem harmClusterWeight_lt_two_pow {lo hi : ℕ} :
    harmClusterWeight lo hi < 2 * (1 / 2 : ℝ) ^ lo := by
  rw [harmClusterWeight_def]
  have hgeom : ∀ N : ℕ, (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m) < 2 := by
    intro N
    have hid : ∀ n : ℕ, (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hid]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N]
  have hsum : (∑ m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ m) =
      (1 / 2 : ℝ) ^ lo * ∑ m ∈ Finset.range (hi + 1 - lo), (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun m _ ↦ m - lo) (fun m _ ↦ m + lo)
      (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega))
      (fun m hm ↦ Finset.mem_Icc.2 (by have := Finset.mem_range.1 hm; omega))
      (fun m hm ↦ by have := Finset.mem_Icc.1 hm; omega)
      (fun m _ ↦ by omega)
      (fun m hm ↦ by
        have := Finset.mem_Icc.1 hm
        rw [← pow_add, Nat.add_sub_cancel' this.1])
  rw [hsum]
  have hlt := mul_lt_mul_of_pos_left (hgeom (hi + 1 - lo))
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) lo)
  linarith

private theorem harmClusterAv_bounds {lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    1 / (hi : ℝ) ≤ harmClusterAv lo hi ∧ harmClusterAv lo hi ≤ 1 / (lo : ℝ) := by
  have hw := harmClusterWeight_pos' hle
  rw [harmClusterAv_def, div_le_iff₀ hw, le_div_iff₀ hw, harmClusterWeight_def]
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.1 hm
    have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 : ℝ) / (hi : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by exact_mod_cast hm'.2)
    calc (1 : ℝ) / (hi : ℝ) * (1 / 2 : ℝ) ^ m
        ≤ (1 / (m : ℝ)) * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2 : ℝ) ^ m / (m : ℝ) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.1 hm
    have hlo_pos : (0 : ℝ) < (lo : ℕ) := Nat.cast_pos.mpr hlo
    have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / (lo : ℝ) :=
      one_div_le_one_div_of_le hlo_pos (by exact_mod_cast hm'.1)
    calc (1 / 2 : ℝ) ^ m / (m : ℝ)
        = (1 / 2 : ℝ) ^ m * (1 / (m : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ m * (1 / (lo : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (lo : ℝ) * (1 / 2 : ℝ) ^ m := by ring

private theorem harmClusterEr_sub_prev {a b : ℕ} (hab : a ≤ b) :
    harmClusterEr a (b + 1) - harmClusterEr a b =
      (1 / 2 : ℝ) ^ (b + 1) * (harmClusterWeight a b / harmClusterWeight a (b + 1)) *
        (harmClusterAv a b - 1 / ((b : ℝ) + 1)) ^ 2 := by
  have hnot : b + 1 ∉ Finset.Icc a b := by simp
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext m; simp [Finset.mem_Icc]; omega
  have hw1 := harmClusterWeight_pos' hab
  have hw2 : harmClusterWeight a (b + 1) = harmClusterWeight a b + (1 / 2 : ℝ) ^ (b + 1) := by
    rw [harmClusterWeight_def, hIcc, Finset.sum_insert hnot, ← harmClusterWeight_def, add_comm]
  have hw2_pos : 0 < harmClusterWeight a (b + 1) :=
    by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (b + 1)]
  have hav2 : harmClusterWeight a (b + 1) * harmClusterAv a (b + 1) =
      harmClusterWeight a b * harmClusterAv a b + (1 / 2 : ℝ) ^ (b + 1) * (1 / ((b : ℝ) + 1)) := by
    have h1 : harmClusterWeight a (b + 1) * harmClusterAv a (b + 1) =
        ∑ m ∈ Finset.Icc a (b + 1), (1 / 2 : ℝ) ^ m / (m : ℝ) := by
      rw [harmClusterAv_def, mul_div_cancel₀ _ hw2_pos.ne']
    have h0 : harmClusterWeight a b * harmClusterAv a b =
        ∑ m ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ m / (m : ℝ) := by
      rw [harmClusterAv_def, mul_div_cancel₀ _ hw1.ne']
    rw [h1, hIcc, Finset.sum_insert hnot, h0, Nat.cast_add, Nat.cast_one]
    ring
  have her2 : harmClusterEr a (b + 1) =
      harmClusterEr a b +
        harmClusterWeight a b * (harmClusterAv a b - harmClusterAv a (b + 1)) ^ 2 +
        (1 / 2 : ℝ) ^ (b + 1) * (1 / ((b : ℝ) + 1) - harmClusterAv a (b + 1)) ^ 2 := by
    rw [harmClusterEr_def, hIcc, Finset.sum_insert hnot,
      sum_harm_cluster_sq_sub hab (harmClusterAv a (b + 1))]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hd1 : harmClusterAv a b - harmClusterAv a (b + 1) =
      ((1 / 2 : ℝ) ^ (b + 1) / harmClusterWeight a (b + 1)) *
        (harmClusterAv a b - 1 / ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hw2_pos.ne']
    linear_combination -hav2 + hw2 * harmClusterAv a b
  have hd2 : 1 / ((b : ℝ) + 1) - harmClusterAv a (b + 1) =
      -(harmClusterWeight a b / harmClusterWeight a (b + 1)) *
        (harmClusterAv a b - 1 / ((b : ℝ) + 1)) := by
    have hmul : (1 / ((b : ℝ) + 1) - harmClusterAv a (b + 1)) * harmClusterWeight a (b + 1) =
        -harmClusterWeight a b * (harmClusterAv a b - 1 / ((b : ℝ) + 1)) := by
      calc (1 / ((b : ℝ) + 1) - harmClusterAv a (b + 1)) * harmClusterWeight a (b + 1)
          = (1 / ((b : ℝ) + 1)) * (harmClusterWeight a b + (1 / 2 : ℝ) ^ (b + 1)) -
              harmClusterWeight a (b + 1) * harmClusterAv a (b + 1) := by rw [hw2]; ring
        _ = -harmClusterWeight a b * (harmClusterAv a b - 1 / ((b : ℝ) + 1)) := by
              linarith [hav2]
    calc 1 / ((b : ℝ) + 1) - harmClusterAv a (b + 1)
        = ((1 / ((b : ℝ) + 1) - harmClusterAv a (b + 1)) * harmClusterWeight a (b + 1)) /
            harmClusterWeight a (b + 1) := (mul_div_cancel_right₀ _ hw2_pos.ne').symm
      _ = (-harmClusterWeight a b * (harmClusterAv a b - 1 / ((b : ℝ) + 1))) /
            harmClusterWeight a (b + 1) := by rw [hmul]
      _ = -(harmClusterWeight a b / harmClusterWeight a (b + 1)) *
            (harmClusterAv a b - 1 / ((b : ℝ) + 1)) := by ring
  rw [her2, hd1, hd2, hw2]
  field_simp [hw2_pos.ne']
  ring

private theorem harmClusterEr_sub_prev_ge_core {a b : ℕ} (ha : 1 ≤ a) (hab : a + 2 ≤ b) :
    (b = a + 2 → (1 / 2 : ℝ) ^ b * (6 / 7 : ℝ) *
      ((5 * (b : ℝ) - 6) / (3 * ((b : ℝ) - 2) * ((b : ℝ) - 1) * (b : ℝ))) ^ 2 ≤
        harmClusterEr a b - harmClusterEr a (b - 1)) ∧
    (a + 3 ≤ b → (1 / 2 : ℝ) ^ b * (24 / 7 : ℝ) / (b : ℝ) ^ 4 <
      harmClusterEr a b - harmClusterEr a (b - 1)) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hab' : a ≤ b' := by omega
  have hsub := harmClusterEr_sub_prev hab'
  have hw1 := harmClusterWeight_pos' hab'
  have hw2 := harmClusterWeight_pos' (by omega : a ≤ b' + 1)
  have hw_pair : 6 * (1 / 2 : ℝ) ^ (b' + 1) ≤ harmClusterWeight a b' := by
    rw [harmClusterWeight_def]
    have hsub2 : ({b' - 1, b'} : Finset ℕ) ⊆ Finset.Icc a b' := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2
      (fun m _ _ ↦ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m))
    rw [Finset.sum_pair (by omega)] at hsum2
    have hp1 : (1 / 2 : ℝ) ^ (b' - 1) = 4 * (1 / 2 : ℝ) ^ (b' + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, b' = m + 1 := ⟨b' - 1, by omega⟩
      rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega, pow_add]; ring
    have hp2 : (1 / 2 : ℝ) ^ b' = 2 * (1 / 2 : ℝ) ^ (b' + 1) := by rw [pow_succ]; ring
    linarith
  have hw2_eq : harmClusterWeight a (b' + 1) = harmClusterWeight a b' + (1 / 2 : ℝ) ^ (b' + 1) := by
    have hIcc : Finset.Icc a (b' + 1) = insert (b' + 1) (Finset.Icc a b') := by
      ext m; simp [Finset.mem_Icc]; omega
    rw [harmClusterWeight_def, hIcc, Finset.sum_insert (by simp), ← harmClusterWeight_def, add_comm]
  have hw_ratio : (6 : ℝ) / 7 ≤ harmClusterWeight a b' / harmClusterWeight a (b' + 1) := by
    rw [le_div_iff₀ hw2, hw2_eq]; linarith
  refine ⟨fun hba ↦ ?_, fun ha3 ↦ ?_⟩
  · obtain rfl : b' = a + 1 := by omega
    have hIcc : Finset.Icc a (a + 1) = {a, a + 1} := by ext m; simp; omega
    have hav : harmClusterAv a (a + 1) = ((1 / 2 : ℝ) ^ a / (a : ℝ) +
        (1 / 2 : ℝ) ^ (a + 1) / ((a : ℝ) + 1)) / ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ (a + 1)) := by
      rw [harmClusterAv_def, harmClusterWeight_def, hIcc, Finset.sum_pair (by omega),
        Finset.sum_pair (by omega)]
      simp only [Nat.cast_add, Nat.cast_one]
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
    have hpow0 : (1 / 2 : ℝ) ^ a ≠ 0 := by positivity
    have hid_av : harmClusterAv a (a + 1) - 1 / ((a : ℝ) + 2) =
        (5 * ((a : ℝ) + 2) - 6) /
          (3 * (((a : ℝ) + 2) - 2) * (((a : ℝ) + 2) - 1) * ((a : ℝ) + 2)) := by
      rw [hav, pow_succ (1 / 2 : ℝ) a]
      have hm2 : (a : ℝ) + 2 - 2 = a := by ring
      have hm1 : (a : ℝ) + 2 - 1 = (a : ℝ) + 1 := by ring
      rw [hm2, hm1]
      field_simp [ha0, ha1, ha2, hpow0]
      ring
    rw [hsub]
    push_cast
    rw [show (a : ℝ) + 1 + 1 = (a : ℝ) + 2 by ring, hid_av]
    have hsq_nn : 0 ≤ ((5 * ((a : ℝ) + 2) - 6) /
        (3 * (((a : ℝ) + 2) - 2) * (((a : ℝ) + 2) - 1) * ((a : ℝ) + 2))) ^ 2 := sq_nonneg _
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (a + 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hw_ratio hpow_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
    linarith
  · have hb4 : 4 ≤ b' + 1 := by omega
    have hcast_bm1 : ((b' - 1 : ℕ) : ℝ) = (b' : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    have hcast_bm2 : ((b' - 2 : ℕ) : ℝ) = (b' : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
    have hnum : (1 / 2 : ℝ) ^ a * (4 / ((b' : ℝ) + 1) ^ 2) <
        ∑ m ∈ Finset.Icc a b', (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - 1 / ((b' : ℝ) + 1)) := by
      have hsub2 : ({a, a + 1} : Finset ℕ) ⊆ Finset.Icc a b' := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
      have hsum_ge : ∑ m ∈ ({a, a + 1} : Finset ℕ),
          (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - 1 / ((b' : ℝ) + 1)) ≤
          ∑ m ∈ Finset.Icc a b', (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - 1 / ((b' : ℝ) + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun m hm _ ↦ ?_
        have hm' := Finset.mem_Icc.1 hm
        have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr (by omega)
        have h1 : (1 : ℝ) / ((b' : ℝ) + 1) ≤ 1 / (m : ℝ) :=
          one_div_le_one_div_of_le hm_pos (by exact_mod_cast (by omega : m ≤ b' + 1))
        exact mul_nonneg (by positivity) (sub_nonneg.2 h1)
      rw [Finset.sum_pair (by omega)] at hsum_ge
      push_cast at hsum_ge
      have ha_pos : (0 : ℝ) < a := by positivity
      have hb_pos : (0 : ℝ) < (b' : ℝ) + 1 := by positivity
      have hbm2_pos : (0 : ℝ) < (b' : ℝ) - 2 := by
        have : (3 : ℝ) ≤ b' := by exact_mod_cast (by omega : 3 ≤ b')
        linarith
      have hbm1_pos : (0 : ℝ) < (b' : ℝ) - 1 := by linarith
      have hd1 : 3 / ((b' : ℝ) + 1) ^ 2 < 1 / (a : ℝ) - 1 / ((b' : ℝ) + 1) := by
        have hle_nat : (a : ℝ) ≤ ((b' - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ b' - 2)
        rw [hcast_bm2] at hle_nat
        have hle1 : 1 / ((b' : ℝ) - 2) ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le ha_pos hle_nat
        have hlt2 : 3 / ((b' : ℝ) + 1) ^ 2 < 1 / ((b' : ℝ) - 2) - 1 / ((b' : ℝ) + 1) := by
          rw [div_sub_div _ _ hbm2_pos.ne' hb_pos.ne',
            div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hd2 : 2 / ((b' : ℝ) + 1) ^ 2 < 1 / ((a : ℝ) + 1) - 1 / ((b' : ℝ) + 1) := by
        have hle_nat : ((a + 1 : ℕ) : ℝ) ≤ ((b' - 1 : ℕ) : ℝ) :=
          by exact_mod_cast (by omega : a + 1 ≤ b' - 1)
        rw [hcast_bm1] at hle_nat
        have hle1 : 1 / ((b' : ℝ) - 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast at hle_nat; exact hle_nat)
        have hlt2 : 2 / ((b' : ℝ) + 1) ^ 2 < 1 / ((b' : ℝ) - 1) - 1 / ((b' : ℝ) + 1) := by
          rw [div_sub_div _ _ hbm1_pos.ne' hb_pos.ne',
            div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
      have hpow1 : (1 / 2 : ℝ) ^ (a + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [pow_succ]; ring
      have hterm1 : (1 / 2 : ℝ) ^ a * (3 / ((b' : ℝ) + 1) ^ 2) <
          (1 / 2 : ℝ) ^ a * (1 / (a : ℝ) - 1 / ((b' : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hd1 hpow_pos
      have hterm2 : (1 / 2 : ℝ) ^ (a + 1) * (2 / ((b' : ℝ) + 1) ^ 2) <
          (1 / 2 : ℝ) ^ (a + 1) * (1 / ((a : ℝ) + 1) - 1 / ((b' : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hd2 (by positivity)
      calc (1 / 2 : ℝ) ^ a * (4 / ((b' : ℝ) + 1) ^ 2)
          = (1 / 2 : ℝ) ^ a * (3 / ((b' : ℝ) + 1) ^ 2) +
              (1 / 2 : ℝ) ^ (a + 1) * (2 / ((b' : ℝ) + 1) ^ 2) := by rw [hpow1]; ring
        _ < (1 / 2 : ℝ) ^ a * (1 / (a : ℝ) - 1 / ((b' : ℝ) + 1)) +
              (1 / 2 : ℝ) ^ (a + 1) * (1 / ((a : ℝ) + 1) - 1 / ((b' : ℝ) + 1)) :=
            add_lt_add hterm1 hterm2
        _ ≤ ∑ m ∈ Finset.Icc a b', (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - 1 / ((b' : ℝ) + 1)) := hsum_ge
    have hnum_eq : ∑ m ∈ Finset.Icc a b', (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) - 1 / ((b' : ℝ) + 1)) =
        harmClusterWeight a b' * (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)) := by
      have h1 : harmClusterWeight a b' * harmClusterAv a b' =
          ∑ m ∈ Finset.Icc a b', (1 / 2 : ℝ) ^ m * (1 / (m : ℝ)) := by
        rw [harmClusterAv_def, mul_div_cancel₀ _ hw1.ne']
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [mul_sub, h1, harmClusterWeight_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hw_lt := harmClusterWeight_lt_two_pow (lo := a) (hi := b')
    have hdiff_gt : 2 / ((b' : ℝ) + 1) ^ 2 < harmClusterAv a b' - 1 / ((b' : ℝ) + 1) := by
      have hnum_pos : 0 < harmClusterWeight a b' * (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)) := by
        rw [← hnum_eq]; exact lt_trans (by positivity) hnum
      have hdiff_pos : 0 < harmClusterAv a b' - 1 / ((b' : ℝ) + 1) :=
        pos_of_mul_pos_right hnum_pos hw1.le
      have h1 : (1 / 2 : ℝ) ^ a * (4 / ((b' : ℝ) + 1) ^ 2) <
          (2 * (1 / 2 : ℝ) ^ a) * (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)) := by
        rw [hnum_eq] at hnum
        exact lt_trans hnum (mul_lt_mul_of_pos_right hw_lt hdiff_pos)
      have h2 : (2 * (1 / 2 : ℝ) ^ a) * (2 / ((b' : ℝ) + 1) ^ 2) =
          (1 / 2 : ℝ) ^ a * (4 / ((b' : ℝ) + 1) ^ 2) := by ring
      have h2_pos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ a := by positivity
      linarith [mul_lt_mul_iff_right₀ h2_pos |>.mp (by linarith :
        (2 * (1 / 2 : ℝ) ^ a) * (2 / ((b' : ℝ) + 1) ^ 2) <
          (2 * (1 / 2 : ℝ) ^ a) * (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)))]
    have hsq : 4 / ((b' : ℝ) + 1) ^ 4 < (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)) ^ 2 := by
      have hp_pos : (0 : ℝ) < 2 / ((b' : ℝ) + 1) ^ 2 := by positivity
      have hb1_ne : (b' : ℝ) + 1 ≠ 0 := by positivity
      have hp4 : (2 / ((b' : ℝ) + 1) ^ 2) ^ 2 = 4 / ((b' : ℝ) + 1) ^ 4 := by
        field_simp [hb1_ne]; ring
      nlinarith
    push_cast
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (b' + 1) := by positivity
    have hmul1 : (1 / 2 : ℝ) ^ (b' + 1) * (6 / 7) * (4 / ((b' : ℝ) + 1) ^ 4) <
        (1 / 2 : ℝ) ^ (b' + 1) * (harmClusterWeight a b' / harmClusterWeight a (b' + 1)) *
          (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)) ^ 2 := by
      have ha1 : (1 / 2 : ℝ) ^ (b' + 1) * (6 / 7) ≤
          (1 / 2 : ℝ) ^ (b' + 1) * (harmClusterWeight a b' / harmClusterWeight a (b' + 1)) :=
        mul_le_mul_of_nonneg_left hw_ratio hpow_pos.le
      have hb1 : (0 : ℝ) ≤ 4 / ((b' : ℝ) + 1) ^ 4 := by positivity
      have hc1 : 0 < (1 / 2 : ℝ) ^ (b' + 1) *
          (harmClusterWeight a b' / harmClusterWeight a (b' + 1)) :=
        mul_pos hpow_pos (div_pos hw1 hw2)
      calc (1 / 2 : ℝ) ^ (b' + 1) * (6 / 7) * (4 / ((b' : ℝ) + 1) ^ 4)
          ≤ (1 / 2 : ℝ) ^ (b' + 1) * (harmClusterWeight a b' / harmClusterWeight a (b' + 1)) *
              (4 / ((b' : ℝ) + 1) ^ 4) := mul_le_mul_of_nonneg_right ha1 hb1
        _ < (1 / 2 : ℝ) ^ (b' + 1) * (harmClusterWeight a b' / harmClusterWeight a (b' + 1)) *
              (harmClusterAv a b' - 1 / ((b' : ℝ) + 1)) ^ 2 := mul_lt_mul_of_pos_left hsq hc1
    rw [hsub]
    have hid_l : (1 / 2 : ℝ) ^ (b' + 1) * (24 / 7) / ((b' : ℝ) + 1) ^ 4 =
        (1 / 2 : ℝ) ^ (b' + 1) * (6 / 7) * (4 / ((b' : ℝ) + 1) ^ 4) := by ring
    linarith

/-- Strict marginal gain bound when shrinking a cluster `[a, b]` (`b ≥ a + 2`) by removing `b`. -/
theorem harmClusterEr_sub_prev_gt_both {a b k : ℕ} (ha : 1 ≤ a) (hab : a + 2 ≤ b)
    (hbk : b ≤ k) :
    harmTailEr k - harmTailEr (k + 1) < harmClusterEr a b - harmClusterEr a (b - 1) ∧
    harmClusterEr b (b + 1) < harmClusterEr a b - harmClusterEr a (b - 1) := by
  have hb3 : 3 ≤ b := by omega
  have htail_eq : harmTailEr k - harmTailEr (k + 1) =
      (1 / 2 : ℝ) ^ (k + 1) * (1 / (k : ℝ) - harmTailAv (k + 1)) ^ 2 :=
    harmTailEr_eq_sub_sq (by omega)
  have hdiff_lt := one_div_sub_harmTailAv_succ_lt (k := k) (by omega)
  have hdiff_nn : 0 ≤ 1 / (k : ℝ) - harmTailAv (k + 1) := by
    have hlt := harmTailAv_lt_one_div (k := k + 1) (by omega)
    push_cast at hlt
    have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    linarith
  have hsq_k : (1 / (k : ℝ) - harmTailAv (k + 1)) ^ 2 < (2 / ((k : ℝ) * ((k : ℝ) + 2))) ^ 2 := by
    nlinarith
  have hden_k : (2 / ((k : ℝ) * ((k : ℝ) + 2))) ^ 2 ≤ (2 / ((b : ℝ) * ((b : ℝ) + 2))) ^ 2 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) * ((b : ℝ) + 2) := by positivity
    have hle_prod : (b : ℝ) * ((b : ℝ) + 2) ≤ (k : ℝ) * ((k : ℝ) + 2) := by
      have hbk' : (b : ℝ) ≤ k := by exact_mod_cast hbk
      nlinarith
    have hdiv : 2 / ((k : ℝ) * ((k : ℝ) + 2)) ≤ 2 / ((b : ℝ) * ((b : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (by norm_num) hb_pos hle_prod
    have hk_nn : 0 ≤ 2 / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
    nlinarith
  have hpow_k : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (b + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htail_ub : harmTailEr k - harmTailEr (k + 1) <
      (1 / 2 : ℝ) ^ b * (2 / ((b : ℝ) ^ 2 * ((b : ℝ) + 2) ^ 2)) := by
    rw [htail_eq]
    have h1 : (1 / 2 : ℝ) ^ (k + 1) * (1 / (k : ℝ) - harmTailAv (k + 1)) ^ 2 <
        (1 / 2 : ℝ) ^ (b + 1) * (2 / ((b : ℝ) * ((b : ℝ) + 2))) ^ 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hsq_k (by positivity))
        (mul_le_mul hpow_k hden_k (by positivity) (by positivity))
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hb2_ne : (b : ℝ) + 2 ≠ 0 := by positivity
    have hid : (1 / 2 : ℝ) ^ (b + 1) * (2 / ((b : ℝ) * ((b : ℝ) + 2))) ^ 2 =
        (1 / 2 : ℝ) ^ b * (2 / ((b : ℝ) ^ 2 * ((b : ℝ) + 2) ^ 2)) := by
      rw [pow_succ]
      field_simp [hb_ne, hb2_ne]
    linarith
  have hp := harmClusterEr_pair (by omega : 1 ≤ b)
  have hcore := harmClusterEr_sub_prev_ge_core ha hab
  rcases eq_or_lt_of_le hab with rfl | hab3
  · have hge := hcore.1 rfl
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + 2) := by positivity
    push_cast at htail_ub hp hge ⊢
    have h0 : (a : ℝ) ≠ 0 := by positivity
    have h1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (a : ℝ) + 2 ≠ 0 := by positivity
    have hm2 : (a : ℝ) + 2 - 2 = a := by ring
    have hm1 : (a : ℝ) + 2 - 1 = (a : ℝ) + 1 := by ring
    have hid_l : (1 / 2 : ℝ) ^ (a + 2) * (6 / 7 : ℝ) * ((5 * ((a : ℝ) + 2) - 6) /
        (3 * ((a : ℝ) + 2 - 2) * ((a : ℝ) + 2 - 1) * ((a : ℝ) + 2))) ^ 2 =
        (1 / 2 : ℝ) ^ (a + 2) * ((2 * (5 * (a : ℝ) + 4) ^ 2) /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2)) := by
      rw [hm2, hm1]
      field_simp [h0, h1, h2]; ring
    rw [hid_l] at hge
    have hrat1 : (2 : ℝ) / (((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 2) ^ 2) ≤
        (2 * (5 * (a : ℝ) + 4) ^ 2) /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg ((a : ℝ) ^ 2)]
    have hrat2 : (1 : ℝ) / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2) <
        (2 * (5 * (a : ℝ) + 4) ^ 2) /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg ((a : ℝ) ^ 2)]
    have hmul1 := mul_le_mul_of_nonneg_left hrat1 hpow_pos.le
    have hmul2 := mul_lt_mul_of_pos_left hrat2 hpow_pos
    have hp' : harmClusterEr (a + 2) (a + 2 + 1) =
        (1 / 2 : ℝ) ^ (a + 2) * (1 / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2)) := by
      rw [hp]; ring
    exact ⟨by linarith, by rw [hp']; linarith⟩
  · have hgt := hcore.2 hab3
    have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ b := by positivity
    have hrat1 : (2 : ℝ) / ((b : ℝ) ^ 2 * ((b : ℝ) + 2) ^ 2) ≤ (24 / 7 : ℝ) / (b : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (b : ℝ)]
    have hrat2 : (1 : ℝ) / (3 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2) ≤
        (24 / 7 : ℝ) / (b : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (b : ℝ)]
    have hmul1 := mul_le_mul_of_nonneg_left hrat1 hpow_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hrat2 hpow_pos.le
    have hp' : harmClusterEr b (b + 1) =
        (1 / 2 : ℝ) ^ b * (1 / (3 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2)) := by
      rw [hp]; ring
    simp only [mul_div_assoc] at htail_ub hgt hmul1 hmul2 ⊢
    exact ⟨by linarith, by rw [hp']; linarith⟩

/-- Splitting a cluster `[a, b]` (`b ≥ a + 2`) strictly beats keeping `[a, b]` plus creating
an extra terminal pair at `[b + 2, b + 3]`. -/
theorem harmClusterEr_sub_prev_gt_pair_plus_tail {a b : ℕ} (ha : 1 ≤ a)
    (hab : a + 2 ≤ b) :
    harmClusterEr b (b + 1) + (harmTailEr (b + 2) - harmTailEr (b + 3)) <
      harmClusterEr a b - harmClusterEr a (b - 1) := by
  have hb3 : 3 ≤ b := by omega
  have htail_eq : harmTailEr (b + 2) - harmTailEr (b + 3) =
      (1 / 2 : ℝ) ^ (b + 3) * (1 / ((b : ℝ) + 2) - harmTailAv (b + 3)) ^ 2 := by
    have h := harmTailEr_eq_sub_sq (k := b + 2) (by omega)
    push_cast at h ⊢
    exact h
  have hd := one_div_sub_harmTailAv_succ_lt (k := b + 2) (by omega)
  have hd_nn : 0 ≤ 1 / ((b : ℝ) + 2) - harmTailAv (b + 3) := by
    have hlt := harmTailAv_lt_one_div (k := b + 3) (by omega)
    push_cast at hlt
    have hle : 1 / ((b : ℝ) + 3) ≤ 1 / ((b : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hd' : 1 / ((b : ℝ) + 2) - harmTailAv (b + 3) < 2 / (((b : ℝ) + 2) * ((b : ℝ) + 4)) := by
    push_cast at hd
    have h22 : (b : ℝ) + 2 + 2 = (b : ℝ) + 4 := by ring
    rwa [h22] at hd
  have hb2 : (b : ℝ) + 2 ≠ 0 := by positivity
  have hb4 : (b : ℝ) + 4 ≠ 0 := by positivity
  have hsq : (1 / ((b : ℝ) + 2) - harmTailAv (b + 3)) ^ 2 <
      4 / (((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2) := by
    have hsq_eq : (2 / (((b : ℝ) + 2) * ((b : ℝ) + 4))) ^ 2 =
        4 / (((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2) := by field_simp [hb2, hb4]; ring
    nlinarith
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ b := by positivity
  have hpow3 : (1 / 2 : ℝ) ^ (b + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ b := by rw [pow_add]; ring
  have htail_ub : harmTailEr (b + 2) - harmTailEr (b + 3) <
      (1 / 2 : ℝ) ^ b * (1 / (2 * ((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2)) := by
    rw [htail_eq, hpow3]
    have hmul := mul_lt_mul_of_pos_left hsq hpow_pos
    have hid_l : (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ b * (1 / ((b : ℝ) + 2) - harmTailAv (b + 3)) ^ 2 =
        (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ b * (1 / ((b : ℝ) + 2) - harmTailAv (b + 3)) ^ 2) := by ring
    have hid_r : (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ b * (4 / (((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2))) =
        (1 / 2 : ℝ) ^ b * (1 / (2 * ((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2)) := by
      field_simp [hb2, hb4]; ring
    linarith
  have hp := harmClusterEr_pair (by omega : 1 ≤ b)
  have hp' : harmClusterEr b (b + 1) =
      (1 / 2 : ℝ) ^ b * (1 / (3 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2)) := by
    rw [hp]; ring
  have hcore := harmClusterEr_sub_prev_ge_core ha hab
  rcases eq_or_lt_of_le hab with rfl | hab3
  · have hge := hcore.1 rfl
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast at htail_ub hp' hge ⊢
    have h0 : (a : ℝ) ≠ 0 := by positivity
    have h1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (a : ℝ) + 2 ≠ 0 := by positivity
    have hm2 : (a : ℝ) + 2 - 2 = a := by ring
    have hm1 : (a : ℝ) + 2 - 1 = (a : ℝ) + 1 := by ring
    have hid_l : (1 / 2 : ℝ) ^ (a + 2) * (6 / 7 : ℝ) * ((5 * ((a : ℝ) + 2) - 6) /
        (3 * ((a : ℝ) + 2 - 2) * ((a : ℝ) + 2 - 1) * ((a : ℝ) + 2))) ^ 2 =
        (1 / 2 : ℝ) ^ (a + 2) * ((2 * (5 * (a : ℝ) + 4) ^ 2) /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2)) := by
      rw [hm2, hm1]; field_simp [h0, h1, h2]; ring
    rw [hid_l] at hge
    have hrat1 : (1 : ℝ) / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2) <
        (5 * (a : ℝ) + 4) ^ 2 /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg ((a : ℝ) ^ 2)]
    have hrat2 : (1 : ℝ) / (2 * (((a : ℝ) + 2) + 2) ^ 2 * (((a : ℝ) + 2) + 4) ^ 2) <
        (5 * (a : ℝ) + 4) ^ 2 /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg ((a : ℝ) ^ 2), sq_nonneg ((a : ℝ) ^ 3)]
    have hsum_rat : (1 : ℝ) / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2) +
        (1 : ℝ) / (2 * (((a : ℝ) + 2) + 2) ^ 2 * (((a : ℝ) + 2) + 4) ^ 2) <
        (2 * (5 * (a : ℝ) + 4) ^ 2) /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) := by
      have hdup : (2 * (5 * (a : ℝ) + 4) ^ 2) /
          (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) =
          (5 * (a : ℝ) + 4) ^ 2 /
            (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) +
          (5 * (a : ℝ) + 4) ^ 2 /
            (21 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) := by ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hsum_rat hpow_pos
    rw [mul_add] at hmul
    rw [hp']
    linarith
  · have hgt := hcore.2 hab3
    have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    have hrat : (1 : ℝ) / (3 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2) +
        (1 : ℝ) / (2 * ((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2) ≤
        (24 / 7 : ℝ) / (b : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) / (3 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) ^ 2) ≤
          (1 : ℝ) / (3 * (b : ℝ) ^ 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (b : ℝ)]
      have h2 : (1 : ℝ) / (2 * ((b : ℝ) + 2) ^ 2 * ((b : ℝ) + 4) ^ 2) ≤
          (1 : ℝ) / (2 * (b : ℝ) ^ 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (b : ℝ)]
      have h3 : (1 : ℝ) / (3 * (b : ℝ) ^ 4) + (1 : ℝ) / (2 * (b : ℝ) ^ 4) ≤
          (24 / 7 : ℝ) / (b : ℝ) ^ 4 := by
        have hb4_pos : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
        have hid3 : 1 / (3 * (b : ℝ) ^ 4) + 1 / (2 * (b : ℝ) ^ 4) =
            (5 / 6 : ℝ) / (b : ℝ) ^ 4 := by
          field_simp [hb4_pos.ne']; ring
        rw [hid3]
        exact div_le_div_of_nonneg_right (by norm_num) hb4_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrat hpow_pos.le
    rw [mul_add] at hmul
    have hid_m : (1 / 2 : ℝ) ^ b * ((24 / 7 : ℝ) / (b : ℝ) ^ 4) =
        (1 / 2 : ℝ) ^ b * (24 / 7 : ℝ) / (b : ℝ) ^ 4 := by ring
    rw [hp']
    linarith

/-- Adjacent pair error decreases strictly: `Er[a + 1, a + 2] < Er[a, a + 1]` for `a ≥ 1`. -/
theorem harmClusterEr_pair_succ_lt {a : ℕ} (ha : 1 ≤ a) :
    harmClusterEr (a + 1) (a + 2) < harmClusterEr a (a + 1) := by
  rw [harmClusterEr_pair ha, harmClusterEr_pair (by omega : 1 ≤ a + 1)]
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hpow : (1 / 2 : ℝ) ^ a = 2 * (1 / 2 : ℝ) ^ (a + 1) := by rw [pow_succ]; ring
  rw [hpow]
  push_cast
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + 1) := by positivity
  have hrat : (1 : ℝ) / (3 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) <
      2 / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((a : ℝ) + 1)]
  have hmul := mul_lt_mul_of_pos_left hrat hpow_pos
  have hid1 : (1 / 2 : ℝ) ^ (a + 1) / (3 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 1 + 1) ^ 2) =
      (1 / 2 : ℝ) ^ (a + 1) * (1 / (3 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2)) := by ring
  have hid2 : 2 * (1 / 2 : ℝ) ^ (a + 1) / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2) =
      (1 / 2 : ℝ) ^ (a + 1) * (2 / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2)) := by ring
  linarith

/-- Shifting a pair `[a, a + 1]` up by one index strictly beats keeping two adjacent pairs
`[a, a + 1]` and `[a + 2, a + 3]` before tail `[a + 4, ∞)`. -/
theorem harmPair_shift_lt_two_pairs {a : ℕ} (ha : 1 ≤ a) :
    harmClusterEr (a + 1) (a + 2) + harmTailEr (a + 3) <
      harmClusterEr a (a + 1) + harmClusterEr (a + 2) (a + 3) + harmTailEr (a + 4) := by
  have hsplit : harmTailEr (a + 3) - harmTailEr (a + 4) =
      (1 / 2 : ℝ) ^ (a + 4) * (1 / ((a : ℝ) + 3) - harmTailAv (a + 4)) ^ 2 := by
    have h := harmTailEr_eq_sub_sq (k := a + 3) (by omega)
    push_cast at h ⊢
    exact h
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha3 : (a : ℝ) + 3 ≠ 0 := by positivity
  have ha5 : (a : ℝ) + 5 ≠ 0 := by positivity
  have hd := one_div_sub_harmTailAv_succ_lt (k := a + 3) (by omega)
  have hd_nn : 0 ≤ 1 / ((a : ℝ) + 3) - harmTailAv (a + 4) := by
    have hlt := harmTailAv_lt_one_div (k := a + 4) (by omega)
    push_cast at hlt
    have hle : 1 / ((a : ℝ) + 4) ≤ 1 / ((a : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hd' : 1 / ((a : ℝ) + 3) - harmTailAv (a + 4) < 2 / (((a : ℝ) + 3) * ((a : ℝ) + 5)) := by
    push_cast at hd
    have h32 : (a : ℝ) + 3 + 2 = (a : ℝ) + 5 := by ring
    rwa [h32] at hd
  have hsq : (1 / ((a : ℝ) + 3) - harmTailAv (a + 4)) ^ 2 <
      4 / (((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2) := by
    have hsq_eq : (2 / (((a : ℝ) + 3) * ((a : ℝ) + 5))) ^ 2 =
        4 / (((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2) := by field_simp [ha3, ha5]; ring
    nlinarith
  have hpow4 : (1 / 2 : ℝ) ^ (a + 4) = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [pow_add]; ring
  have hpow1 : (1 / 2 : ℝ) ^ (a + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [pow_succ]; ring
  have hpow2 : (1 / 2 : ℝ) ^ (a + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [pow_add]; ring
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have htail_lt : harmTailEr (a + 3) - harmTailEr (a + 4) <
      (1 / 2 : ℝ) ^ a * (1 / (4 * ((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2)) := by
    rw [hsplit, hpow4]
    have hmul := mul_lt_mul_of_pos_left hsq hpow_pos
    have hid_t : (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / ((a : ℝ) + 3) - harmTailAv (a + 4)) ^ 2 =
        (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ a * (1 / ((a : ℝ) + 3) - harmTailAv (a + 4)) ^ 2) := by ring
    have hid_r : (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ a * (4 / (((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2))) =
        (1 / 2 : ℝ) ^ a * (1 / (4 * ((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2)) := by
      field_simp [ha3, ha5]; ring
    linarith
  have hpoly : (1 : ℝ) / (4 * ((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2) <
      (2 * ((a : ℝ) + 2) ^ 2 - (a : ℝ) ^ 2) /
        (6 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) +
        1 / (12 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 3) ^ 2) := by
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
    have hid : (2 * ((a : ℝ) + 2) ^ 2 - (a : ℝ) ^ 2) /
        (6 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2) +
        1 / (12 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 3) ^ 2) -
        1 / (4 * ((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2) =
        (42 * (a : ℝ) ^ 5 + 467 * (a : ℝ) ^ 4 + 2264 * (a : ℝ) ^ 3 +
          5807 * (a : ℝ) ^ 2 + 7440 * (a : ℝ) + 3600) /
          (12 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2 *
            ((a : ℝ) + 3) ^ 2 * ((a : ℝ) + 5) ^ 2) := by
      field_simp [ha0, ha1, ha2, ha3, ha5]; ring
    rw [← sub_pos, hid]
    positivity
  have hmul_poly := mul_lt_mul_of_pos_left hpoly hpow_pos
  have hp1 := harmClusterEr_pair ha
  have hp2 := harmClusterEr_pair (by omega : 1 ≤ a + 1)
  have hp3 := harmClusterEr_pair (by omega : 1 ≤ a + 2)
  push_cast at hp2 hp3
  rw [hp1, hp2, hp3, hpow1, hpow2]
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
  have h11 : (a : ℝ) + 1 + 1 = (a : ℝ) + 2 := by ring
  have h21 : (a : ℝ) + 2 + 1 = (a : ℝ) + 3 := by ring
  have hid1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a / (3 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 1 + 1) ^ 2) =
      (1 / 2 : ℝ) ^ a / (3 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2) -
        (1 / 2 : ℝ) ^ a * ((2 * ((a : ℝ) + 2) ^ 2 - (a : ℝ) ^ 2) /
          (6 * (a : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) ^ 2)) := by
    rw [h11]; field_simp [ha0, ha1, ha2]; ring
  have hid2 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ a / (3 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2 + 1) ^ 2) =
      (1 / 2 : ℝ) ^ a * (1 / (12 * ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 3) ^ 2)) := by
    rw [h21]; field_simp [ha2, ha3]; ring
  rw [hid1, hid2, mul_add] at *
  linarith

end Papers.arxiv_2507_07923
