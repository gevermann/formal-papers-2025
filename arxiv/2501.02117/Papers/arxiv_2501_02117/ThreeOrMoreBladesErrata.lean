module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.ThreeOrMoreBlades

/-!
# General-$\pi$ Case-2 Counterexamples for $m \ge 3$ (`sec:MainResults`)

This module proves, under strictly standard Lean axioms, exact rational $m = 3$ counterexamples
refuting the unguarded $m \ge 3$ optimality, high-friend-weight, Pareto-singleton, and boundary
claims of Section 3 (`sec:MainResults`) of Saber Jafarizadeh, *"Fastest mixing reversible Markov
chain on friendship graph: Trade-off between transition probabilities among friends and convergence
rate"* (arXiv:2501.02117v1) when `HasEqualBladeSums π` is omitted:
* `erratum_m3_interior_suboptimal`, `erratum_m3_high_q_given_interior`,
  `erratum_m3_not_isMinimumPoint_interior` ($\Pi \le 2\pi_0$, $\pi = (16, 12, 12, 1, 1, 1, 1)$);
* `erratum_m3_non_interior_suboptimal`, `erratum_m3_high_q_given_non_interior`,
  `erratum_m3_theorem1209_counterexample` ($\Pi > 2\pi_0$, $\pi = (16, 32, 32, 1, 1, 1, 1)$);
* `erratum_remark_201902032012_boundary_and_uniform` ($\pi = (3, 1, 1, 1, 1, 1, 1)$).
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Reusable $m = 3$ Helpers and Leaf-Symmetry Lower Bound -/

private theorem bL0 : bladeLeft (m := 3) 0 = 1 := rfl
private theorem bR0 : bladeRight (m := 3) 0 = 2 := rfl
private theorem bL1 : bladeLeft (m := 3) 1 = 3 := rfl
private theorem bR1 : bladeRight (m := 3) 1 = 4 := rfl
private theorem bL2 : bladeLeft (m := 3) 2 = 5 := rfl
private theorem bR2 : bladeRight (m := 3) 2 = 6 := rfl

private theorem starEq_1 (π : Fin (2 * 3 + 1) → ℝ) : starEquilibria π 1 = π 1 + π 2 :=
  starEquilibria_succ π 0
private theorem starEq_2 (π : Fin (2 * 3 + 1) → ℝ) : starEquilibria π 2 = π 3 + π 4 :=
  starEquilibria_succ π 1
private theorem starEq_3 (π : Fin (2 * 3 + 1) → ℝ) : starEquilibria π 3 = π 5 + π 6 :=
  starEquilibria_succ π 2

private theorem blade_sum_fin3 (π : Fin (2 * 3 + 1) → ℝ) :
    (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) =
      π 1 + π 2 + π 3 + π 4 + π 5 + π 6 := by
  rw [Fin.sum_univ_three, bL0, bR0, bL1, bR1, bL2, bR2]; ring

private theorem sum_starEquilibria_fin4 (π : Fin (2 * 3 + 1) → ℝ) (f : Fin 4 → ℝ) :
    (∑ u : Fin 4, starEquilibria π u * f u) =
      π 0 * f 0 + (π 1 + π 2) * f 1 + (π 3 + π 4) * f 2 + (π 5 + π 6) * f 3 := by
  rw [Fin.sum_univ_four, starEquilibria_zero, starEq_1, starEq_2, starEq_3]

private theorem sum_star_laplacian_fin4 (πS : Fin 4 → ℝ) (μ : Fin 3 → ℝ) (w : Fin 4 → ℝ) :
    dotProduct w (symmLaplacian (starWeightMatrix πS μ) *ᵥ w) =
      μ 0 * πS 1 * (w 0 - w 1) ^ 2 + μ 1 * πS 2 * (w 0 - w 2) ^ 2 +
        μ 2 * πS 3 * (w 0 - w 3) ^ 2 := by
  rw [dotProduct_symmLaplacian_starWeightMatrix_mulVec, Fin.sum_univ_three]; rfl

private theorem sum_avgSpoke_fin3 {π : Fin (2 * 3 + 1) → ℝ} (hπ : IsPositiveDist π)
    (q : Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) ℝ) (f : Fin 3 → ℝ) :
    (∑ i : Fin 3, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * f i) =
      (π 1 + π 2) * avgSpokeRate π q 0 * f 0 + (π 3 + π 4) * avgSpokeRate π q 1 * f 1 +
        (π 5 + π 6) * avgSpokeRate π q 2 * f 2 := by
  have hterm : ∀ i : Fin 3, q 0 (bladeLeft i) + q 0 (bladeRight i) =
      (π (bladeLeft i) + π (bladeRight i)) * avgSpokeRate π q i := fun i ↦ by
    rw [avgSpokeRate_def, mul_div_cancel₀ _ (add_pos (hπ.pos _) (hπ.pos _)).ne']
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2, bL0, bR0, bL1, bR1, bL2, bR2]

private theorem fin3_balanced_feasible {π : Fin (2 * 3 + 1) → ℝ} (hπ : IsPositiveDist π)
    {qF μ : Fin 3 → ℝ} (hq0 : ∀ i : Fin 3, 0 ≤ qF i) (hμ0 : ∀ i : Fin 3, 0 ≤ μ i)
    (hL : ∀ i : Fin 3, μ i + qF i / π (bladeLeft i) ≤ 1)
    (hR : ∀ i : Fin 3, μ i + qF i / π (bladeRight i) ≤ 1)
    (h0 : μ 0 * ((π 1 + π 2) / π 0) + μ 1 * ((π 3 + π 4) / π 0) +
      μ 2 * ((π 5 + π 6) / π 0) ≤ 1) :
    IsFeasibleGivenFriends π qF (balancedFriendshipWeights π qF μ) := by
  rw [isFeasibleGivenFriends_balancedFriendshipWeights_iff hπ]
  refine ⟨hq0, hμ0, hL, hR, ?_⟩
  rw [Fin.sum_univ_three, starSqrtRatio_sq hπ, starSqrtRatio_sq hπ, starSqrtRatio_sq hπ,
    bL0, bR0, bL1, bR1, bL2, bR2]
  exact h0

private theorem fin3_starSlem_le {π : Fin (2 * 3 + 1) → ℝ} (hπ : IsPositiveDist π)
    (μ : Fin 3 → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hle : ∀ w : Fin 4 → ℝ,
      π 0 * w 0 + (π 1 + π 2) * w 1 + (π 3 + π 4) * w 2 + (π 5 + π 6) * w 3 = 0 →
      (1 - s) * (π 0 * w 0 ^ 2 + (π 1 + π 2) * w 1 ^ 2 + (π 3 + π 4) * w 2 ^ 2 +
          (π 5 + π 6) * w 3 ^ 2) ≤
        μ 0 * (π 1 + π 2) * (w 0 - w 1) ^ 2 + μ 1 * (π 3 + π 4) * (w 0 - w 2) ^ 2 +
          μ 2 * (π 5 + π 6) * (w 0 - w 3) ^ 2 ∧
      μ 0 * (π 1 + π 2) * (w 0 - w 1) ^ 2 + μ 1 * (π 3 + π 4) * (w 0 - w 2) ^ 2 +
          μ 2 * (π 5 + π 6) * (w 0 - w 3) ^ 2 ≤
        (1 + s) * (π 0 * w 0 ^ 2 + (π 1 + π 2) * w 1 ^ 2 + (π 3 + π 4) * w 2 ^ 2 +
          (π 5 + π 6) * w 3 ^ 2)) :
    slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s := by
  rw [slem_le_iff_rayleigh (isPositiveDist_starEquilibria hπ)
    (isSymm_starWeightMatrix (starEquilibria π) μ) hs]
  intro w hw
  rw [sum_starEquilibria_fin4] at hw ⊢
  rw [sum_star_laplacian_fin4 (starEquilibria π) μ w, starEq_1, starEq_2, starEq_3]
  exact hle w hw

private theorem fin3_star_rayleigh_lower {π : Fin (2 * 3 + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (w : Fin 4 → ℝ) {N B : ℝ} (hN : 0 < N)
    (horth : π 0 * w 0 + (π 1 + π 2) * w 1 + (π 3 + π 4) * w 2 + (π 5 + π 6) * w 3 = 0)
    (hnorm : π 0 * w 0 ^ 2 + (π 1 + π 2) * w 1 ^ 2 + (π 3 + π 4) * w 2 ^ 2 +
      (π 5 + π 6) * w 3 ^ 2 = N)
    (hquad : (π 1 + π 2) * avgSpokeRate π q 0 * (w 0 - w 1) ^ 2 +
      (π 3 + π 4) * avgSpokeRate π q 1 * (w 0 - w 2) ^ 2 +
      (π 5 + π 6) * avgSpokeRate π q 2 * (w 0 - w 3) ^ 2 ≤ (1 - B) * N) : B ≤ slem π q :=
  le_slem_of_star_test_vector_lower hπ hq.isSymm hq.zero_of_not_adj w
    (by rw [sum_starEquilibria_fin4]; exact horth)
    (by rw [sum_starEquilibria_fin4, hnorm]; exact hN)
    (by rw [sum_starEquilibria_fin4, hnorm, sum_avgSpoke_fin3 hπ]; exact hquad)

private theorem fin3_star_rayleigh_upper {π : Fin (2 * 3 + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (w : Fin 4 → ℝ) {N B : ℝ} (hN : 0 < N)
    (horth : π 0 * w 0 + (π 1 + π 2) * w 1 + (π 3 + π 4) * w 2 + (π 5 + π 6) * w 3 = 0)
    (hnorm : π 0 * w 0 ^ 2 + (π 1 + π 2) * w 1 ^ 2 + (π 3 + π 4) * w 2 ^ 2 +
      (π 5 + π 6) * w 3 ^ 2 = N)
    (hquad : (1 + B) * N ≤ (π 1 + π 2) * avgSpokeRate π q 0 * (w 0 - w 1) ^ 2 +
      (π 3 + π 4) * avgSpokeRate π q 1 * (w 0 - w 2) ^ 2 +
      (π 5 + π 6) * avgSpokeRate π q 2 * (w 0 - w 3) ^ 2) : B ≤ slem π q :=
  le_slem_of_star_test_vector_upper hπ hq.isSymm hq.zero_of_not_adj w
    (by rw [sum_starEquilibria_fin4]; exact horth)
    (by rw [sum_starEquilibria_fin4, hnorm]; exact hN)
    (by rw [sum_starEquilibria_fin4, hnorm, sum_avgSpoke_fin3 hπ]; exact hquad)

private theorem slem_balanced_eq_of_friend {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qF μ : Fin m → ℝ) {s0 : ℝ} (hs0 : 0 ≤ s0)
    (hstar : slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s0)
    (hfr : ∀ i : Fin m, |friendEigenvalue π (balancedFriendshipWeights π qF μ) i| ≤ s0)
    {i₀ : Fin m} (hfr0 : friendEigenvalue π (balancedFriendshipWeights π qF μ) i₀ = -s0) :
    slem π (balancedFriendshipWeights π qF μ) = s0 := by
  refine le_antisymm ((slem_balancedFriendshipWeights_le_iff hπ qF μ s0).mpr ⟨hstar, hfr⟩) ?_
  have hle := ((slem_balancedFriendshipWeights_le_iff hπ qF μ _).mp le_rfl).2 i₀
  rw [hfr0, abs_neg, abs_of_nonneg hs0] at hle; exact hle

private theorem friend_eq_zero_of_le_starThreePlus_zero {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q)
    (hle : fmrmcWeightObj π q ≤ fmrmcWeightObj π (starThreePlusWeights π 0)) (i : Fin m) :
    q (bladeLeft i) (bladeRight i) = 0 := by
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff] at hle
  have hi := hle.2 i
  rw [starThreePlusWeights_def, balancedFriendshipWeights_bladeLeft_bladeRight, Pi.zero_apply,
    zero_div] at hi
  exact (div_eq_zero_iff.mp (le_antisymm hi (div_nonneg (hq.nonneg _ _)
    (hπ.nonneg _)))).resolve_right (hπ.ne_zero _)

private theorem one_sub_mu_sub_friend_le_slem {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) (i : Fin m)
    (hsym : π (bladeLeft i) = π (bladeRight i)) :
    1 - avgSpokeRate π q i - 2 * q (bladeLeft i) (bladeRight i) / π (bladeLeft i) ≤
      slem π q := by
  let L := bladeLeft i; let R := bladeRight i
  let x : Fin (2 * m + 1) → ℝ := Pi.single L 1 - Pi.single R 1
  have hLR : L ≠ R := bladeLeft_ne_bladeRight i
  have hxL : x L = 1 := by simp [x, L, R, hLR]
  have hxR : x R = -1 := by simp [x, L, R, hLR.symm]
  have hx0 : x 0 = 0 := by
    simp [x, L, R, (bladeLeft_ne_zero i).symm, (bladeRight_ne_zero i).symm]
  have hx_ne : ∀ j : Fin m, j ≠ i → x (bladeLeft j) = 0 ∧ x (bladeRight j) = 0 := fun j hji ↦
    ⟨by simp [x, L, R, bladeLeft_inj.not.mpr hji, bladeLeft_ne_bladeRight_of_all j i],
     by simp [x, L, R, bladeRight_inj.not.mpr hji, (bladeLeft_ne_bladeRight_of_all i j).symm]⟩
  have hsum_pair : ∀ (f : Fin (2 * m + 1) → ℝ), f 0 * x 0 = 0 →
      (∀ j : Fin m, j ≠ i → f (bladeLeft j) * x (bladeLeft j) = 0 ∧
        f (bladeRight j) * x (bladeRight j) = 0) →
      (∑ v : Fin (2 * m + 1), f v * x v) = f L * x L + f R * x R := fun f hf0 hfj ↦ by
    rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, hf0, zero_add, Finset.sum_eq_single i]
    · intro j _ hji; rw [(hfj j hji).1, (hfj j hji).2, add_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have horth : ∑ v : Fin (2 * m + 1), π v * x v = 0 := by
    rw [hsum_pair π (by rw [hx0, mul_zero])
      (fun j hji ↦ ⟨by rw [(hx_ne j hji).1, mul_zero], by rw [(hx_ne j hji).2, mul_zero]⟩),
      hxL, hxR, hsym]; ring
  have hnorm : (∑ v : Fin (2 * m + 1), π v * x v ^ 2) = 2 * π L := by
    simp_rw [show ∀ v, π v * x v ^ 2 = (π v * x v) * x v from fun v ↦ by ring]
    rw [hsum_pair (fun v ↦ π v * x v) (by rw [hx0, mul_zero])
      (fun j hji ↦ ⟨by rw [(hx_ne j hji).1, mul_zero], by rw [(hx_ne j hji).2, mul_zero]⟩),
      hxL, hxR, hsym]; ring
  have hLxL : (symmLaplacian q *ᵥ x) L = q 0 L + 2 * q L R := by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one, centerVertex_eq_zero, hx0, hxL,
      sub_zero, mul_one, hq.isSymm.apply 0 L, Finset.sum_eq_single i]
    · rw [hq.diag_zero L, zero_mul, zero_add, hxR]; ring
    · intro j _ hji
      have h1 : ¬ (friendshipGraph m).Adj L (bladeLeft j) := by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h) <;>
          first | exact bladeLeft_ne_zero j h | exact bladeLeft_ne_bladeRight_of_all j i h
      have h2 : ¬ (friendshipGraph m).Adj L (bladeRight j) := by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h) <;>
          [exact bladeRight_ne_zero j h; exact hji (bladeRight_injective m h)]
      rw [hq.zero_of_not_adj _ _ h1, hq.zero_of_not_adj _ _ h2, zero_mul, zero_mul, add_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLxR : (symmLaplacian q *ᵥ x) R = -(q 0 R + 2 * q L R) := by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one, centerVertex_eq_zero, hx0, hxR,
      sub_zero, mul_neg_one, hq.isSymm.apply 0 R, Finset.sum_eq_single i]
    · rw [hq.diag_zero R, zero_mul, add_zero, hxL, hq.isSymm.apply L R]; ring
    · intro j _ hji
      have h1 : ¬ (friendshipGraph m).Adj R (bladeLeft j) := by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h) <;>
          [exact bladeLeft_ne_zero j h; exact hji (bladeLeft_injective m h)]
      have h2 : ¬ (friendshipGraph m).Adj R (bladeRight j) := by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h) <;>
          first | exact bladeRight_ne_zero j h | exact bladeRight_ne_bladeLeft_of_all j i h
      rw [hq.zero_of_not_adj _ _ h1, hq.zero_of_not_adj _ _ h2, zero_mul, zero_mul, add_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hquad_eq : dotProduct x (symmLaplacian q *ᵥ x) =
      (avgSpokeRate π q i + 2 * q L R / π L) * (2 * π L) := by
    have hdot : dotProduct x (symmLaplacian q *ᵥ x) =
        (symmLaplacian q *ᵥ x) L * x L + (symmLaplacian q *ᵥ x) R * x R := by
      rw [show dotProduct x (symmLaplacian q *ᵥ x) =
          ∑ v : Fin (2 * m + 1), (symmLaplacian q *ᵥ x) v * x v from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      exact hsum_pair (fun v ↦ (symmLaplacian q *ᵥ x) v) (by rw [hx0, mul_zero])
        (fun j hji ↦ ⟨by rw [(hx_ne j hji).1, mul_zero], by rw [(hx_ne j hji).2, mul_zero]⟩)
    have havg : q 0 L + q 0 R = avgSpokeRate π q i * (2 * π L) := by
      rw [avgSpokeRate_def]; change q 0 L + q 0 R = (q 0 L + q 0 R) / (π L + π R) * (2 * π L)
      rw [← hsym, show π L + π L = 2 * π L by ring, div_mul_cancel₀ _ (by linarith [hπ.pos L])]
    have hLRs : (2 * q L R / π L) * (2 * π L) = 4 * q L R := by field_simp [hπ.ne_zero L]; ring
    rw [hdot, hxL, hxR, hLxL, hLxR]; linarith [havg, hLRs]
  exact le_slem_of_test_vector_lower hπ hq.isSymm x horth
    (by rw [hnorm]; linarith [hπ.pos L]) (by rw [hnorm, hquad_eq]; apply le_of_eq; ring)

/-! ### Counterexample 1 ($\Pi \le 2\pi_0$): $\pi = (16, 12, 12, 1, 1, 1, 1)$ -/

private theorem ex1_pos : IsPositiveDist (![16, 12, 12, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) :=
  (isPositiveDist_def _).mpr fun v ↦ by fin_cases v <;> norm_num

private theorem ex1_slem_val :
    starThreePlusSlem (![16, 12, 12, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) = 7 / 15 := by
  let π : Fin (2 * 3 + 1) → ℝ := ![16, 12, 12, 1, 1, 1, 1]
  have hleaf : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 28 := by
    rw [blade_sum_fin3]; norm_num [π]
  rw [starThreePlusSlem_of_le (by rw [hleaf]; norm_num [π]), hleaf]; norm_num [π]

private theorem ex1_feas (c : ℝ) (hc0 : 0 ≤ c) (hc6 : c ≤ 6) :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 12, 12, 1, 1, 1, 1]
    IsFeasibleGivenFriends π ![c, 0, 0]
      (balancedFriendshipWeights π ![c, 0, 0] ![2 / 5, 5 / 6, 5 / 6]) := by
  intro π; have hπ : IsPositiveDist π := ex1_pos
  refine fin3_balanced_feasible hπ (fun i ↦ by fin_cases i <;> norm_num; exact hc0)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ ?_) (fun i ↦ ?_) (by norm_num [π])
  · fin_cases i <;> first | (dsimp; rw [bL0]; norm_num [π]; linarith) | norm_num [π, bL1, bL2]
  · fin_cases i <;> first | (dsimp; rw [bR0]; norm_num [π]; linarith) | norm_num [π, bR1, bR2]

private theorem ex1_starSlem_eq :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 12, 12, 1, 1, 1, 1]
    slem (starEquilibria π)
      (starWeightMatrix (starEquilibria π) ![2 / 5, 5 / 6, 5 / 6]) = 3 / 8 := by
  intro π; have hπ : IsPositiveDist π := ex1_pos; let μ : Fin 3 → ℝ := ![2 / 5, 5 / 6, 5 / 6]
  apply le_antisymm
  · refine fin3_starSlem_le hπ μ (by norm_num) fun w hw ↦ ?_
    have hw0 : w 0 = -(24 * w 1 + 2 * w 2 + 2 * w 3) / 16 := by norm_num [π] at hw; linarith
    have hpi : π 0 = 16 ∧ π 1 + π 2 = 24 ∧ π 3 + π 4 = 2 ∧ π 5 + π 6 = 2 := by norm_num [π]
    have hμ : μ 0 = 2 / 5 ∧ μ 1 = 5 / 6 ∧ μ 2 = 5 / 6 := by norm_num [μ]
    rw [hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2, hμ.1, hμ.2.1, hμ.2.2, hw0]
    exact ⟨by linarith [show 0 ≤ 30 * (w 1 + 17 / 120 * w 2 + 17 / 120 * w 3) ^ 2 +
        133 / 480 * (w 2 - 67 / 133 * w 3) ^ 2 + 55 / 266 * w 3 ^ 2 by positivity],
      by linarith [show 0 ≤ 15 * (w 1 - 2 / 15 * w 2 - 2 / 15 * w 3) ^ 2 +
        13 / 24 * (w 2 - w 3) ^ 2 by positivity]⟩
  · let w : Fin 4 → ℝ := ![-39, 16, 60, 60]
    refine le_slem_of_test_vector_upper (isPositiveDist_starEquilibria hπ)
      (isSymm_starWeightMatrix _ μ) w (by rw [sum_starEquilibria_fin4]; norm_num [π, w])
      (by rw [sum_starEquilibria_fin4]; norm_num [π, w]) ?_
    rw [sum_starEquilibria_fin4, sum_star_laplacian_fin4 _ μ w, starEq_1, starEq_2, starEq_3]
    norm_num [π, μ, w]

/-- Counterexample 1 (interior regime $\Pi = 28 \le 32 = 2\pi_0$): for
$\pi = (16, 12, 12, 1, 1, 1, 1)$, feasible `qF = ![3, 0, 0]` within `starThreePlusLimit` achieves
SLEM $3 / 8 < 7 / 15 = \mathrm{starThreePlusSlem}\,\pi$, refuting `eq:Eq201807237981`,
`eq:Eq201807237991`, and `remark:star`. -/
theorem erratum_m3_interior_suboptimal :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 12, 12, 1, 1, 1, 1]
    let qF : Fin 3 → ℝ := ![3, 0, 0]
    let q := balancedFriendshipWeights π qF ![2 / 5, 5 / 6, 5 / 6]
    IsPositiveDist π ∧ (∀ i, 0 ≤ qF i ∧ qF i ≤ starThreePlusLimit π i) ∧
      IsFeasibleGivenFriends π qF q ∧ slem π q = 3 / 8 ∧ 3 / 8 < starThreePlusSlem π := by
  intro π qF q; have hπ : IsPositiveDist π := ex1_pos
  have hlim : ∀ i : Fin 3, 0 ≤ qF i ∧ qF i ≤ starThreePlusLimit π i := fun i ↦ by
    rw [starThreePlusLimit_def, ex1_slem_val]
    fin_cases i <;> norm_num [qF, π, bL0, bR0, bL1, bR1, bL2, bR2]
  have hslem : slem π q = 3 / 8 := by
    dsimp [q]; rw [slem_eq_starSlem_of_abs_friend_le hπ (fun i ↦ by
      rw [friendEigenvalue_balancedFriendshipWeights hπ, ex1_starSlem_eq]
      fin_cases i <;> norm_num [qF, π, bL0, bR0, bL1, bR1, bL2, bR2])]
    exact ex1_starSlem_eq
  exact ⟨hπ, hlim, ex1_feas 3 (by norm_num) (by norm_num), hslem, by rw [ex1_slem_val]; norm_num⟩

/-- Counterexample 1 above limit (refuting `lemma:star-high-q-given` for $\Pi \le 2\pi_0$): for
$\pi = (16, 12, 12, 1, 1, 1, 1)$, $q_F = (6, 0, 0) > (28/5, 0, 0)$ yields SLEM $2 / 5 < 7 / 15$.
-/
theorem erratum_m3_high_q_given_interior :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 12, 12, 1, 1, 1, 1]
    let qF : Fin 3 → ℝ := ![6, 0, 0]
    let q := balancedFriendshipWeights π qF ![2 / 5, 5 / 6, 5 / 6]
    IsPositiveDist π ∧ starThreePlusLimit π 0 < qF 0 ∧
      IsFeasibleGivenFriends π qF q ∧ slem π q = 2 / 5 ∧ 2 / 5 < starThreePlusSlem π := by
  intro π qF q; have hπ : IsPositiveDist π := ex1_pos
  have hhigh : starThreePlusLimit π 0 < qF 0 := by
    rw [starThreePlusLimit_def, ex1_slem_val, bL0, bR0]; norm_num [π, qF]
  have hslem : slem π q = 2 / 5 := slem_balanced_eq_of_friend hπ qF ![2 / 5, 5 / 6, 5 / 6]
    (by norm_num) (by rw [ex1_starSlem_eq]; norm_num)
    (fun i ↦ by
      rw [friendEigenvalue_balancedFriendshipWeights hπ]
      fin_cases i <;> norm_num [qF, π, bL0, bR0, bL1, bR1, bL2, bR2])
    (by rw [friendEigenvalue_balancedFriendshipWeights hπ, bL0, bR0]; norm_num [qF, π])
  exact ⟨hπ, hhigh, ex1_feas 6 (by norm_num) (by norm_num), hslem, by rw [ex1_slem_val]; norm_num⟩

/-- Counterexample 1 refutation of `theorem1209` (no minimum point in $\Pi \le 2\pi_0$): for
$\pi = (16, 12, 12, 1, 1, 1, 1)$, Problem (10) admits no minimum point
(`¬ ∃ q, IsMinimumPoint π q`). -/
theorem erratum_m3_not_isMinimumPoint_interior :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 12, 12, 1, 1, 1, 1]
    IsPositiveDist π ∧ (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) ≤ 2 * π 0 ∧
      ¬ ∃ q, IsMinimumPoint π q := by
  intro π; have hπ : IsPositiveDist π := ex1_pos
  have hleaf : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 28 := by
    rw [blade_sum_fin3]; norm_num [π]
  refine ⟨hπ, by rw [hleaf]; norm_num [π], ?_⟩
  rintro ⟨q, hqmin⟩
  have hq : IsFeasibleFriendshipWeights π q := (isMinimumPoint_def π q).mp hqmin |>.1
  have hq0 : IsFeasibleFriendshipWeights π (starThreePlusWeights π 0) :=
    ((isFeasibleGivenFriends_def _ _ _).mp (starThreePlusWeights_feasible hπ
      (fun _ ↦ le_rfl) (fun i ↦ starThreePlusLimit_nonneg hπ i))).1
  have hqF0 := friend_eq_zero_of_le_starThreePlus_zero hπ hq
    (((isMinimumPoint_def π q).mp hqmin).2 _ hq0)
  obtain ⟨_, _, h1feas, h1slem, _⟩ := erratum_m3_interior_suboptimal
  have hle1 := ((isMinimumPoint_def π q).mp hqmin).2 _
    ((isFeasibleGivenFriends_def _ _ _).mp h1feas).1
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff] at hle1
  have hs_le : slem π q ≤ 3 / 8 := by linarith [hle1.1, h1slem]
  have hmu : ∀ i : Fin 3, 1 - slem π q ≤ avgSpokeRate π q i := fun i ↦ by
    have hb := one_sub_mu_sub_friend_le_slem hπ hq i (by
      fin_cases i <;> norm_num [π, bL0, bR0, bL1, bR1, bL2, bR2])
    rw [hqF0 i, mul_zero, zero_div, sub_zero] at hb; linarith
  let w : Fin 4 → ℝ := ![-(7 / 4), 1, 1, 1]
  have hs_ge := fin3_star_rayleigh_upper hπ hq w (N := 77) (B := 7 / 15) (by norm_num)
    (by norm_num [π, w]) (by norm_num [π, w]) (by
      have hpi : π 1 + π 2 = 24 ∧ π 3 + π 4 = 2 ∧ π 5 + π 6 = 2 := by norm_num [π]
      have hwv : (w 0 - w 1) ^ 2 = 121 / 16 ∧ (w 0 - w 2) ^ 2 = 121 / 16 ∧
          (w 0 - w 3) ^ 2 = 121 / 16 := by norm_num [w]
      rw [hpi.1, hpi.2.1, hpi.2.2, hwv.1, hwv.2.1, hwv.2.2]; linarith [hmu 0, hmu 1, hmu 2])
  linarith

/-! ### Counterexample 2 ($\Pi > 2\pi_0$): $\pi = (16, 32, 32, 1, 1, 1, 1)$ -/

private theorem ex2_pos : IsPositiveDist (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) :=
  (isPositiveDist_def _).mpr fun v ↦ by fin_cases v <;> norm_num

private theorem ex2_slem_val :
    starThreePlusSlem (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) = 13 / 17 := by
  let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
  have hleaf : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 68 := by
    rw [blade_sum_fin3]; norm_num [π]
  rw [starThreePlusSlem_of_gt (by rw [hleaf]; norm_num [π]), hleaf]; norm_num [π]

private theorem ex2_feas (c : ℝ) (hc0 : 0 ≤ c) (hc25 : c ≤ 25) :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
    IsFeasibleGivenFriends π ![c, 0, 0]
      (balancedFriendshipWeights π ![c, 0, 0] ![1 / 5, 4 / 5, 4 / 5]) := by
  intro π; have hπ : IsPositiveDist π := ex2_pos
  refine fin3_balanced_feasible hπ (fun i ↦ by fin_cases i <;> norm_num; exact hc0)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ ?_) (fun i ↦ ?_) (by norm_num [π])
  · fin_cases i <;> first | (dsimp; rw [bL0]; norm_num [π]; linarith) | norm_num [π, bL1, bL2]
  · fin_cases i <;> first | (dsimp; rw [bR0]; norm_num [π]; linarith) | norm_num [π, bR1, bR2]

private theorem ex2_starSlem_eq :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
    slem (starEquilibria π)
      (starWeightMatrix (starEquilibria π) ![1 / 5, 4 / 5, 4 / 5]) = 2 / 5 := by
  intro π; have hπ : IsPositiveDist π := ex2_pos; let μ : Fin 3 → ℝ := ![1 / 5, 4 / 5, 4 / 5]
  apply le_antisymm
  · refine fin3_starSlem_le hπ μ (by norm_num) fun w hw ↦ ?_
    have hw0 : w 0 = -(64 * w 1 + 2 * w 2 + 2 * w 3) / 16 := by norm_num [π] at hw; linarith
    have hpi : π 0 = 16 ∧ π 1 + π 2 = 64 ∧ π 3 + π 4 = 2 ∧ π 5 + π 6 = 2 := by norm_num [π]
    have hμ : μ 0 = 1 / 5 ∧ μ 1 = 4 / 5 ∧ μ 2 = 4 / 5 := by norm_num [μ]
    rw [hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2, hμ.1, hμ.2.1, hμ.2.2, hw0]
    exact ⟨by linarith [show 0 ≤ 896 / 5 * (w 1 + 1 / 16 * w 2 + 1 / 16 * w 3) ^ 2 +
        1 / 5 * (w 2 - w 3) ^ 2 by positivity],
      by linarith [show 0 ≤ 384 / 5 * (w 1 - 1 / 16 * w 2 - 1 / 16 * w 3) ^ 2 +
        3 / 5 * (w 2 - w 3) ^ 2 by positivity]⟩
  · let w : Fin 4 → ℝ := ![2, -1, 8, 8]
    refine le_slem_of_test_vector_lower (isPositiveDist_starEquilibria hπ)
      (isSymm_starWeightMatrix _ μ) w (by rw [sum_starEquilibria_fin4]; norm_num [π, w])
      (by rw [sum_starEquilibria_fin4]; norm_num [π, w]) ?_
    rw [sum_starEquilibria_fin4, sum_star_laplacian_fin4 _ μ w, starEq_1, starEq_2, starEq_3]
    norm_num [π, μ, w]

/-- Counterexample 2 (non-interior regime $\Pi = 68 > 32 = 2\pi_0$): for
$\pi = (16, 32, 32, 1, 1, 1, 1)$, feasible `qF = ![12, 0, 0]` within `starThreePlusLimit` achieves
SLEM $2 / 5 < 13 / 17 = \mathrm{starThreePlusSlem}\,\pi$, refuting `eq:Eq201807278235`,
`eq:Eq201807278283`, and `remark:star`. -/
theorem erratum_m3_non_interior_suboptimal :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
    let qF : Fin 3 → ℝ := ![12, 0, 0]
    let q := balancedFriendshipWeights π qF ![1 / 5, 4 / 5, 4 / 5]
    IsPositiveDist π ∧ (∀ i, 0 ≤ qF i ∧ qF i ≤ starThreePlusLimit π i) ∧
      IsFeasibleGivenFriends π qF q ∧ slem π q = 2 / 5 ∧ 2 / 5 < starThreePlusSlem π := by
  intro π qF q; have hπ : IsPositiveDist π := ex2_pos
  have hlim : ∀ i : Fin 3, 0 ≤ qF i ∧ qF i ≤ starThreePlusLimit π i := fun i ↦ by
    rw [starThreePlusLimit_def, ex2_slem_val]
    fin_cases i <;> norm_num [qF, π, bL0, bR0, bL1, bR1, bL2, bR2]
  have hslem : slem π q = 2 / 5 := by
    dsimp [q]; rw [slem_eq_starSlem_of_abs_friend_le hπ (fun i ↦ by
      rw [friendEigenvalue_balancedFriendshipWeights hπ, ex2_starSlem_eq]
      fin_cases i <;> norm_num [qF, π, bL0, bR0, bL1, bR1, bL2, bR2])]
    exact ex2_starSlem_eq
  exact ⟨hπ, hlim, ex2_feas 12 (by norm_num) (by norm_num), hslem, by rw [ex2_slem_val]; norm_num⟩

/-- Counterexample 2 above limit (refuting `lemma:star-high-q-given` for $\Pi > 2\pi_0$): for
$\pi = (16, 32, 32, 1, 1, 1, 1)$, $q_F = (25, 0, 0) > (416/17, 0, 0)$ yields SLEM
$61 / 80 < 13 / 17$. -/
theorem erratum_m3_high_q_given_non_interior :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
    let qF : Fin 3 → ℝ := ![25, 0, 0]
    let q := balancedFriendshipWeights π qF ![1 / 5, 4 / 5, 4 / 5]
    IsPositiveDist π ∧ starThreePlusLimit π 0 < qF 0 ∧
      IsFeasibleGivenFriends π qF q ∧ slem π q = 61 / 80 ∧ 61 / 80 < starThreePlusSlem π := by
  intro π qF q; have hπ : IsPositiveDist π := ex2_pos
  have hhigh : starThreePlusLimit π 0 < qF 0 := by
    rw [starThreePlusLimit_def, ex2_slem_val, bL0, bR0]; norm_num [π, qF]
  have hslem : slem π q = 61 / 80 := slem_balanced_eq_of_friend hπ qF ![1 / 5, 4 / 5, 4 / 5]
    (by norm_num) (by rw [ex2_starSlem_eq]; norm_num)
    (fun i ↦ by
      rw [friendEigenvalue_balancedFriendshipWeights hπ]
      fin_cases i <;> norm_num [qF, π, bL0, bR0, bL1, bR1, bL2, bR2])
    (by rw [friendEigenvalue_balancedFriendshipWeights hπ, bL0, bR0]; norm_num [qF, π])
  exact ⟨hπ, hhigh, ex2_feas 25 (by norm_num) (by norm_num), hslem, by rw [ex2_slem_val]; norm_num⟩

private theorem ex2_q0_starSlem_le :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
    slem (starEquilibria π)
      (starWeightMatrix (starEquilibria π) (fun _ ↦ starThreePlusMu π)) ≤ 13 / 17 := by
  intro π; have hπ : IsPositiveDist π := ex2_pos
  have hmu_val : starThreePlusMu π = 4 / 17 := by rw [starThreePlusMu_def, ex2_slem_val]; norm_num
  refine fin3_starSlem_le hπ (fun _ ↦ starThreePlusMu π) (by norm_num) fun w hw ↦ ?_
  have hw0 : w 0 = -(64 * w 1 + 2 * w 2 + 2 * w 3) / 16 := by norm_num [π] at hw; linarith
  have hpi : π 0 = 16 ∧ π 1 + π 2 = 64 ∧ π 3 + π 4 = 2 ∧ π 5 + π 6 = 2 := by norm_num [π]
  rw [hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2, hmu_val, hw0]
  exact ⟨by linarith [show 0 ≤ 5376 / 17 * (w 1 + 1 / 32 * w 2 + 1 / 32 * w 3) ^ 2 by positivity],
    by linarith [show 0 ≤ 2944 / 17 * (w 1 + 5 / 368 * w 2 + 5 / 368 * w 3) ^ 2 +
      4849 / 1564 * (w 2 + 5 / 373 * w 3) ^ 2 + 19656 / 6341 * w 3 ^ 2 by positivity]⟩

private theorem ex2_qf_zero_slem_ge {q : Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) q)
    (hqF : ∀ i : Fin 3, q (bladeLeft i) (bladeRight i) = 0) :
    13 / 17 ≤ slem (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) q := by
  let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]; have hπ : IsPositiveDist π := ex2_pos
  have hpi : π 0 = 16 ∧ π 1 + π 2 = 64 ∧ π 3 + π 4 = 2 ∧ π 5 + π 6 = 2 := by norm_num [π]
  have hmu : ∀ i : Fin 3, 1 - slem π q ≤ avgSpokeRate π q i := fun i ↦ by
    have hb := one_sub_mu_sub_friend_le_slem hπ hq i
      (by fin_cases i <;> norm_num [π, bL0, bR0, bL1, bR1, bL2, bR2])
    rw [hqF i, mul_zero, zero_div, sub_zero] at hb; linarith
  have hsc := sum_spoke_le_center hq
  have hm1 := sum_avgSpoke_fin3 hπ q (fun _ ↦ 1); simp only [mul_one] at hm1
  rw [hm1, hpi.2.1, hpi.2.2.1, hpi.2.2.2] at hsc; linarith [hmu 0, hmu 1, hmu 2, hpi.1]

private theorem ex2_global_lower_bound
    {q : Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) q) :
    2 / 5 ≤ slem (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) q ∧
      (slem (![16, 32, 32, 1, 1, 1, 1] : Fin (2 * 3 + 1) → ℝ) q ≤ 2 / 5 →
        32 / 5 ≤ q (bladeLeft 0) (bladeRight 0)) := by
  let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]; have hπ : IsPositiveDist π := ex2_pos
  let μ0 := avgSpokeRate π q 0; let μ1 := avgSpokeRate π q 1; let μ2 := avgSpokeRate π q 2
  have hpi : π 0 = 16 ∧ π 1 + π 2 = 64 ∧ π 3 + π 4 = 2 ∧ π 5 + π 6 = 2 := by norm_num [π]
  have hhub : 32 * μ0 + μ1 + μ2 ≤ 8 := by
    have hsc := sum_spoke_le_center hq; have hm1 := sum_avgSpoke_fin3 hπ q (fun _ ↦ 1)
    simp only [mul_one] at hm1; rw [hm1, hpi.2.1, hpi.2.2.1, hpi.2.2.2] at hsc; linarith [hpi.1]
  have hb1 : 1 - (3 / 2 * μ0 + 3 / 16 * (μ1 + μ2)) ≤ slem π q :=
    fin3_star_rayleigh_lower hπ hq ![2, -1, 8, 8] (N := 384) (by norm_num)
      (by norm_num [π]) (by norm_num [π]) <| by
        rw [hpi.2.1, hpi.2.2.1, hpi.2.2.2]
        exact le_of_eq (by change 64 * μ0 * _ + 2 * μ1 * _ + 2 * μ2 * _ = _; norm_num; ring)
  have hb2 : 7 / 2 * μ0 + 7 / 16 * (μ1 + μ2) - 1 ≤ slem π q :=
    fin3_star_rayleigh_upper hπ hq ![-6, 1, 8, 8] (N := 896) (by norm_num)
      (by norm_num [π]) (by norm_num [π]) <| by
        rw [hpi.2.1, hpi.2.2.1, hpi.2.2.2]
        exact le_of_eq (by change _ = 64 * μ0 * _ + 2 * μ1 * _ + 2 * μ2 * _; norm_num; ring)
  refine ⟨by linarith, fun hsle ↦ ?_⟩
  have hμ0_le : μ0 ≤ 1 / 5 := by linarith
  have hfr := one_sub_mu_sub_friend_le_slem hπ hq 0 (by rw [bL0, bR0]; norm_num [π])
  rw [show π (bladeLeft 0) = 32 by rw [bL0]; norm_num [π]] at hfr; linarith

/-- Complete Case-2 refutation of `theorem1209` and `remark:star` in the $\Pi > 2\pi_0$ regime:
for $\pi = (16, 32, 32, 1, 1, 1, 1)$, both `q0 = starThreePlusWeights π 0` (SLEM $13/17$) and
`qStar = balancedFriendshipWeights π ![32/5, 0, 0] ![1/5, 4/5, 4/5]` (SLEM $2/5$) are Pareto
optimal with distinct objective vectors; hence no minimum point exists and the Pareto frontier is
not a singleton. -/
theorem erratum_m3_theorem1209_counterexample :
    let π : Fin (2 * 3 + 1) → ℝ := ![16, 32, 32, 1, 1, 1, 1]
    let q0 := starThreePlusWeights π 0
    let qStar := balancedFriendshipWeights π ![32 / 5, 0, 0] ![1 / 5, 4 / 5, 4 / 5]
    IsPositiveDist π ∧ IsParetoOptimal π q0 ∧ IsParetoOptimal π qStar ∧
      fmrmcWeightObj π q0 ≠ fmrmcWeightObj π qStar ∧
      (¬ ∃ q, IsMinimumPoint π q) ∧
      (¬ ∃ y, fmrmcWeightObj π '' {q | IsParetoOptimal π q} = {y}) := by
  intro π q0 qStar; have hπ : IsPositiveDist π := ex2_pos
  have hq0_feas : IsFeasibleFriendshipWeights π q0 :=
    ((isFeasibleGivenFriends_def _ _ _).mp (starThreePlusWeights_feasible hπ
      (fun _ ↦ le_rfl) (fun i ↦ starThreePlusLimit_nonneg hπ i))).1
  have hq0_slem : slem π q0 = 13 / 17 := by
    apply le_antisymm
    · dsimp [q0]; rw [starThreePlusWeights_def, slem_balancedFriendshipWeights_le_iff hπ]
      refine ⟨ex2_q0_starSlem_le, fun i ↦ ?_⟩
      rw [friendEigenvalue_balancedFriendshipWeights hπ, Pi.zero_apply, zero_mul, zero_div,
        sub_zero, starThreePlusMu_def, ex2_slem_val]; norm_num
    · exact ex2_qf_zero_slem_ge hq0_feas fun i ↦ by
        dsimp [q0]
        rw [starThreePlusWeights_def, balancedFriendshipWeights_bladeLeft_bladeRight, Pi.zero_apply]
  have hqStar_feas : IsFeasibleFriendshipWeights π qStar :=
    ((isFeasibleGivenFriends_def _ _ _).mp (ex2_feas (32 / 5) (by norm_num) (by norm_num))).1
  have hqStar_slem : slem π qStar = 2 / 5 := by
    dsimp [qStar]; rw [slem_eq_starSlem_of_abs_friend_le hπ (fun i ↦ by
      rw [friendEigenvalue_balancedFriendshipWeights hπ, ex2_starSlem_eq]
      fin_cases i <;> norm_num [π, bL0, bR0, bL1, bR1, bL2, bR2])]
    exact ex2_starSlem_eq
  have hpo0 : IsParetoOptimal π q0 := by
    rw [isParetoOptimal_def]; refine ⟨hq0_feas, fun q' hq' hle ↦ ?_⟩
    have hq'0 := friend_eq_zero_of_le_starThreePlus_zero hπ hq' hle
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff] at hle
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def,
      le_antisymm (by linarith [hle.1, hq0_slem]) (ex2_qf_zero_slem_ge hq' hq'0), hq0_slem]
    congr 1; ext i; rw [hq'0 i]; dsimp [q0]
    rw [starThreePlusWeights_def, balancedFriendshipWeights_bladeLeft_bladeRight, Pi.zero_apply]
  have hpoStar : IsParetoOptimal π qStar := by
    rw [isParetoOptimal_def]; refine ⟨hqStar_feas, fun q' hq' hle ↦ ?_⟩
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff] at hle
    have hlb := ex2_global_lower_bound hq'; have hs_le : slem π q' ≤ 2 / 5 := by linarith [hle.1]
    have h0 : q' (bladeLeft 0) (bladeRight 0) = qStar (bladeLeft 0) (bladeRight 0) := by
      have hi := hle.2 0; dsimp [qStar] at hi ⊢
      rw [balancedFriendshipWeights_bladeLeft_bladeRight] at hi ⊢
      rw [show π (bladeLeft 0) = 32 by rw [bL0]; norm_num [π]] at hi
      exact le_antisymm ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 32)).mp hi)
        (hlb.2 hs_le)
    have h12 : ∀ j : Fin 3, j ≠ 0 →
        q' (bladeLeft j) (bladeRight j) = qStar (bladeLeft j) (bladeRight j) := fun j hj ↦ by
      have hi := hle.2 j; dsimp [qStar] at hi ⊢
      rw [balancedFriendshipWeights_bladeLeft_bladeRight] at hi ⊢
      have hz : (![32 / 5, 0, 0] : Fin 3 → ℝ) j = 0 := by fin_cases j <;> [contradiction; rfl; rfl]
      rw [hz, zero_div] at hi
      rw [(div_eq_zero_iff.mp (le_antisymm hi (div_nonneg (hq'.nonneg _ _)
        (hπ.nonneg _)))).resolve_right (hπ.ne_zero _), hz]
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def, le_antisymm hs_le hlb.1, hqStar_slem]
    congr 1; ext i; congr 1; fin_cases i <;>
      first | exact h0 | exact h12 _ (by decide)
  have hneq : fmrmcWeightObj π q0 ≠ fmrmcWeightObj π qStar := fun h ↦ by
    have h0 := congrFun h 0
    rw [fmrmcWeightObj_zero, fmrmcWeightObj_zero, hq0_slem, hqStar_slem] at h0; norm_num at h0
  have hno : ¬ ∃ y, fmrmcWeightObj π '' {q | IsParetoOptimal π q} = {y} := by
    rintro ⟨y, hy⟩
    have hy_eq : ∀ q, IsParetoOptimal π q → fmrmcWeightObj π q = y := fun q hq ↦ by
      rw [← Set.mem_singleton_iff, ← hy]; exact ⟨q, hq, rfl⟩
    exact hneq ((hy_eq q0 hpo0).trans (hy_eq qStar hpoStar).symm)
  refine ⟨hπ, hpo0, hpoStar, hneq, ?_, hno⟩
  rintro ⟨q, hmin⟩
  exact hno ⟨fmrmcWeightObj π q, image_paretoOptimal_eq_singleton_of_isMinimumPoint hmin⟩

/-! ### Counterexample to `remark:201902032012` Boundary Strictness and Hub Uniformity -/

/-- Counterexample to the strict inequalities and hub non-uniformity assertion in
`remark:201902032012`: at $\pi = (3, 1, 1, 1, 1, 1, 1)$ ($\Pi = 6 = 2\pi_0$), the optimal SLEM is
$1 / 2$ (neither $< 1/2$ nor $> 1/2$) and all hub-to-leaf transition probabilities $P_{0, u}$ are
equal ($1 / 6$). -/
theorem erratum_remark_201902032012_boundary_and_uniform :
    let π : Fin (2 * 3 + 1) → ℝ := ![3, 1, 1, 1, 1, 1, 1]
    let q0 := starThreePlusWeights π 0
    IsPositiveDist π ∧ (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 2 * π 0 ∧
      slem π q0 = 1 / 2 ∧
      ∀ u v : Fin (2 * 3 + 1), u ≠ 0 → v ≠ 0 →
        transitionMatrix π q0 0 u = transitionMatrix π q0 0 v := by
  intro π q0
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun v ↦ by fin_cases v <;> norm_num [π]
  have heq : HasEqualBladeSums π := (hasEqualBladeSums_def π).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [π, bL0, bR0, bL1, bR1, bL2, bR2]
  have hbound : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 2 * π 0 := by
    rw [blade_sum_fin3]; norm_num [π]
  have hrem := remark_201902032012_equalBladeSums (by omega : 3 ≤ 3) hπ heq
  have h1 : ∀ x : Fin (2 * 3 + 1), x ≠ 0 → π x = 1 := fun x hx ↦ by
    fin_cases x <;> first | exact absurd rfl hx | norm_num [π]
  refine ⟨hπ, hbound, hrem.1.2.1 hbound, fun u v hu hv ↦ ?_⟩
  rw [hrem.2.2 u hu, hrem.2.2 v hv, h1 u hu, h1 v hv]

end arxiv_2501_02117

end Papers
