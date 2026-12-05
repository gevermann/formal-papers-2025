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

public import Papers.arxiv_2501_02117.ThreeOrMoreBladesDefs

/-!
# Repaired Optimal Formulas, High-$q$ Uniqueness, and Pareto Singleton for $m \ge 3$

This module formalizes the repaired $m \ge 3$ results of Section 3 (`sec:MainResults`) of
Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on friendship graph: Trade-off between
transition probabilities among friends and convergence rate"* (arXiv:2501.02117v1) under the
required `HasEqualBladeSums π` condition ($\pi_{2i-1} + \pi_{2i} = \pi_{2j-1} + \pi_{2j}$), using
only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_02117.slem_star_const_le_starThreePlusSlem`,
  `Papers.arxiv_2501_02117.slem_starThreePlusWeights_eq`: exact SLEM value `starThreePlusSlem π`
  for `starThreePlusWeights π qFriend` inside the friend-weight limits.
* `Papers.arxiv_2501_02117.starThreePlus_avgSpokeRate_eq_mu_of_slem_le`,
  `Papers.arxiv_2501_02117.starThreePlus_hasBalancedSpokeRatios_of_slem_le`,
  `Papers.arxiv_2501_02117.starThreePlus_spokeRate_eq_mu_of_slem_le`,
  `Papers.arxiv_2501_02117.starThreePlus_friend_le_limit_of_slem_le`: $m \ge 3$ rigidity forcing
  spoke balance, spoke rate `starThreePlusMu π`, and friend limits at optimality.
* `Papers.arxiv_2501_02117.starThreePlusWeights_optimal_within_limit`,
  `Papers.arxiv_2501_02117.starThreePlus_high_q_given` (`lemma:star-high-q-given`),
  `Papers.arxiv_2501_02117.isMinimumPoint_starThreePlusWeights_zero` (`theorem1209`),
  `Papers.arxiv_2501_02117.image_paretoOptimal_starThreePlus`,
  `Papers.arxiv_2501_02117.isMinimumTransition_starThreePlus_zero`,
  `Papers.arxiv_2501_02117.image_paretoOptimalTransition_starThreePlus`,
  `Papers.arxiv_2501_02117.remark_201902032012_equalBladeSums`: repaired headline theorems.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Equal-Blade-Sum Star Spectrum and Exact SLEM Within Limits -/

private theorem blade_sum_pos_m {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) : 0 < ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i)) :=
  Finset.sum_pos' (fun _ _ ↦ (add_pos (hπ.pos _) (hπ.pos _)).le)
    ⟨⟨0, hm⟩, Finset.mem_univ _, add_pos (hπ.pos _) (hπ.pos _)⟩

/-- For $1 \le m$ and `HasEqualBladeSums π`, the reduced star chain with uniform spoke rate
`starThreePlusMu π` satisfies `slem πS qS ≤ starThreePlusSlem π`. -/
theorem slem_star_const_le_starThreePlusSlem {m : ℕ} (hm : 1 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) :
    slem (starEquilibria π)
        (starWeightMatrix (starEquilibria π) (fun _ ↦ starThreePlusMu π)) ≤
      starThreePlusSlem π := by
  let πS := starEquilibria π
  let μStar := starThreePlusMu π
  let sStar := starThreePlusSlem π
  let qS := starWeightMatrix πS (fun _ ↦ μStar)
  have hπS : IsPositiveDist πS := isPositiveDist_starEquilibria hπ
  have hqS : qS.IsSymm := isSymm_starWeightMatrix πS (fun _ ↦ μStar)
  rw [slem_le_iff_rayleigh hπS hqS (starThreePlusSlem_nonneg hπ)]
  intro w hw
  let i₀ : Fin m := ⟨0, hm⟩
  let B : ℝ := π (bladeLeft i₀) + π (bladeRight i₀)
  let leafSum : ℝ := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hB_pos : 0 < B := add_pos (hπ.pos _) (hπ.pos _)
  have h0_pos : 0 < π 0 := hπ.pos 0
  have h0_ne : π 0 ≠ 0 := h0_pos.ne'
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have heq' := (hasEqualBladeSums_def π).mp heq
  have hπS_succ : ∀ i : Fin m, πS i.succ = B := fun i ↦ by
    dsimp [πS]; rw [starEquilibria_succ]; exact heq' i i₀
  have hleaf_eq : leafSum = (m : ℝ) * B := heq.sum_blade_eq_mul i₀
  have hleaf_pos : 0 < leafSum := blade_sum_pos_m hm hπ
  let S : ℝ := (∑ i : Fin m, w i.succ) / m
  let V : ℝ := ∑ i : Fin m, (w i.succ - S) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_diff : ∑ i : Fin m, (w i.succ - S) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [S]
    rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
  have hw0 : w 0 = -(leafSum / π 0) * S := by
    dsimp [πS] at hw
    rw [Fin.sum_univ_succ, starEquilibria_zero] at hw
    have hsucc : (∑ i : Fin m, πS i.succ * w i.succ) = leafSum * S := by
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [hπS_succ i], ← Finset.mul_sum]
      have hS_eq : ∑ i : Fin m, w i.succ = (m : ℝ) * S := by
        dsimp [S]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
      rw [hS_eq, hleaf_eq]; ring
    dsimp [πS] at hsucc
    rw [hsucc] at hw
    field_simp [h0_ne]; linarith
  have hsq_sum : (∑ i : Fin m, w i.succ ^ 2) = V + (m : ℝ) * S ^ 2 := by
    have hpt : ∀ i : Fin m, w i.succ ^ 2 = (w i.succ - S) ^ 2 + 2 * S * (w i.succ - S) + S ^ 2 :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_diff, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hnorm : (∑ u : Fin (m + 1), πS u * w u ^ 2) =
      leafSum * (π 0 + leafSum) / π 0 * S ^ 2 + B * V := by
    dsimp [πS]
    rw [Fin.sum_univ_succ, starEquilibria_zero]
    have hsucc : (∑ i : Fin m, πS i.succ * w i.succ ^ 2) = B * (V + (m : ℝ) * S ^ 2) := by
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [hπS_succ i], ← Finset.mul_sum, hsq_sum]
    dsimp [πS] at hsucc
    rw [hsucc, hw0, hleaf_eq]
    field_simp [h0_ne]; ring
  have hdiff_sq : (∑ i : Fin m, (w 0 - w i.succ) ^ 2) = (m : ℝ) * (w 0 - S) ^ 2 + V := by
    have hpt : ∀ i : Fin m, (w 0 - w i.succ) ^ 2 =
        (w 0 - S) ^ 2 - 2 * (w 0 - S) * (w i.succ - S) + (w i.succ - S) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_diff,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hlap : dotProduct w (symmLaplacian qS *ᵥ w) =
      μStar * leafSum * ((π 0 + leafSum) / π 0) ^ 2 * S ^ 2 + μStar * B * V := by
    rw [dotProduct_symmLaplacian_starWeightMatrix_mulVec]
    have hfac : (∑ i : Fin m, μStar * πS i.succ * (w 0 - w i.succ) ^ 2) =
        μStar * B * ∑ i : Fin m, (w 0 - w i.succ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hπS_succ i]
    rw [hfac, hdiff_sq, hw0, mul_add]
    have hm_sub : μStar * B * ((m : ℝ) * (-(leafSum / π 0) * S - S) ^ 2) =
        μStar * leafSum * ((π 0 + leafSum) / π 0) ^ 2 * S ^ 2 := by
      rw [hleaf_eq]; field_simp [h0_ne]; ring
    rw [hm_sub]
  have hμ_pos : 0 < μStar := starThreePlusMu_pos hπ
  refine ⟨?_, ?_⟩
  · have hdiff : dotProduct w (symmLaplacian qS *ᵥ w) -
        (1 - sStar) * (∑ u : Fin (m + 1), πS u * w u ^ 2) =
        μStar * leafSum ^ 2 * (π 0 + leafSum) / π 0 ^ 2 * S ^ 2 := by
      have h1s : 1 - sStar = μStar := (starThreePlusMu_def π).symm
      rw [h1s, hlap, hnorm]; field_simp [h0_ne]; ring
    have hnonneg : 0 ≤ μStar * leafSum ^ 2 * (π 0 + leafSum) / π 0 ^ 2 * S ^ 2 := by positivity
    linarith
  · by_cases hle : leafSum ≤ 2 * π 0
    · have hs_eq : sStar = leafSum / (2 * π 0 + leafSum) := starThreePlusSlem_of_le hle
      have hmu_eq : μStar = (2 * π 0) / (2 * π 0 + leafSum) := starThreePlusMu_of_le hπ hle
      have hden : 2 * π 0 + leafSum ≠ 0 := by linarith
      have hdiff : (1 + sStar) * (∑ u : Fin (m + 1), πS u * w u ^ 2) -
          dotProduct w (symmLaplacian qS *ᵥ w) =
          (2 * leafSum / (2 * π 0 + leafSum) * B) * V := by
        rw [hlap, hnorm, hs_eq, hmu_eq]; field_simp [h0_ne, hden]; ring
      have hnonneg : 0 ≤ (2 * leafSum / (2 * π 0 + leafSum) * B) * V :=
        mul_nonneg (by positivity) hV_nonneg
      linarith
    · have hgt : 2 * π 0 < leafSum := lt_of_not_ge hle
      have hs_eq : sStar = (leafSum - π 0) / leafSum := starThreePlusSlem_of_gt hgt
      have hmu_eq : μStar = π 0 / leafSum := starThreePlusMu_of_gt hπ hgt
      have hdiff : (1 + sStar) * (∑ u : Fin (m + 1), πS u * w u ^ 2) -
          dotProduct w (symmLaplacian qS *ᵥ w) =
          ((leafSum - 2 * π 0) * (π 0 + leafSum) / π 0) * S ^ 2 +
            (2 * (leafSum - π 0) / leafSum * B) * V := by
        rw [hlap, hnorm, hs_eq, hmu_eq]; field_simp [h0_ne, hleaf_pos.ne']; ring
      have hc1 : 0 ≤ ((leafSum - 2 * π 0) * (π 0 + leafSum) / π 0) * S ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) h0_pos.le) (sq_nonneg S)
      have hc2 : 0 ≤ (2 * (leafSum - π 0) / leafSum * B) * V :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith))
          hleaf_pos.le) hB_pos.le) hV_nonneg
      linarith

private theorem abs_friend_le_starThreePlusSlem {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {qFriend : Fin m → ℝ} (hq0 : ∀ i : Fin m, 0 ≤ qFriend i)
    (hqlim : ∀ i : Fin m, qFriend i ≤ starThreePlusLimit π i) (i : Fin m) :
    |friendEigenvalue π (starThreePlusWeights π qFriend) i| ≤ starThreePlusSlem π := by
  rw [starThreePlusWeights_def, friendEigenvalue_balancedFriendshipWeights hπ, abs_le]
  let a : ℝ := π (bladeLeft i)
  let b : ℝ := π (bladeRight i)
  let s : ℝ := starThreePlusSlem π
  have ha : 0 < a := hπ.pos _
  have hb : 0 < b := hπ.pos _
  have hs : 0 ≤ s := starThreePlusSlem_nonneg hπ
  have hmu : 1 - starThreePlusMu π = s := by rw [starThreePlusMu_def]; ring
  have hmin : min a b * (a + b) ≤ 2 * (a * b) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]; nlinarith [ha.le]
    · rw [min_eq_right hba]; nlinarith [hb.le]
  have hfr_le : qFriend i * (a + b) / (a * b) ≤ 2 * s := by
    have hq_lim : qFriend i ≤ s * min a b := by
      simpa [starThreePlusLimit_def, a, b, s] using hqlim i
    have hfrac : min a b * (a + b) / (a * b) ≤ 2 := (div_le_iff₀ (mul_pos ha hb)).mpr hmin
    calc qFriend i * (a + b) / (a * b)
        ≤ (s * min a b) * (a + b) / (a * b) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq_lim (by positivity))
            (mul_pos ha hb).le
      _ = s * (min a b * (a + b) / (a * b)) := by ring
      _ ≤ s * 2 := mul_le_mul_of_nonneg_left hfrac hs
      _ = 2 * s := by ring
  have hfr_nn : 0 ≤ qFriend i * (a + b) / (a * b) := by
    exact div_nonneg (mul_nonneg (hq0 i) (by positivity)) (by positivity)
  rw [hmu]
  constructor <;> linarith

/-- Exact SLEM equality for `starThreePlusWeights π qFriend` under `HasEqualBladeSums π` whenever
$3 \le m$ and $0 \le q_{2i-1, 2i} \le L_i(\pi)$ (`eq:Eq201807237991` / `eq:Eq201807278283`). -/
theorem slem_starThreePlusWeights_eq {m : ℕ} (hm : 3 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) {qFriend : Fin m → ℝ}
    (hq0 : ∀ i : Fin m, 0 ≤ qFriend i)
    (hqlim : ∀ i : Fin m, qFriend i ≤ starThreePlusLimit π i) :
    slem π (starThreePlusWeights π qFriend) = starThreePlusSlem π := by
  have hfeas := ((isFeasibleGivenFriends_def _ _ _).mp
    (starThreePlusWeights_feasible hπ hq0 hqlim)).1
  have hle : slem π (starThreePlusWeights π qFriend) ≤ starThreePlusSlem π := by
    rw [starThreePlusWeights_def, slem_balancedFriendshipWeights_le_iff hπ]
    exact ⟨slem_star_const_le_starThreePlusSlem (by omega) hπ heq, fun i ↦ by
      rw [← starThreePlusWeights_def]; exact abs_friend_le_starThreePlusSlem hπ hq0 hqlim i⟩
  exact le_antisymm hle (starThreePlusSlem_le_slem_of_feasible (by omega) hπ heq hfeas)

/-! ### Spoke-Balance and Friend-Limit Rigidity ($m \ge 3$) -/

/-- For $3 \le m$ and `HasEqualBladeSums π`, any feasible weight matrix achieving
`slem π q ≤ starThreePlusSlem π` has every blade-averaged spoke rate equal to `starThreePlusMu π`.
-/
theorem starThreePlus_avgSpokeRate_eq_mu_of_slem_le {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (hslem : slem π q ≤ starThreePlusSlem π) (k : Fin m) :
    avgSpokeRate π q k = starThreePlusMu π := by
  have hm2 : 2 ≤ m := by omega
  have hmean := starThreePlus_avgSpokeRate_mean_eq_of_slem_le hm2 hπ heq hq hslem
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hge : ∀ i : Fin m, starThreePlusMu π ≤ avgSpokeRate π q i := fun i ↦ by
    have hb := starThreePlus_one_sub_blade_bound hm2 hπ heq hq i
    rw [hmean] at hb
    have hmu : 1 - starThreePlusSlem π = starThreePlusMu π := (starThreePlusMu_def π).symm
    have h1 : starThreePlusMu π ≤
        (((m : ℝ) - 2) * avgSpokeRate π q i + starThreePlusMu π) / ((m : ℝ) - 1) := by linarith
    have h2 : starThreePlusMu π * ((m : ℝ) - 1) ≤
        ((m : ℝ) - 2) * avgSpokeRate π q i + starThreePlusMu π := (le_div_iff₀ hm1_pos).mp h1
    have h3 : ((m : ℝ) - 2) * starThreePlusMu π ≤ ((m : ℝ) - 2) * avgSpokeRate π q i := by
      linarith
    exact le_of_mul_le_mul_left h3 hm2_pos
  have hsum0 : (∑ i : Fin m, (avgSpokeRate π q i - starThreePlusMu π)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum : (∑ i : Fin m, avgSpokeRate π q i) = (m : ℝ) * starThreePlusMu π := by
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      rw [← hmean, mul_div_cancel₀ _ hm_ne]
    rw [hsum, sub_self]
  have hk0 : avgSpokeRate π q k - starThreePlusMu π = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hge i)).mp hsum0 k
      (Finset.mem_univ k)
  linarith

private theorem orthLiftMat_mulVec_single_sub_single {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (j k : Fin m) :
    orthLiftMat π *ᵥ (Pi.single j.succ 1 - Pi.single k.succ 1) =
      orthLiftCol π j.succ - orthLiftCol π k.succ := by
  rw [mulVec_sub]
  ext v
  simp only [Pi.sub_apply, mulVec, dotProduct, orthLiftMat_apply]
  rw [Finset.sum_eq_single j.succ _ (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single k.succ _ (fun h ↦ absurd (Finset.mem_univ _) h),
    Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
  · intro x _ hxk; rw [Pi.single_eq_of_ne hxk, mul_zero]
  · intro x _ hxj; rw [Pi.single_eq_of_ne hxj, mul_zero]

private theorem vStar_dotProduct_single_sub {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i j k : Fin m) :
    dotProduct (vStar π i) (Pi.single j.succ 1 - Pi.single k.succ 1) =
      (if i = j then -1 else 0) - (if i = k then -1 else 0) := by
  rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one,
    vStar_apply_succ, vStar_apply_succ]

/-- For $3 \le m$ and `HasEqualBladeSums π`, any feasible weight matrix achieving
`slem π q ≤ starThreePlusSlem π` must have balanced spoke ratios (`HasBalancedSpokeRatios π q`).
-/
theorem starThreePlus_hasBalancedSpokeRatios_of_slem_le {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (hslem : slem π q ≤ starThreePlusSlem π) : HasBalancedSpokeRatios π q := by
  rw [hasBalancedSpokeRatios_def]
  intro j
  let k : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hjk : j ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [k] at hv
    have hj_lt : j.val < m := j.isLt
    have hm1 : 1 < m := by omega
    by_cases htop : j.val + 1 = m
    · rw [htop, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  let z : Fin (m + 1) → ℝ := Pi.single j.succ 1 - Pi.single k.succ 1
  let u : Fin (2 * m + 1) → ℝ := orthLiftCol π j.succ - orthLiftCol π k.succ
  have hu_eq : u = orthLiftMat π *ᵥ z := (orthLiftMat_mulVec_single_sub_single π j k).symm
  have havg : avgSpokeRate π q = fun _ ↦ starThreePlusMu π :=
    funext (starThreePlus_avgSpokeRate_eq_mu_of_slem_le hm hπ heq hq hslem)
  let πS := starEquilibria π
  let qS := starWeightMatrix πS (fun _ ↦ starThreePlusMu π)
  have hz_dot : dotProduct z z = 2 := by
    have hjne : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_injective _ h)
    simp only [z, sub_dotProduct, dotProduct_sub, single_dotProduct, one_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne hjne, Pi.single_eq_of_ne hjne.symm]
    norm_num
  have hu_dot : dotProduct u u = 2 := by
    calc dotProduct u u = dotProduct (orthLiftMat π *ᵥ z) (orthLiftMat π *ᵥ z) := by rw [hu_eq]
      _ = dotProduct (vecMul z (orthLiftMat π)ᵀ) (orthLiftMat π *ᵥ z) := by
          rw [← vecMul_transpose]
      _ = dotProduct z (((orthLiftMat π)ᵀ * orthLiftMat π) *ᵥ z) := by
          rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = dotProduct z z := by rw [orthLiftMat_transpose_mul_self hπ, one_mulVec]
      _ = 2 := hz_dot
  have hz_proj : dotProduct z (projJ πS *ᵥ z) = 0 := by
    have heq' := (hasEqualBladeSums_def π).mp heq
    have hsum : (∑ a : Fin (m + 1), Real.sqrt (πS a) * z a) = 0 := by
      simp only [z, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [πS]
      rw [starEquilibria_succ, starEquilibria_succ, heq' j k, sub_self]
    have hdot : dotProduct z (projJ πS *ᵥ z) =
        (∑ a : Fin (m + 1), Real.sqrt (πS a) * z a) ^ 2 / ∑ a : Fin (m + 1), πS a := by
      simp only [dotProduct, mulVec, projJ_apply, sq]
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hdot, hsum, sq, mul_zero, zero_div]
  have hz_star : dotProduct z (deflatedSymmTransition πS qS *ᵥ z) = 2 * starThreePlusSlem π := by
    rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec, dotProduct_sub, hz_proj,
      sub_zero, show qS = starWeightMatrix (starEquilibria π) (fun _ ↦ starThreePlusMu π) from rfl,
      symmTransition_star_eq_one_sub_sum hπ, sub_mulVec, one_mulVec, dotProduct_sub, hz_dot,
      sum_mulVec, dotProduct_sum]
    have hsum_vec : (∑ i : Fin m,
        dotProduct z ((starThreePlusMu π • Matrix.vecMulVec (vStar π i) (vStar π i)) *ᵥ z)) =
        2 * starThreePlusMu π := by
      have hterm : ∀ i : Fin m,
          dotProduct z ((starThreePlusMu π • Matrix.vecMulVec (vStar π i) (vStar π i)) *ᵥ z) =
            starThreePlusMu π * ((if i = j then -1 else 0) - (if i = k then -1 else 0)) ^ 2 :=
        fun i ↦ by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1
          have hvec : Matrix.vecMulVec (vStar π i) (vStar π i) *ᵥ z =
              dotProduct (vStar π i) z • vStar π i := by
            ext a
            simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
              mul_assoc]
            rw [← Finset.mul_sum, mul_comm]
          rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm z (vStar π i),
            vStar_dotProduct_single_sub π i j k]
          ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, (if i = j then (-1 : ℝ) else 0) ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have h2 : ∑ i : Fin m, 2 * (if i = j then (-1 : ℝ) else 0) *
          (if i = k then (-1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [hjk]
        · simp [hij]
      have h3 : ∑ i : Fin m, (if i = k then (-1 : ℝ) else 0) ^ 2 = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [h1, h2, h3, starThreePlusMu_def]; ring
    rw [hsum_vec, starThreePlusMu_def]; ring
  have hu_def : dotProduct u (deflatedSymmTransition π q *ᵥ u) = 2 * starThreePlusSlem π := by
    have hcomp := orthLiftMat_transpose_mul_deflatedSymmTransition_mul_of_supported hπ hq.isSymm
      hq.zero_of_not_adj
    rw [havg] at hcomp
    calc dotProduct u (deflatedSymmTransition π q *ᵥ u)
        = dotProduct (orthLiftMat π *ᵥ z) (deflatedSymmTransition π q *ᵥ (orthLiftMat π *ᵥ z)) := by
            rw [hu_eq]
      _ = dotProduct (vecMul z (orthLiftMat π)ᵀ)
            (deflatedSymmTransition π q *ᵥ (orthLiftMat π *ᵥ z)) := by rw [← vecMul_transpose]
      _ = dotProduct z
            (((orthLiftMat π)ᵀ * deflatedSymmTransition π q * orthLiftMat π) *ᵥ z) := by
          rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
      _ = dotProduct z (deflatedSymmTransition πS qS *ᵥ z) := by rw [hcomp]
      _ = 2 * starThreePlusSlem π := hz_star
  let M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    starThreePlusSlem π • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
      deflatedSymmTransition π q
  have hM_psd : M.PosSemidef := by
    have hsdp := ((slem_le_iff_posSemidef π hq.isSymm (starThreePlusSlem π)).mp hslem).1
    have heqM : (starThreePlusSlem π - 1) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
        diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π + projJ π = M := by
      dsimp [M]; rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
    rwa [heqM] at hsdp
  have hu_M : dotProduct u (M *ᵥ u) = 0 := by
    dsimp [M]
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hu_dot, hu_def]
    ring
  have hMu : M *ᵥ u = 0 := mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hM_psd hu_M
  have hdef_eig : deflatedSymmTransition π q *ᵥ u = starThreePlusSlem π • u := by
    dsimp [M] at hMu
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMu
    exact hMu.symm
  have horth_diff : dotProduct (orthFriendCol π j) u = 0 := by
    have horth_col : ∀ a : Fin (m + 1), dotProduct (orthFriendCol π j) (orthLiftCol π a) = 0 :=
      fun a ↦ by
        have h := congrArg (fun N ↦ N a j) (orthLiftMat_transpose_mul_orthFriendMat π)
        simpa [Matrix.mul_apply, dotProduct, mul_comm] using h
    dsimp [u]
    rw [dotProduct_sub, horth_col j.succ, horth_col k.succ, sub_zero]
  have hcoup := orthFriendCol_dotProduct_deflatedSymmTransition_orthLiftCol_diff hπ hq.isSymm
    hq.zero_of_not_adj hjk
  change dotProduct (orthFriendCol π j) (deflatedSymmTransition π q *ᵥ u) = _ at hcoup
  rw [hdef_eig, dotProduct_smul, smul_eq_mul, horth_diff, mul_zero] at hcoup
  have hfac_pos :
      0 < Real.sqrt (π (bladeLeft j) * π (bladeRight j)) /
        (π (bladeLeft j) + π (bladeRight j)) := by
    exact div_pos (Real.sqrt_pos.mpr (mul_pos (hπ.pos _) (hπ.pos _)))
      (add_pos (hπ.pos _) (hπ.pos _))
  have hzero := (mul_eq_zero.mp hcoup.symm).resolve_left hfac_pos.ne'
  linarith

/-- For $3 \le m$ and `HasEqualBladeSums π`, any feasible weight matrix achieving
`slem π q ≤ starThreePlusSlem π` has every spoke rate equal to `starThreePlusMu π`. -/
theorem starThreePlus_spokeRate_eq_mu_of_slem_le {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (hslem : slem π q ≤ starThreePlusSlem π) (i : Fin m) :
    spokeRate π q i = starThreePlusMu π := by
  have hbal := starThreePlus_hasBalancedSpokeRatios_of_slem_le hm hπ heq hq hslem
  have havg := starThreePlus_avgSpokeRate_eq_mu_of_slem_le hm hπ heq hq hslem i
  have hS_ne : π (bladeLeft i) + π (bladeRight i) ≠ 0 := (add_pos (hπ.pos _) (hπ.pos _)).ne'
  rw [avgSpokeRate_def, q_zero_bladeLeft_eq hπ q i, q_zero_bladeRight_eq hπ hbal i, ← mul_add,
    mul_div_cancel_right₀ _ hS_ne] at havg
  exact havg

/-- For $3 \le m$ and `HasEqualBladeSums π`, any feasible weight matrix achieving
`slem π q ≤ starThreePlusSlem π` must have every friend-edge weight inside `starThreePlusLimit π`.
-/
theorem starThreePlus_friend_le_limit_of_slem_le {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (hslem : slem π q ≤ starThreePlusSlem π) (i : Fin m) :
    q (bladeLeft i) (bladeRight i) ≤ starThreePlusLimit π i := by
  have hbal := starThreePlus_hasBalancedSpokeRatios_of_slem_le hm hπ heq hq hslem
  have hsp := starThreePlus_spokeRate_eq_mu_of_slem_le hm hπ heq hq hslem i
  have hq0L : q (bladeLeft i) 0 = starThreePlusMu π * π (bladeLeft i) := by
    rw [hq.isSymm.apply 0 (bladeLeft i), q_zero_bladeLeft_eq hπ q i, hsp]
  have hq0R : q (bladeRight i) 0 = starThreePlusMu π * π (bladeRight i) := by
    rw [hq.isSymm.apply 0 (bladeRight i), q_zero_bladeRight_eq hπ hbal i, hsp]
  have hsumL : q (bladeLeft i) 0 + q (bladeLeft i) (bladeRight i) ≤ π (bladeLeft i) := by
    have htwo : q (bladeLeft i) 0 + q (bladeLeft i) (bladeRight i) ≤
        ∑ k with k ≠ bladeLeft i, q (bladeLeft i) k := by
      have h0 : 0 ∈ Finset.univ.filter (· ≠ bladeLeft i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bladeLeft_ne_zero i).symm⟩
      have hR : bladeRight i ∈ Finset.univ.filter (· ≠ bladeLeft i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bladeLeft_ne_bladeRight i).symm⟩
      exact Finset.add_le_sum (fun k _ ↦ hq.nonneg (bladeLeft i) k) h0 hR
        (bladeRight_ne_zero i).symm
    exact le_trans htwo (hq.sum_le_pi (bladeLeft i))
  have hsumR : q (bladeRight i) 0 + q (bladeRight i) (bladeLeft i) ≤ π (bladeRight i) := by
    have htwo : q (bladeRight i) 0 + q (bladeRight i) (bladeLeft i) ≤
        ∑ k with k ≠ bladeRight i, q (bladeRight i) k := by
      have h0 : 0 ∈ Finset.univ.filter (· ≠ bladeRight i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bladeRight_ne_zero i).symm⟩
      have hL : bladeLeft i ∈ Finset.univ.filter (· ≠ bladeRight i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, bladeLeft_ne_bladeRight i⟩
      exact Finset.add_le_sum (fun k _ ↦ hq.nonneg (bladeRight i) k) h0 hL
        (bladeLeft_ne_zero i).symm
    exact le_trans htwo (hq.sum_le_pi (bladeRight i))
  have hleL : q (bladeLeft i) (bladeRight i) ≤ starThreePlusSlem π * π (bladeLeft i) := by
    rw [hq0L, starThreePlusMu_def] at hsumL
    linarith
  have hleR : q (bladeLeft i) (bladeRight i) ≤ starThreePlusSlem π * π (bladeRight i) := by
    rw [hq0R, ← hq.isSymm.apply (bladeRight i) (bladeLeft i), starThreePlusMu_def] at hsumR
    linarith
  rw [starThreePlusLimit_def]
  rcases le_total (π (bladeLeft i)) (π (bladeRight i)) with hLR | hRL
  · rwa [min_eq_left hLR]
  · rwa [min_eq_right hRL]

/-! ### Repaired Headline Theorems for $m \ge 3$ Under `HasEqualBladeSums` -/

/-- Repaired optimality of `starThreePlusWeights` (`eq:Eq201807237981` / `eq:Eq201807278235`) for
fixed friend weights within `starThreePlusLimit` ($3 \le m$, `HasEqualBladeSums π`). -/
theorem starThreePlusWeights_optimal_within_limit {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {qFriend : Fin m → ℝ} (hq0 : ∀ i : Fin m, 0 ≤ qFriend i)
    (hqlim : ∀ i : Fin m, qFriend i ≤ starThreePlusLimit π i)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleGivenFriends π qFriend q) :
    slem π (starThreePlusWeights π qFriend) ≤ slem π q := by
  rw [slem_starThreePlusWeights_eq hm hπ heq hq0 hqlim]
  exact starThreePlusSlem_le_slem_of_feasible (by omega) hπ heq
    ((isFeasibleGivenFriends_def _ _ _).mp hq).1

/-- Repaired `lemma:star-high-q-given` ($3 \le m$, `HasEqualBladeSums π`): if any blade has
`starThreePlusLimit π j < q (bladeLeft j) (bladeRight j)`, then `starThreePlusSlem π < slem π q`.
-/
theorem starThreePlus_high_q_given {m : ℕ} (hm : 3 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (hhigh : ∃ j : Fin m, starThreePlusLimit π j < q (bladeLeft j) (bladeRight j)) :
    starThreePlusSlem π < slem π q := by
  rcases hhigh with ⟨j, hj⟩
  by_contra hle
  push Not at hle
  exact absurd (starThreePlus_friend_le_limit_of_slem_le hm hπ heq hq hle j) (not_le_of_gt hj)

/-- Repaired `theorem1209` / `remark:star` ($3 \le m$, `HasEqualBladeSums π`):
`starThreePlusWeights π 0` is a global minimum point of Problem (10). -/
theorem isMinimumPoint_starThreePlusWeights_zero {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) :
    IsMinimumPoint π (starThreePlusWeights π 0) := by
  have hfeas0 : IsFeasibleFriendshipWeights π (starThreePlusWeights π 0) :=
    ((isFeasibleGivenFriends_def _ _ _).mp (starThreePlusWeights_feasible hπ
      (fun _ ↦ le_rfl) (fun i ↦ starThreePlusLimit_nonneg hπ i))).1
  refine (isMinimumPoint_def π _).mpr ⟨hfeas0, fun q hq ↦ ?_⟩
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [slem_starThreePlusWeights_eq hm hπ heq (qFriend := (0 : Fin m → ℝ)) (fun _ ↦ le_rfl)
      (fun i ↦ starThreePlusLimit_nonneg hπ i)]
    exact starThreePlusSlem_le_slem_of_feasible (by omega) hπ heq hq
  · rw [starThreePlusWeights_def, balancedFriendshipWeights_bladeLeft_bladeRight, Pi.zero_apply,
      zero_div]
    exact div_nonneg (hq.nonneg _ _) (hπ.nonneg _)

/-- Repaired `theorem1209` Pareto singleton ($3 \le m$, `HasEqualBladeSums π`): the Pareto frontier
of Problem (10) collapses to `{fmrmcObjVec (starThreePlusSlem π) 0}`. -/
theorem image_paretoOptimal_starThreePlus {m : ℕ} (hm : 3 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) :
    fmrmcWeightObj π '' {q | IsParetoOptimal π q} = {fmrmcObjVec (starThreePlusSlem π) 0} := by
  rw [image_paretoOptimal_eq_singleton_of_isMinimumPoint
    (isMinimumPoint_starThreePlusWeights_zero hm hπ heq)]
  congr 1
  rw [fmrmcWeightObj_def, slem_starThreePlusWeights_eq hm hπ heq (qFriend := (0 : Fin m → ℝ))
    (fun _ ↦ le_rfl) (fun i ↦ starThreePlusLimit_nonneg hπ i)]
  congr 1
  ext i
  rw [starThreePlusWeights_def, balancedFriendshipWeights_bladeLeft_bladeRight, Pi.zero_apply,
    zero_div]

/-- Repaired `theorem1209` in transition-matrix form (Problem (3)):
`transitionMatrix π (starThreePlusWeights π 0)` is a global minimum point. -/
theorem isMinimumTransition_starThreePlus_zero {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) :
    IsMinimumTransition π (transitionMatrix π (starThreePlusWeights π 0)) := by
  have hmin := isMinimumPoint_starThreePlusWeights_zero hm hπ heq
  exact (isMinimumTransition_transitionMatrix_iff hπ
    ((isMinimumPoint_def π _).mp hmin).1).mpr hmin

/-- Repaired `theorem1209` Pareto singleton in transition-matrix form (Problem (3)). -/
theorem image_paretoOptimalTransition_starThreePlus {m : ℕ} (hm : 3 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) :
    fmrmcTransitionObj π '' {P | IsParetoOptimalTransition π P} =
      {fmrmcObjVec (starThreePlusSlem π) 0} := by
  rw [image_paretoOptimalTransition_eq_image hπ,
    image_paretoOptimal_starThreePlus hm hπ heq]

/-- Repaired `remark:201902032012` under $3 \le m$ and `HasEqualBladeSums π`: optimal SLEM
compares strictly against $1 / 2$ away from the boundary $\Pi = 2\pi_0$, equals $1 / 2$ at
$\Pi = 2\pi_0$, and optimal spoke transitions equal $1 - s^*(\pi)$ while hub-to-leaf transitions
scale as $(1 - s^*(\pi))\pi_u / \pi_0$. -/
theorem remark_201902032012_equalBladeSums {m : ℕ} (hm : 3 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π) :
    let q0 := starThreePlusWeights π 0
    (((∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) < 2 * π 0 →
        slem π q0 < 1 / 2) ∧
      ((∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) = 2 * π 0 →
        slem π q0 = 1 / 2) ∧
      (2 * π 0 < (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) →
        1 / 2 < slem π q0)) ∧
      (∀ i : Fin m,
        transitionMatrix π q0 (bladeLeft i) 0 = starThreePlusMu π ∧
          transitionMatrix π q0 (bladeRight i) 0 = starThreePlusMu π) ∧
      (∀ u : Fin (2 * m + 1), u ≠ 0 →
        transitionMatrix π q0 0 u = starThreePlusMu π * π u / π 0) := by
  have hslem : slem π (starThreePlusWeights π 0) = starThreePlusSlem π :=
    slem_starThreePlusWeights_eq hm hπ heq (fun _ ↦ le_rfl)
      (fun i ↦ starThreePlusLimit_nonneg hπ i)
  refine ⟨⟨fun hlt ↦ ?_, fun heq2 ↦ ?_, fun hgt ↦ ?_⟩,
    fun i ↦ starThreePlus_spokeTransition_eq hπ i,
    fun u hu ↦ starThreePlus_hubTransition_apply π hu⟩
  · rw [hslem]; exact starThreePlusSlem_lt_half_of_lt hπ hlt
  · rw [hslem]; exact starThreePlusSlem_eq_half_of_eq hπ heq2
  · rw [hslem]; exact starThreePlusSlem_gt_half_of_gt hπ hgt

end arxiv_2501_02117

end Papers
