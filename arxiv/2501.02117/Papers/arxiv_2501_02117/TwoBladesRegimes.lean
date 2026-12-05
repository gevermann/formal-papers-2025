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

public import Papers.arxiv_2501_02117.TwoBladesDefs

/-! # Two-Blade Friendship Graph ($m = 2$): Regimes I and II and Equal-Sides Uniqueness

Formalizes Sections 3.1 and 4.2 (`\subsection{Case of $m=2$}`) of Saber Jafarizadeh
(arXiv:2501.02117v1) under standard Lean axioms: Regimes I and II, repaired $B_i$-boxes, and
`remark:m2-equal-sides`.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Balanced-Weight Helpers for $m = 2$ and Rayleigh Rigidity -/

/-- Exact feasibility characterization for `balancedFriendshipWeights π qFriend μ` ($m = 2$). -/
theorem twoBlade_balanced_isFeasibleGivenFriends_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin 2 → ℝ) :
    IsFeasibleGivenFriends π qFriend (balancedFriendshipWeights π qFriend μ) ↔
      (∀ i : Fin 2, 0 ≤ qFriend i) ∧ (∀ i : Fin 2, 0 ≤ μ i) ∧
        (∀ i : Fin 2, qFriend i ≤ (1 - μ i) * min (π (bladeLeft i)) (π (bladeRight i))) ∧
        μ 0 * twoBladeS π 0 + μ 1 * twoBladeS π 1 ≤ π 0 := by
  rw [isFeasibleGivenFriends_balancedFriendshipWeights_iff hπ qFriend μ, Fin.sum_univ_two,
    starSqrtRatio_sq hπ 0, starSqrtRatio_sq hπ 1, ← twoBladeS_def π 0, ← twoBladeS_def π 1,
    mul_div_assoc', mul_div_assoc', ← add_div, div_le_one (hπ.pos 0)]
  have hL (i) (h0 : 0 ≤ qFriend i) : (μ i + qFriend i / π (bladeLeft i) ≤ 1 ∧
      μ i + qFriend i / π (bladeRight i) ≤ 1) ↔
      qFriend i ≤ (1 - μ i) * min (π (bladeLeft i)) (π (bladeRight i)) := by
    have h1 := hπ.pos (bladeLeft i); have h2 := hπ.pos (bladeRight i)
    rw [← le_sub_iff_add_le', div_le_iff₀ h1, ← le_sub_iff_add_le', div_le_iff₀ h2]
    by_cases hc : 0 ≤ 1 - μ i; · rw [mul_min_of_nonneg _ _ hc, le_min_iff]
    · exact iff_of_false (fun h ↦ by nlinarith [h0.trans h.1, not_le.mp hc])
        (fun h ↦ by nlinarith [h0.trans h, lt_min h1 h2, not_le.mp hc])
  exact ⟨fun ⟨a, b, l, r, s⟩ ↦ ⟨a, b, fun i ↦ (hL i (a i)).mp ⟨l i, r i⟩, s⟩, fun ⟨a, b, m, s⟩ ↦
    ⟨a, b, fun i ↦ ((hL i (a i)).mpr (m i)).1, fun i ↦ ((hL i (a i)).mpr (m i)).2, s⟩⟩

/-- Equivalence between `|friendEigenvalue| ≤ s` and the $B_i$-scaled interval bounds. -/
theorem twoBlade_balanced_friendEigenvalue_abs_le_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    |friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i| ≤ s ↔
      twoBladeB π i * (1 - μ i - s) ≤ qFriend i ∧ qFriend i ≤ twoBladeB π i * (1 - μ i + s) := by
  have hL := hπ.pos (bladeLeft i); have hR := hπ.pos (bladeRight i); have hB := twoBladeB_pos hπ i
  rw [friendEigenvalue_balancedFriendshipWeights hπ, abs_le, show qFriend i * (π (bladeLeft i) +
      π (bladeRight i)) / (π (bladeLeft i) * π (bladeRight i)) = qFriend i / twoBladeB π i by
    rw [twoBladeB_def]; field_simp [hL.ne', hR.ne', (add_pos hL hR).ne'],
    ← le_div_iff₀' hB, ← div_le_iff₀' hB]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem twoBlade_star_rayleigh {π : Fin 5 → ℝ} {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hπ : IsPositiveDist π) (hq : IsFeasibleFriendshipWeights (m := 2) π q) {lam : ℝ}
    (hs : slem π q ≤ lam) (w : Fin 3 → ℝ)
    (horth : ∑ k : Fin 3, starEquilibria (m := 2) π k * w k = 0) :
    (1 - lam) * (∑ k : Fin 3, starEquilibria (m := 2) π k * w k ^ 2) ≤
        (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) ∧
      (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) ≤
        (1 + lam) * (∑ k : Fin 3, starEquilibria (m := 2) π k * w k ^ 2) := by
  have h := (slem_le_iff_rayleigh hπ hq.isSymm (le_trans (slem_nonneg π q) hs)).mp hs
    (liftMat 2 *ᵥ w) (by rw [sum_pi_mul_liftMat_mulVec (m := 2)]; exact horth)
  rwa [sum_pi_mul_sq_liftMat_mulVec (m := 2),
    dotProduct_liftMat_mulVec_symmLaplacian (m := 2) hq.isSymm hq.zero_of_not_adj] at h

private theorem twoBlade_balanced_box_of_rayleigh {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q)
    {w : Fin 3 → ℝ} (horth : ∑ k : Fin 3, starEquilibria (m := 2) π k * w k = 0)
    {d1 d2 lam : ℝ} (hd1 : w 0 - w 1 = d1) (hd2 : w 0 - w 2 = d2) (hd1ne : d1 ≠ 0)
    (hd2ne : d2 ≠ 0) (hs : slem π q ≤ lam)
    (heq : (∑ i : Fin 2, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) =
      (1 - lam) * (∑ k : Fin 3, starEquilibria (m := 2) π k * w k ^ 2)) (μ : Fin 2 → ℝ)
    (hmu : (1 - lam) * ((π 0 + twoBladeS π 1) * d1 - twoBladeS π 1 * d2) /
        ((π 0 + twoBladeS π 0 + twoBladeS π 1) * d1) = μ 0 ∧
      (1 - lam) * ((π 0 + twoBladeS π 0) * d2 - twoBladeS π 0 * d1) /
        ((π 0 + twoBladeS π 0 + twoBladeS π 1) * d2) = μ 1) :
    q = balancedFriendshipWeights π (fun i ↦ q (bladeLeft i) (bladeRight i)) μ ∧
      ∀ i : Fin 2, max 0 (twoBladeB π i * (1 - μ i - lam)) ≤ q (bladeLeft i) (bladeRight i) ∧
        q (bladeLeft i) (bladeRight i) ≤ min (twoBladeB π i * (1 - μ i + lam))
          ((1 - μ i) * min (π (bladeLeft i)) (π (bladeRight i))) := by
  have hTot : π 0 + twoBladeS π 0 + twoBladeS π 1 ≠ 0 := by
    linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]
  have hmat : (lam - 1) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + diagInvSqrtPi π * symmLaplacian q *
      diagInvSqrtPi π + projJ π = lam • 1 - deflatedSymmTransition π q := by
    rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
  let x := liftMat 2 *ᵥ w; let u := diagSqrtPi π *ᵥ x
  have hu_inv : diagInvSqrtPi π *ᵥ u = x := by
    simp only [u, mulVec_mulVec, diagInvSqrtPi_mul_diagSqrtPi hπ, one_mulVec]
  have hu_proj : projJ π *ᵥ u = 0 := by
    ext a; simp only [mulVec, dotProduct, projJ_apply, Pi.zero_apply]
    rw [← mul_zero (Real.sqrt (π a) / ∑ k, π k), ← horth,
      ← sum_pi_mul_liftMat_mulVec (m := 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp [u]; rw [diagSqrtPi_def, mulVec_diagonal]
    linear_combination (Real.sqrt (π a) / ∑ k, π k) * x v * Real.sq_sqrt (hπ.nonneg v)
  have hu_norm : dotProduct u u = ∑ k : Fin 3, starEquilibria (m := 2) π k * w k ^ 2 := by
    rw [← sum_pi_mul_sq_liftMat_mulVec (m := 2) π w]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [u]; rw [diagSqrtPi_def, mulVec_diagonal, mul_mul_mul_comm,
      Real.mul_self_sqrt (hπ.nonneg v), sq]
  have hzero : dotProduct u ((lam • 1 - deflatedSymmTransition π q) *ᵥ u) = 0 := by
    rw [← hmat, add_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hu_norm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      hu_inv, dotProduct_mulVec, ← mulVec_transpose, (isSymm_diagInvSqrtPi π).eq, hu_inv,
      hu_proj, dotProduct_zero, add_zero,
      dotProduct_liftMat_mulVec_symmLaplacian (m := 2) hq.isSymm hq.zero_of_not_adj, heq]; ring
  obtain ⟨hbal, hrate⟩ := hasBalancedSpokeRatios_of_deflated_eigenvector hπ hq.isSymm
    hq.zero_of_not_adj horth (Fin.forall_fin_two.mpr ⟨fun h ↦ hd1ne (hd1 ▸ sub_eq_zero.mpr h),
      fun h ↦ hd2ne (hd2 ▸ sub_eq_zero.mpr h)⟩)
    (mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero
      (hmat ▸ ((slem_le_iff_posSemidef π hq.isSymm lam).mp hs).1) hzero)
  have hrate_eq : spokeRate (m := 2) π q = μ := by
    rw [Fin.sum_univ_three] at horth
    change starEquilibria (m := 2) π 0 * w 0 + starEquilibria (m := 2) π (Fin.succ 0) * w 1 +
      starEquilibria (m := 2) π (Fin.succ 1) * w 2 = 0 at horth
    rw [starEquilibria_zero, starEquilibria_succ, starEquilibria_succ, ← twoBladeS_def π 0,
      ← twoBladeS_def π 1] at horth; ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hrate 0, Fin.succ_zero_eq_one, ← hmu.1, show w 1 - w 0 = -d1 by linarith]
      field_simp [hTot, hd1ne]; linear_combination
        -(1 - lam) * (horth - (π 0 + twoBladeS π 1) * hd1 + twoBladeS π 1 * hd2)
    · rw [hrate 1, Fin.succ_one_eq_two, ← hmu.2, show w 2 - w 0 = -d2 by linarith]
      field_simp [hTot, hd2ne]; linear_combination
        -(1 - lam) * (horth + twoBladeS π 0 * hd1 - (π 0 + twoBladeS π 0) * hd2)
  have hq_eq := hrate_eq ▸ eq_balancedFriendshipWeights_of_hasBalancedSpokeRatios hπ
    (fun i ↦ q (bladeLeft i) (bladeRight i)) hq.isSymm hq.zero_of_not_adj (fun _ ↦ rfl) hbal
  have hf := (twoBlade_balanced_isFeasibleGivenFriends_iff hπ _ μ).mp <|
    (isFeasibleGivenFriends_def _ _ _).mpr
      ⟨hq_eq ▸ hq, balancedFriendshipWeights_bladeLeft_bladeRight π _ μ⟩
  have hfr (i) := (twoBlade_balanced_friendEigenvalue_abs_le_iff hπ _ μ i lam).mp <|
    ((slem_balancedFriendshipWeights_le_iff (m := 2) hπ _ μ lam).mp (hq_eq ▸ hs)).2 i
  exact ⟨hq_eq, fun i ↦ ⟨max_le (hf.1 i) (hfr i).1, le_min (hfr i).2 (hf.2.2.1 i)⟩⟩

private theorem twoBlade_box_le {B A s mmin : ℝ} (hB : 0 ≤ B) (hBm : B ≤ mmin) (hs : 0 < s)
    (hA : 0 ≤ A) : max 0 (B * (A - s)) ≤ min (B * (A + s)) (A * mmin) :=
  max_le (le_min (mul_nonneg hB (by linarith)) (mul_nonneg hA (hB.trans hBm)))
    (le_min (mul_le_mul_of_nonneg_left (by linarith) hB) (by nlinarith))

private theorem twoBlade_box_eq_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (qF μ lo hi : Fin 2 → ℝ) {s : ℝ} (hlo : ∀ i, lo i = max 0 (twoBladeB π i * (1 - μ i - s)))
    (hhi : ∀ i, hi i = min (twoBladeB π i * (1 - μ i + s))
      ((1 - μ i) * min (π (bladeLeft i)) (π (bladeRight i))))
    (hstar : slem (starEquilibria (m := 2) π)
      (starWeightMatrix (starEquilibria (m := 2) π) μ) = s)
    (hmin : ∀ q, IsFeasibleFriendshipWeights (m := 2) π q → s ≤ slem π q)
    (hfeas_iff : IsFeasibleGivenFriends π qF (balancedFriendshipWeights π qF μ) ↔
      ∀ i, 0 ≤ qF i ∧ qF i ≤ (1 - μ i) * min (π (bladeLeft i)) (π (bladeRight i)))
    (hrig : ∀ q, IsFeasibleFriendshipWeights (m := 2) π q → slem π q ≤ s → ∀ i,
      lo i ≤ q (bladeLeft i) (bladeRight i) ∧ q (bladeLeft i) (bladeRight i) ≤ hi i) :
    (IsFeasibleGivenFriends π qF (balancedFriendshipWeights π qF μ) ∧
        slem π (balancedFriendshipWeights π qF μ) = s) ↔ ∀ i, lo i ≤ qF i ∧ qF i ≤ hi i := by
  refine ⟨fun ⟨hf, hs⟩ i ↦ ((isFeasibleGivenFriends_def _ _ _).mp hf).2 i ▸
      hrig _ ((isFeasibleGivenFriends_def _ _ _).mp hf).1 hs.le i, fun hbox ↦ ?_⟩
  have hfeas := hfeas_iff.mpr fun i ↦ ⟨le_trans (le_max_left _ _) ((hlo i) ▸ (hbox i).1),
    le_trans ((hhi i) ▸ (hbox i).2) (min_le_right _ _)⟩
  refine ⟨hfeas, le_antisymm ((slem_balancedFriendshipWeights_le_iff (m := 2) hπ qF μ s).mpr
    ⟨hstar.le, fun i ↦ (twoBlade_balanced_friendEigenvalue_abs_le_iff hπ qF μ i s).mpr
      ⟨le_trans (le_max_right _ _) ((hlo i) ▸ (hbox i).1),
        le_trans ((hhi i) ▸ (hbox i).2) (min_le_left _ _)⟩⟩)
    (hmin _ ((isFeasibleGivenFriends_def _ _ _).mp hfeas).1)⟩

/-! ### Regime I: $\pi_0^2 \ge S_1 S_2$ -/

/-- Optimal Regime I spoke rates $\mu_i = \pi_0 / (\pi_0 + S_i)$ (`eq:Eq201810132536`). -/
noncomputable def twoBladeRegimeIMu (π : Fin 5 → ℝ) (i : Fin 2) : ℝ := π 0 / (π 0 + twoBladeS π i)
theorem twoBladeRegimeIMu_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeRegimeIMu π i = π 0 / (π 0 + twoBladeS π i) := by rfl
theorem twoBladeRegimeIMu_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 < twoBladeRegimeIMu π i := div_pos (hπ.pos 0) (add_pos (hπ.pos 0) (twoBladeS_pos hπ i))
theorem twoBladeRegimeIMu_lt_one {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    twoBladeRegimeIMu π i < 1 :=
  (div_lt_one (add_pos (hπ.pos 0) (twoBladeS_pos hπ i))).mpr (by linarith [twoBladeS_pos hπ i])
theorem one_sub_twoBladeRegimeIMu {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    1 - twoBladeRegimeIMu π i = twoBladeA π i := by
  rw [twoBladeRegimeIMu_def, twoBladeA_def]
  field_simp [(add_pos (hπ.pos 0) (twoBladeS_pos hπ i)).ne']; ring

/-- Optimal Regime I friendship weight matrix (`eq:Eq201810132536`). -/
noncomputable def twoBladeRegimeIWeights (π : Fin 5 → ℝ) (qFriend : Fin 2 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ := balancedFriendshipWeights π qFriend (twoBladeRegimeIMu π)
theorem twoBladeRegimeIWeights_def (π : Fin 5 → ℝ) (qFriend : Fin 2 → ℝ) :
    twoBladeRegimeIWeights π qFriend =
      balancedFriendshipWeights π qFriend (twoBladeRegimeIMu π) := by rfl

/-- Repaired Regime I lower bound $\max\{0, B_i (A_i - s_{\mathrm{I}})\}$ on $q_{2i-1,2i}$. -/
noncomputable def twoBladeRegimeILowerBound (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  max 0 (twoBladeB π i * (twoBladeA π i - twoBladeSlemI π))
theorem twoBladeRegimeILowerBound_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeRegimeILowerBound π i = max 0 (twoBladeB π i * (twoBladeA π i - twoBladeSlemI π)) :=
  by rfl

/-- Repaired Regime I upper bound on $q_{2i-1,2i}$. -/
noncomputable def twoBladeRegimeIUpperBound (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  min (twoBladeB π i * (twoBladeA π i + twoBladeSlemI π))
    (twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i)))
theorem twoBladeRegimeIUpperBound_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeRegimeIUpperBound π i = min (twoBladeB π i * (twoBladeA π i + twoBladeSlemI π))
      (twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i))) := by rfl
theorem twoBladeRegimeILowerBound_le_upperBound {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (i : Fin 2) : twoBladeRegimeILowerBound π i ≤ twoBladeRegimeIUpperBound π i :=
  twoBlade_box_le (twoBladeB_pos hπ i).le (twoBladeB_le_min hπ i) (twoBladeSlemI_pos hπ)
    (twoBladeA_nonneg hπ i)

/-- Exact feasibility iff for Regime I optimal weights (`eq:Eq201810142587`). -/
theorem twoBladeRegimeI_feasible_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2) (qFriend : Fin 2 → ℝ) :
    IsFeasibleGivenFriends π qFriend (twoBladeRegimeIWeights π qFriend) ↔ ∀ i : Fin 2,
      0 ≤ qFriend i ∧ qFriend i ≤ twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i)) := by
  rw [twoBladeRegimeIWeights_def, twoBlade_balanced_isFeasibleGivenFriends_iff hπ]
  simp_rw [one_sub_twoBladeRegimeIMu hπ]; have hd (i) := add_pos (hπ.pos 0) (twoBladeS_pos hπ i)
  exact ⟨fun ⟨h0, _, hup, _⟩ i ↦ ⟨h0 i, hup i⟩, fun h ↦ ⟨fun i ↦ (h i).1,
    fun i ↦ (twoBladeRegimeIMu_pos hπ i).le, fun i ↦ (h i).2, by
    rw [twoBladeRegimeIMu_def, twoBladeRegimeIMu_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_add_div _ _ (hd 0).ne' (hd 1).ne', div_le_iff₀ (mul_pos (hd 0) (hd 1))]
    nlinarith [hπ.pos 0]⟩⟩

private theorem regimeI_quad_bounds {p S₁ S₂ : ℝ} (hp : 0 < p) (h1 : 0 < S₁) (h2 : 0 < S₂)
    (d₁ d₂ : ℝ) :
    let s := Real.sqrt (S₁ / (p + S₁) * (S₂ / (p + S₂)))
    let Q := p * S₁ * d₁ ^ 2 + p * S₂ * d₂ ^ 2 + S₁ * S₂ * (d₁ - d₂) ^ 2
    let L := (p + S₁ + S₂) * (p / (p + S₁) * S₁ * d₁ ^ 2 + p / (p + S₂) * S₂ * d₂ ^ 2)
    (1 - s) * Q ≤ L ∧ L ≤ (1 + s) * Q := by
  intro s Q L; have hd1 := add_pos hp h1; have hd2 := add_pos hp h2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : (p + S₁) * (p + S₂) * s ^ 2 = S₁ * S₂ := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hd1.ne', hd2.ne']
  have hs_lt : s < 1 := (Real.sqrt_lt' one_pos).mpr <| by
    rw [one_pow, div_mul_div_comm, div_lt_one (mul_pos hd1 hd2)]; nlinarith
  have hsc (c : ℝ) (hc : c ^ 2 = 1) (hs1 : 0 ≤ 1 - c * s) : 0 ≤ c * (L - (1 - c * s) * Q) := by
    let t := (p + S₁) * (p + S₂) * s - c * S₁ * S₂; let cc := S₂ * (p + S₁) * t
    let a := S₁ * (p + S₂) * t; let b := 2 * (p + S₁) * (p + S₂) * (c - s) * S₁ * S₂
    have hf : t = (p + S₁) * (p + S₂) * s * (1 - c * s) := by
      dsimp [t]; linear_combination c * hs2
    refine nonneg_of_mul_nonneg_right ((twoBlade_quadForm2_nonneg_of_disc a b cc
      (by dsimp [a]; rw [hf]; positivity) (by dsimp [cc]; rw [hf]; positivity) (le_of_eq <| by
        dsimp [a, b, cc, t]; linear_combination -4 * S₁ * S₂ * (p + S₁) * (p + S₂) *
          ((p + S₁) * (p + S₂) - S₁ * S₂) * (hs2 - S₁ * S₂ * hc)) d₁ d₂).trans_eq ?_)
      (mul_pos hd1 hd2)
    rw [mul_sub c, ← mul_assoc c (1 - c * s),
      show c * (1 - c * s) = c - s by linear_combination -s * hc]
    dsimp [L, Q, a, b, cc, t]; field_simp [hd1.ne', hd2.ne']; ring
  exact ⟨sub_nonneg.mp (by linarith [hsc 1 (by norm_num) (by linarith)]),
    sub_nonneg.mp (by linarith [hsc (-1) (by norm_num) (by linarith)])⟩

/-- Exact star SLEM in Regime I: `slem πS (starWeightMatrix πS μ_I) = twoBladeSlemI π`. -/
theorem twoBladeRegimeI_starSlem_eq {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    slem (starEquilibria (m := 2) π)
      (starWeightMatrix (starEquilibria (m := 2) π) (twoBladeRegimeIMu π)) = twoBladeSlemI π := by
  have hd0 := add_pos (hπ.pos 0) (twoBladeS_pos hπ 0)
  have hd1 := add_pos (hπ.pos 0) (twoBladeS_pos hπ 1); refine le_antisymm ?_ ?_
  · rw [twoBlade_starSlem_le_iff hπ (twoBladeRegimeIMu π) (twoBladeSlemI_nonneg π)]; intro d₁ d₂
    simpa only [twoBladeRegimeIMu_def, twoBladeSlemI_def, twoBladeA_def] using
      regimeI_quad_bounds (hπ.pos 0) (twoBladeS_pos hπ 0) (twoBladeS_pos hπ 1) d₁ d₂
  · refine le_slem_of_test_vector_lower (isPositiveDist_starEquilibria hπ)
      (isSymm_starWeightMatrix _ _) (twoBladeWPlus π) (twoBladeWPlus_orth π) (by
        rw [twoBladeWPlus_norm hπ]; have := hπ.pos 0; have := twoBladeS_pos hπ 0
        have := twoBladeS_pos hπ 1; have := twoBladeSlemI_nonneg π; positivity) (le_of_eq <| by
      rw [dotProduct_symmLaplacian_starWeightMatrix_mulVec, Fin.sum_univ_two,
        twoBladeWPlus_norm hπ, starEquilibria_succ, starEquilibria_succ,
        ← twoBladeS_def π 0, ← twoBladeS_def π 1]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, twoBladeWPlus_diff0,
        twoBladeWPlus_diff1, mul_pow, neg_sq, Real.sq_sqrt (twoBladeA_nonneg hπ _)]
      have hsq := twoBladeSlemI_sq hπ
      simp_rw [twoBladeRegimeIMu_def]; simp_rw [twoBladeA_def] at hsq ⊢
      field_simp [hd0.ne', hd1.ne'] at hsq ⊢
      linear_combination 2 * (π 0 + twoBladeS π 0 + twoBladeS π 1) *
        twoBladeS π 0 * twoBladeS π 1 * hsq)

/-- **Regime I rigidity** for $s \le s_{\mathrm{I}}$ (`eq:Eq201810132536`). -/
theorem twoBladeRegimeI_rigidity {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q)
    (hs : slem π q ≤ twoBladeSlemI π) :
    q = twoBladeRegimeIWeights π (fun i ↦ q (bladeLeft i) (bladeRight i)) ∧
      ∀ i : Fin 2, twoBladeRegimeILowerBound π i ≤ q (bladeLeft i) (bladeRight i) ∧
        q (bladeLeft i) (bladeRight i) ≤ twoBladeRegimeIUpperBound π i := by
  have hd0 := add_pos (hπ.pos 0) (twoBladeS_pos hπ 0)
  have hd1 := add_pos (hπ.pos 0) (twoBladeS_pos hπ 1)
  have hTot : π 0 + twoBladeS π 0 + twoBladeS π 1 ≠ 0 := by linarith [hd0, twoBladeS_pos hπ 1]
  have hhi := (twoBlade_star_rayleigh hπ hq hs _ (twoBladeWMinus_orth π)).2
  rw [twoBladeWMinus_norm hπ, twoBladeWMinus_lap_eq hπ q] at hhi
  have ha0p := Real.sqrt_pos.mpr (twoBladeA_pos hπ 0)
  have ha1p := Real.sqrt_pos.mpr (twoBladeA_pos hπ 1)
  have hsI : twoBladeSlemI π = Real.sqrt (twoBladeA π 0) * Real.sqrt (twoBladeA π 1) := by
    rw [twoBladeSlemI_def, Real.sqrt_mul (twoBladeA_nonneg hπ 0)]
  have hA (i) : (π 0 + twoBladeS π i) * Real.sqrt (twoBladeA π i) ^ 2 = twoBladeS π i := by
    rw [Real.sq_sqrt (twoBladeA_nonneg hπ i), twoBladeA_def,
      mul_div_cancel₀ _ (add_pos (hπ.pos 0) (twoBladeS_pos hπ i)).ne']
  simpa only [twoBladeRegimeIWeights_def, twoBladeRegimeILowerBound_def,
    twoBladeRegimeIUpperBound_def, one_sub_twoBladeRegimeIMu hπ] using
    twoBlade_balanced_box_of_rayleigh hπ hq (twoBladeWPlus_orth π) (twoBladeWPlus_diff0 π)
      (twoBladeWPlus_diff1 π) (mul_ne_zero (neg_ne_zero.mpr hTot) ha1p.ne')
      (mul_ne_zero hTot ha0p.ne') hs (by
        have hlo := (twoBlade_star_rayleigh hπ hq hs _ (twoBladeWPlus_orth π)).1
        rw [twoBladeWPlus_lap_eq hπ q, twoBladeWPlus_norm hπ] at hlo ⊢
        exact le_antisymm (by linarith) hlo) (twoBladeRegimeIMu π)
      ⟨by rw [twoBladeRegimeIMu_def, hsI]; field_simp [hTot, hd0.ne', ha1p.ne']
          linear_combination -((π 0 + twoBladeS π 0) * Real.sqrt (twoBladeA π 0) * hA 1) -
            twoBladeS π 1 * Real.sqrt (twoBladeA π 1) * hA 0,
       by rw [twoBladeRegimeIMu_def, hsI]; field_simp [hTot, hd1.ne', ha0p.ne']
          linear_combination -((π 0 + twoBladeS π 1) * Real.sqrt (twoBladeA π 1) * hA 0) -
            twoBladeS π 0 * Real.sqrt (twoBladeA π 0) * hA 1⟩

/-- Sharp Regime I characterization on the repaired $B_i$-box. -/
theorem slem_twoBladeRegimeI_eq_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2) (qFriend : Fin 2 → ℝ) :
    (IsFeasibleGivenFriends π qFriend (twoBladeRegimeIWeights π qFriend) ∧
        slem π (twoBladeRegimeIWeights π qFriend) = twoBladeSlemI π) ↔
      ∀ i : Fin 2, twoBladeRegimeILowerBound π i ≤ qFriend i ∧
        qFriend i ≤ twoBladeRegimeIUpperBound π i :=
  twoBlade_box_eq_iff hπ qFriend (twoBladeRegimeIMu π) (twoBladeRegimeILowerBound π)
    (twoBladeRegimeIUpperBound π)
    (fun i ↦ by rw [twoBladeRegimeILowerBound_def, one_sub_twoBladeRegimeIMu hπ])
    (fun i ↦ by rw [twoBladeRegimeIUpperBound_def, one_sub_twoBladeRegimeIMu hπ])
    (twoBladeRegimeI_starSlem_eq hπ) (fun _ hq ↦ twoBladeSlemI_le_slem_of_feasible hπ hq)
    (by simpa only [twoBladeRegimeIWeights_def, one_sub_twoBladeRegimeIMu hπ] using
      twoBladeRegimeI_feasible_iff hπ hreg qFriend)
    (fun _ hq hs ↦ (twoBladeRegimeI_rigidity hπ hq hs).2)

/-- **Regime I optimality** in the repaired box (`eq:Eq201810132536`). -/
theorem twoBladeRegimeI_optimal {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2) {qFriend : Fin 2 → ℝ}
    (hbox : ∀ i : Fin 2, twoBladeRegimeILowerBound π i ≤ qFriend i ∧
      qFriend i ≤ twoBladeRegimeIUpperBound π i) :
    IsFeasibleGivenFriends π qFriend (twoBladeRegimeIWeights π qFriend) ∧
      slem π (twoBladeRegimeIWeights π qFriend) = twoBladeSlemI π ∧
      ∀ q : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q →
        slem π (twoBladeRegimeIWeights π qFriend) ≤ slem π q :=
  let ⟨hf, hs⟩ := (slem_twoBladeRegimeI_eq_iff hπ hreg qFriend).mpr hbox
  ⟨hf, hs, fun _ hq ↦ hs ▸ twoBladeSlemI_le_slem_of_feasible hπ hq⟩

/-- Any feasible `q` outside the repaired Regime I box has `twoBladeSlemI π < slem π q`. -/
theorem twoBladeRegimeI_outside_box_strictly_gt {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q)
    (hout : ∃ i : Fin 2, q (bladeLeft i) (bladeRight i) < twoBladeRegimeILowerBound π i ∨
      twoBladeRegimeIUpperBound π i < q (bladeLeft i) (bladeRight i)) :
    twoBladeSlemI π < slem π q := by
  by_contra hle; obtain ⟨_, hbox⟩ := twoBladeRegimeI_rigidity hπ hq (not_lt.mp hle)
  rcases hout with ⟨i, hlt | hgt⟩ <;> linarith [(hbox i).1, (hbox i).2]

/-! ### Regime II: $2\pi_0^2 + \pi_0(S_1+S_2) \le 4 S_1 S_2$ -/

/-- Optimal Regime II spoke rates (`eq:Eq201810162962`). -/
noncomputable def twoBladeRegimeIIMu (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then π 0 * (π 0 + 2 * twoBladeS π 1) / twoBladeA0 π
  else π 0 * (π 0 + 2 * twoBladeS π 0) / twoBladeA0 π
theorem twoBladeRegimeIIMu_def (π : Fin 5 → ℝ) (i : Fin 2) : twoBladeRegimeIIMu π i =
    if i = 0 then π 0 * (π 0 + 2 * twoBladeS π 1) / twoBladeA0 π
    else π 0 * (π 0 + 2 * twoBladeS π 0) / twoBladeA0 π := by rfl
@[simp, grind =] theorem twoBladeRegimeIIMu_zero (π : Fin 5 → ℝ) : twoBladeRegimeIIMu π 0 =
    π 0 * (π 0 + 2 * twoBladeS π 1) / twoBladeA0 π := by simp [twoBladeRegimeIIMu_def]
@[simp, grind =] theorem twoBladeRegimeIIMu_one (π : Fin 5 → ℝ) : twoBladeRegimeIIMu π 1 =
    π 0 * (π 0 + 2 * twoBladeS π 0) / twoBladeA0 π := by simp [twoBladeRegimeIIMu_def]
theorem twoBladeRegimeIIMu_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) (i : Fin 2) :
    0 < twoBladeRegimeIIMu π i := by
  rw [twoBladeRegimeIIMu_def]; split_ifs <;> exact div_pos (mul_pos (hπ.pos 0)
    (by linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1])) (twoBladeA0_pos hπ)
theorem twoBladeRegimeIIMu_lt_one {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1) (i : Fin 2) : twoBladeRegimeIIMu π i < 1 := by
  rw [twoBladeRegimeIIMu_def]; split_ifs <;> exact (div_lt_one (twoBladeA0_pos hπ)).mpr <| by
    rw [twoBladeA0_def]; nlinarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]
theorem sum_twoBladeRegimeIIMu_mul_S {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) :
    twoBladeRegimeIIMu π 0 * twoBladeS π 0 + twoBladeRegimeIIMu π 1 * twoBladeS π 1 = π 0 := by
  rw [twoBladeRegimeIIMu_zero, twoBladeRegimeIIMu_one]
  field_simp [twoBladeA0_ne_zero hπ]; rw [twoBladeA0_def]; ring
theorem twoBladeSlemII_pos {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1) : 0 < twoBladeSlemII π := by
  rw [twoBladeSlemII_def]; refine div_pos ?_ (twoBladeA0_pos hπ)
  nlinarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]
theorem twoBladeSlemII_lt_one {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) : twoBladeSlemII π < 1 := by
  rw [← sub_pos, one_sub_twoBladeSlemII hπ]; exact div_pos (mul_pos (hπ.pos 0)
    (by linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1])) (twoBladeA0_pos hπ)

/-- Optimal Regime II friendship weight matrix (`eq:Eq201810162962`). -/
noncomputable def twoBladeRegimeIIWeights (π : Fin 5 → ℝ) (qFriend : Fin 2 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ := balancedFriendshipWeights π qFriend (twoBladeRegimeIIMu π)
theorem twoBladeRegimeIIWeights_def (π : Fin 5 → ℝ) (qFriend : Fin 2 → ℝ) :
    twoBladeRegimeIIWeights π qFriend =
      balancedFriendshipWeights π qFriend (twoBladeRegimeIIMu π) := by rfl

/-- Repaired Regime II lower bound $\max\{0, B_i (1 - \mu_i - s_{\mathrm{II}})\}$. -/
noncomputable def twoBladeRegimeIILowerBound (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  max 0 (twoBladeB π i * (1 - twoBladeRegimeIIMu π i - twoBladeSlemII π))
theorem twoBladeRegimeIILowerBound_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeRegimeIILowerBound π i =
      max 0 (twoBladeB π i * (1 - twoBladeRegimeIIMu π i - twoBladeSlemII π)) := by rfl

/-- Repaired Regime II upper bound on $q_{2i-1,2i}$. -/
noncomputable def twoBladeRegimeIIUpperBound (π : Fin 5 → ℝ) (i : Fin 2) : ℝ :=
  min (twoBladeB π i * (1 - twoBladeRegimeIIMu π i + twoBladeSlemII π))
    ((1 - twoBladeRegimeIIMu π i) * min (π (bladeLeft i)) (π (bladeRight i)))
theorem twoBladeRegimeIIUpperBound_def (π : Fin 5 → ℝ) (i : Fin 2) :
    twoBladeRegimeIIUpperBound π i = min (twoBladeB π i * (1 - twoBladeRegimeIIMu π i +
      twoBladeSlemII π)) ((1 - twoBladeRegimeIIMu π i) *
      min (π (bladeLeft i)) (π (bladeRight i))) := by rfl
theorem twoBladeRegimeIILowerBound_le_upperBound {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1) (i : Fin 2) :
    twoBladeRegimeIILowerBound π i ≤ twoBladeRegimeIIUpperBound π i :=
  twoBlade_box_le (twoBladeB_pos hπ i).le (twoBladeB_le_min hπ i) (twoBladeSlemII_pos hπ hreg)
    (sub_nonneg.mpr (twoBladeRegimeIIMu_lt_one hπ hreg i).le)

/-- Exact feasibility iff for Regime II optimal weights. -/
theorem twoBladeRegimeII_feasible_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (qFriend : Fin 2 → ℝ) :
    IsFeasibleGivenFriends π qFriend (twoBladeRegimeIIWeights π qFriend) ↔
      ∀ i : Fin 2, 0 ≤ qFriend i ∧ qFriend i ≤
        (1 - twoBladeRegimeIIMu π i) * min (π (bladeLeft i)) (π (bladeRight i)) := by
  rw [twoBladeRegimeIIWeights_def, twoBlade_balanced_isFeasibleGivenFriends_iff hπ]
  exact ⟨fun ⟨h0, _, hup, _⟩ i ↦ ⟨h0 i, hup i⟩, fun h ↦ ⟨fun i ↦ (h i).1,
    fun i ↦ (twoBladeRegimeIIMu_pos hπ i).le, fun i ↦ (h i).2,
    (sum_twoBladeRegimeIIMu_mul_S hπ).le⟩⟩

private theorem regimeII_quad_bounds {p S₁ S₂ d₁ d₂ : ℝ} (hp : 0 < p) (h1 : 0 < S₁) (h2 : 0 < S₂)
    (hreg : 2 * p ^ 2 + p * (S₁ + S₂) ≤ 4 * S₁ * S₂) :
    let A0 := p * (S₁ + S₂) + 4 * S₁ * S₂; let s := (4 * S₁ * S₂ - p ^ 2) / A0
    let m0 := p * (p + 2 * S₂) / A0; let m1 := p * (p + 2 * S₁) / A0
    let Q := p * S₁ * d₁ ^ 2 + p * S₂ * d₂ ^ 2 + S₁ * S₂ * (d₁ - d₂) ^ 2
    let L := (p + S₁ + S₂) * (m0 * S₁ * d₁ ^ 2 + m1 * S₂ * d₂ ^ 2)
    (1 - s) * Q ≤ L ∧ L ≤ (1 + s) * Q := by
  intro A0 s m0 m1 Q L; have hA0 : 0 < A0 := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right ((show 0 ≤ S₁ * S₂ * p * (p + S₁ + S₂) *
      (d₁ + d₂) ^ 2 by positivity).trans_eq (by
    dsimp [L, Q, m0, m1, s]; field_simp [hA0.ne']; dsimp [A0]; ring)) hA0), ?_⟩
  let a := S₁ * (8 * S₁ * S₂ ^ 2 + 7 * S₁ * S₂ * p - S₂ ^ 2 * p - 3 * S₂ * p ^ 2 - 2 * p ^ 3)
  let b := 2 * S₁ * S₂ * (-8 * S₁ * S₂ - S₁ * p - S₂ * p + p ^ 2)
  let c := S₂ * (8 * S₁ ^ 2 * S₂ - S₁ ^ 2 * p + 7 * S₁ * S₂ * p - 3 * S₁ * p ^ 2 - 2 * p ^ 3)
  have hgap : 0 ≤ 4 * S₁ * S₂ - 2 * p ^ 2 - p * (S₁ + S₂) := by linarith
  have h4 : 0 ≤ 4 * S₁ * S₂ - p ^ 2 := by nlinarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((twoBlade_quadForm2_nonneg_of_disc a b c
    (mul_nonneg h1.le (by nlinarith [mul_nonneg (by linarith : 0 ≤ p + 2 * S₂) hgap]))
    (mul_nonneg h2.le (by nlinarith [mul_nonneg (by linarith : 0 ≤ p + 2 * S₁) hgap]))
    (sub_nonneg.mp <| ((show 0 ≤ 8 * S₁ * S₂ * p * (4 * S₁ * S₂ - p ^ 2) * (S₁ + S₂ + p) *
      (4 * S₁ * S₂ - 2 * p ^ 2 - p * (S₁ + S₂)) by positivity).trans_eq (by
        dsimp [a, b, c]; ring))) d₁ d₂).trans_eq (by
      dsimp [L, Q, m0, m1, s]; field_simp [hA0.ne']; dsimp [A0, a, b, c]; ring)) hA0)

/-- Exact star SLEM in Regime II (`eq:Eq201810142678`). -/
theorem twoBladeRegimeII_starSlem_eq {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1) :
    slem (starEquilibria (m := 2) π) (starWeightMatrix (starEquilibria (m := 2) π)
      (twoBladeRegimeIIMu π)) = twoBladeSlemII π := by
  have hA := twoBladeA0_pos hπ; refine le_antisymm ?_ ?_
  · rw [twoBlade_starSlem_le_iff hπ (twoBladeRegimeIIMu π) (twoBladeSlemII_pos hπ hreg).le]
    intro d₁ d₂; simpa only [← twoBladeA0_def, ← twoBladeSlemII_def,
      ← twoBladeRegimeIIMu_zero, ← twoBladeRegimeIIMu_one] using regimeII_quad_bounds
      (hπ.pos 0) (twoBladeS_pos hπ 0) (twoBladeS_pos hπ 1) hreg (d₁ := d₁) (d₂ := d₂)
  · refine le_slem_of_test_vector_lower (isPositiveDist_starEquilibria hπ)
      (isSymm_starWeightMatrix _ _) (twoBladeWII π) (twoBladeWII_orth π) (by
        rw [twoBladeWII_norm]
        exact mul_pos (by linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]) hA)
      (le_of_eq <| by
        rw [dotProduct_symmLaplacian_starWeightMatrix_mulVec, Fin.sum_univ_two, twoBladeWII_norm,
          starEquilibria_succ, starEquilibria_succ, ← twoBladeS_def π 0, ← twoBladeS_def π 1]
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, twoBladeWII_diff0,
          twoBladeWII_diff1, twoBladeRegimeIIMu_zero, twoBladeRegimeIIMu_one,
          one_sub_twoBladeSlemII hπ]; field_simp [hA.ne']; rw [twoBladeA0_def]; ring)

/-- **Regime II rigidity** for $s \le s_{\mathrm{II}}$ (`eq:Eq201810162962`). -/
theorem twoBladeRegimeII_rigidity {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q)
    (hs : slem π q ≤ twoBladeSlemII π) :
    q = twoBladeRegimeIIWeights π (fun i ↦ q (bladeLeft i) (bladeRight i)) ∧
      ∀ i : Fin 2, twoBladeRegimeIILowerBound π i ≤ q (bladeLeft i) (bladeRight i) ∧
        q (bladeLeft i) (bladeRight i) ≤ twoBladeRegimeIIUpperBound π i := by
  have hTot : π 0 + twoBladeS π 0 + twoBladeS π 1 ≠ 0 := by
    linarith [hπ.pos 0, twoBladeS_pos hπ 0, twoBladeS_pos hπ 1]
  have hlo := (twoBlade_star_rayleigh hπ hq hs _ (twoBladeWII_orth π)).1
  rw [twoBladeWII_norm, twoBladeWII_lap_eq] at hlo
  have hsum := sum_spoke_le_center hq; rw [Fin.sum_univ_two] at hsum
  change q 0 1 + q 0 2 + (q 0 3 + q 0 4) ≤ π 0 at hsum
  simpa only [twoBladeRegimeIIWeights_def, twoBladeRegimeIILowerBound_def,
    twoBladeRegimeIIUpperBound_def] using twoBlade_balanced_box_of_rayleigh hπ hq
      (twoBladeWII_orth π) (twoBladeWII_diff0 π) (twoBladeWII_diff1 π) hTot
      (neg_ne_zero.mpr hTot) hs (by
        rw [twoBladeWII_lap_eq, twoBladeWII_norm]; refine le_antisymm ?_ hlo
        rw [one_sub_twoBladeSlemII hπ]; field_simp [twoBladeA0_pos hπ]
        rw [mul_div_cancel_right₀ _ (twoBladeA0_ne_zero hπ)]
        nlinarith [sq_nonneg (π 0 + twoBladeS π 0 + twoBladeS π 1)]) (twoBladeRegimeIIMu π)
      ⟨by rw [one_sub_twoBladeSlemII hπ, twoBladeRegimeIIMu_zero]
          field_simp [twoBladeA0_ne_zero hπ, hTot]; ring,
       by rw [one_sub_twoBladeSlemII hπ, twoBladeRegimeIIMu_one]
          field_simp [twoBladeA0_ne_zero hπ, hTot]; ring⟩

/-- Sharp Regime II characterization on the repaired $B_i$-box. -/
theorem slem_twoBladeRegimeII_eq_iff {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1) (qFriend : Fin 2 → ℝ) :
    (IsFeasibleGivenFriends π qFriend (twoBladeRegimeIIWeights π qFriend) ∧
        slem π (twoBladeRegimeIIWeights π qFriend) = twoBladeSlemII π) ↔
      ∀ i : Fin 2, twoBladeRegimeIILowerBound π i ≤ qFriend i ∧
        qFriend i ≤ twoBladeRegimeIIUpperBound π i :=
  twoBlade_box_eq_iff hπ qFriend (twoBladeRegimeIIMu π) (twoBladeRegimeIILowerBound π)
    (twoBladeRegimeIIUpperBound π) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (twoBladeRegimeII_starSlem_eq hπ hreg) (fun _ hq ↦ twoBladeSlemII_le_slem_of_feasible hπ hq)
    (by simpa only [twoBladeRegimeIIWeights_def] using twoBladeRegimeII_feasible_iff hπ qFriend)
    (fun _ hq hs ↦ (twoBladeRegimeII_rigidity hπ hq hs).2)

/-- **Regime II optimality** in the repaired box (`eq:Eq201810162962`). -/
theorem twoBladeRegimeII_optimal {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1) {qFriend : Fin 2 → ℝ}
    (hbox : ∀ i : Fin 2, twoBladeRegimeIILowerBound π i ≤ qFriend i ∧
      qFriend i ≤ twoBladeRegimeIIUpperBound π i) :
    IsFeasibleGivenFriends π qFriend (twoBladeRegimeIIWeights π qFriend) ∧
      slem π (twoBladeRegimeIIWeights π qFriend) = twoBladeSlemII π ∧
      ∀ q : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q →
        slem π (twoBladeRegimeIIWeights π qFriend) ≤ slem π q :=
  let ⟨hf, hs⟩ := (slem_twoBladeRegimeII_eq_iff hπ hreg qFriend).mpr hbox
  ⟨hf, hs, fun _ hq ↦ hs ▸ twoBladeSlemII_le_slem_of_feasible hπ hq⟩

/-- Any feasible `q` outside the repaired Regime II box has `twoBladeSlemII π < slem π q`. -/
theorem twoBladeRegimeII_outside_box_strictly_gt {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) π q)
    (hout : ∃ i : Fin 2, q (bladeLeft i) (bladeRight i) < twoBladeRegimeIILowerBound π i ∨
      twoBladeRegimeIIUpperBound π i < q (bladeLeft i) (bladeRight i)) :
    twoBladeSlemII π < slem π q := by
  by_contra hle; obtain ⟨_, hbox⟩ := twoBladeRegimeII_rigidity hπ hq (not_lt.mp hle)
  rcases hout with ⟨i, hlt | hgt⟩ <;> linarith [(hbox i).1, (hbox i).2]

/-! ### Equal-Sides Uniqueness (`remark:m2-equal-sides`) -/

/-- When $S_1 = S_2$, Regime III cannot occur. -/
theorem twoBlade_equal_sides_no_regimeIII {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (heq : twoBladeS π 0 = twoBladeS π 1) :
    π 0 ^ 2 < twoBladeS π 0 * twoBladeS π 1 ↔
      2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) <
        4 * twoBladeS π 0 * twoBladeS π 1 := by
  have := hπ.pos 0; have := twoBladeS_pos hπ 0; rw [← heq]; constructor <;> intro h <;> nlinarith

/-- When $S_1 = S_2$, $(0, 0)$ lies in the repaired Regime I box. -/
theorem twoBlade_equal_sides_regimeI_zero_mem {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (heq : twoBladeS π 0 = twoBladeS π 1) :
    ∀ i : Fin 2, twoBladeRegimeILowerBound π i ≤ 0 ∧ 0 ≤ twoBladeRegimeIUpperBound π i := by
  have hA : twoBladeA π 1 = twoBladeA π 0 := by rw [twoBladeA_def, twoBladeA_def, ← heq]
  have hs : twoBladeSlemI π = twoBladeA π 0 := by
    rw [twoBladeSlemI_def, hA, ← sq, Real.sqrt_sq (twoBladeA_nonneg hπ 0)]
  have hlo (i) : twoBladeRegimeILowerBound π i = 0 := by
    revert i; exact Fin.forall_fin_two.mpr (by simp [twoBladeRegimeILowerBound_def, hs, hA])
  exact fun i ↦ ⟨(hlo i).le, hlo i ▸ twoBladeRegimeILowerBound_le_upperBound hπ i⟩

/-- When $S_1 = S_2$ and Regime II holds, $(0, 0)$ lies in the repaired Regime II box. -/
theorem twoBlade_equal_sides_regimeII_zero_mem {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (heq : twoBladeS π 0 = twoBladeS π 1) (hreg : 2 * π 0 ^ 2 +
      π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤ 4 * twoBladeS π 0 * twoBladeS π 1) :
    ∀ i : Fin 2, twoBladeRegimeIILowerBound π i ≤ 0 ∧ 0 ≤ twoBladeRegimeIIUpperBound π i := by
  intro i; suffices h : twoBladeRegimeIILowerBound π i = 0 from
    ⟨h.le, h ▸ twoBladeRegimeIILowerBound_le_upperBound hπ hreg i⟩
  rw [twoBladeRegimeIILowerBound_def, show 1 - twoBladeRegimeIIMu π i - twoBladeSlemII π = 0 by
    rw [twoBladeRegimeIIMu_def, twoBladeSlemII_def]; split_ifs <;>
      { field_simp [twoBladeA0_ne_zero hπ]; rw [twoBladeA0_def, ← heq]; ring },
    mul_zero, max_self]

/-- **`remark:m2-equal-sides` (Minimum point)**: zero friend weights give a minimum point. -/
theorem twoBlade_equal_sides_isMinimumPoint {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (heq : twoBladeS π 0 = twoBladeS π 1) :
    ∃ q₀ : Matrix (Fin 5) (Fin 5) ℝ,
      IsMinimumPoint (m := 2) π q₀ ∧ (∀ i : Fin 2, q₀ (bladeLeft i) (bladeRight i) = 0) ∧
      slem π q₀ = if twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2
        then twoBladeSlemI π else twoBladeSlemII π := by
  have mk {q₀} (hf : IsFeasibleGivenFriends (m := 2) π 0 q₀) {s} (hs : slem π q₀ = s)
      (hop : ∀ q', IsFeasibleFriendshipWeights (m := 2) π q' → slem π q₀ ≤ slem π q') :
      IsMinimumPoint (m := 2) π q₀ ∧ (∀ i : Fin 2, q₀ (bladeLeft i) (bladeRight i) = 0) ∧
        slem π q₀ = s := by
    rw [isFeasibleGivenFriends_def] at hf
    exact ⟨(isMinimumPoint_def _ _).mpr ⟨hf.1, fun q' hq' ↦ by
      simp only [fmrmcWeightObj_def, fmrmcObjVec_le_iff, hf.2, Pi.zero_apply, zero_div]
      exact ⟨hop q' hq', fun i ↦ div_nonneg (hq'.nonneg _ _) (hπ.pos _).le⟩⟩,
      fun i ↦ hf.2 i, hs⟩
  by_cases hreg : twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2
  · obtain ⟨hf, hs, hop⟩ :=
      twoBladeRegimeI_optimal hπ hreg (twoBlade_equal_sides_regimeI_zero_mem hπ heq)
    exact ⟨_, mk hf (hs ▸ (ite_eq_left_iff.mpr (absurd hreg)).symm) hop⟩
  · have hr2 := ((twoBlade_equal_sides_no_regimeIII hπ heq).mp (lt_of_not_ge hreg)).le
    obtain ⟨hf, hs, hop⟩ :=
      twoBladeRegimeII_optimal hπ hr2 (twoBlade_equal_sides_regimeII_zero_mem hπ heq hr2)
    exact ⟨_, mk hf (hs ▸ (ite_eq_right_iff.mpr (fun h ↦ absurd h hreg)).symm) hop⟩

/-- **`remark:m2-equal-sides` (Singleton Pareto frontier)**: `{fmrmcObjVec sStar 0}`. -/
theorem twoBlade_equal_sides_paretoFrontier_singleton {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (heq : twoBladeS π 0 = twoBladeS π 1) :
    let sStar := if twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2
      then twoBladeSlemI π else twoBladeSlemII π
    fmrmcWeightObj (m := 2) π '' {q | IsParetoOptimal (m := 2) π q} = {fmrmcObjVec sStar 0} := by
  obtain ⟨q₀, hmin, hz, hs⟩ := twoBlade_equal_sides_isMinimumPoint hπ heq
  rw [image_paretoOptimal_eq_singleton_of_isMinimumPoint hmin, fmrmcWeightObj_def, hs]
  congr 3; ext i; simp [hz i]

end arxiv_2501_02117

end Papers
