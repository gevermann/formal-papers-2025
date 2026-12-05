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

public import Papers.arxiv_2501_02117.StarInterlacing

/-!
# General Star Compression for Arbitrary Friendship Weights

This module extends the star reduction of `StarReduction.lean` and `StarInterlacing.lean` to
**arbitrary** symmetric friendship-supported weight matrices $q$ (without assuming balanced spoke
ratios $q_{0, 2i-1} / \pi_{2i-1} = q_{0, 2i} / \pi_{2i}$).

## Main declarations

* `Papers.arxiv_2501_02117.avgSpokeRate`: the blade-averaged spoke rate
  $\overline{\mu}_i(q) = (q_{0, 2i-1} + q_{0, 2i}) / (\pi_{2i-1} + \pi_{2i})$.
* `Papers.arxiv_2501_02117.orthLiftMat_transpose_mul_deflatedSymmTransition_mul_of_supported`:
  compression $(\boldsymbol{U}_S)^T (\widehat{\boldsymbol{P}}(q) - \widetilde{\boldsymbol{J}})
  \boldsymbol{U}_S = \widehat{\boldsymbol{P}}_S(\overline{\mu}(q)) - \widetilde{\boldsymbol{J}}_S$
  for arbitrary symmetric friendship-supported weights $q$.
* `Papers.arxiv_2501_02117.starSlem_avgSpokeRate_le_slem`: global Cauchy-interlacing bound
  $\mathrm{SLEM}_S(\overline{\mu}(q)) \le \mathrm{SLEM}(q)$ for all feasible $q$.
* `Papers.arxiv_2501_02117.le_slem_of_star_test_vector_lower`,
  `Papers.arxiv_2501_02117.le_slem_of_star_test_vector_upper`: Rayleigh test-vector lower bounds
  on `slem π q` via lifted star test vectors `liftMat m *ᵥ w`.
* `Papers.arxiv_2501_02117.dotProduct_orthFriendCol_deflatedSymmTransition_orthLiftCol_diff`:
  exact off-diagonal coupling formula measuring spoke asymmetry
  $q_{0, 2j} / \pi_{2j} - q_{0, 2j-1} / \pi_{2j-1}$.

## Source correspondence

* Supports the rigorous $m = 2$ and $m \ge 3$ lower-bound and spoke-balance proofs in Sections 3-4
  of Saber Jafarizadeh, arXiv:2501.02117v1.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Blade-Averaged Spoke Rate and Star Compression -/

/-- Blade-averaged spoke rate $\overline{\mu}_i(q) = (q_{0, 2i-1} + q_{0, 2i}) /
(\pi_{2i-1} + \pi_{2i})$ associated with any symmetric weight matrix $q$ on $\mathcal{F}_m$. -/
noncomputable def avgSpokeRate {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) : ℝ :=
  (q 0 (bladeLeft i) + q 0 (bladeRight i)) / (π (bladeLeft i) + π (bladeRight i))

/-- Definitional formula for `avgSpokeRate`. -/
theorem avgSpokeRate_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) :
    avgSpokeRate π q i =
      (q 0 (bladeLeft i) + q 0 (bladeRight i)) / (π (bladeLeft i) + π (bladeRight i)) := by rfl

@[simp, grind =]
theorem avgSpokeRate_balancedFriendshipWeights {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) (i : Fin m) :
    avgSpokeRate π (balancedFriendshipWeights π qFriend μ) i = μ i := by
  have hS : π (bladeLeft i) + π (bladeRight i) ≠ 0 :=
    (add_pos (hπ.pos _) (hπ.pos _)).ne'
  rw [avgSpokeRate_def, balancedFriendshipWeights_zero_bladeLeft,
    balancedFriendshipWeights_zero_bladeRight, ← mul_add, mul_div_cancel_right₀ _ hS]

/-- Nonnegativity of `avgSpokeRate` for feasible friendship weights. -/
theorem avgSpokeRate_nonneg {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (i : Fin m) : 0 ≤ avgSpokeRate π q i :=
  div_nonneg (add_nonneg (hq.nonneg 0 (bladeLeft i)) (hq.nonneg 0 (bladeRight i)))
    (add_pos (hπ.pos _) (hπ.pos _)).le

private theorem sum_filter_ne_bladeLeft_ge_zero {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (i : Fin m) : q (bladeLeft i) 0 ≤ ∑ k with k ≠ bladeLeft i, q (bladeLeft i) k :=
  Finset.single_le_sum (fun k _ ↦ hq.nonneg (bladeLeft i) k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (bladeLeft_ne_zero i).symm⟩)

private theorem sum_filter_ne_bladeRight_ge_zero {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (i : Fin m) : q (bladeRight i) 0 ≤ ∑ k with k ≠ bladeRight i, q (bladeRight i) k :=
  Finset.single_le_sum (fun k _ ↦ hq.nonneg (bladeRight i) k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (bladeRight_ne_zero i).symm⟩)

/-- Upper bound `avgSpokeRate π q i ≤ 1` for feasible friendship weights. -/
theorem avgSpokeRate_le_one {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (i : Fin m) : avgSpokeRate π q i ≤ 1 := by
  have hS : 0 < π (bladeLeft i) + π (bladeRight i) := add_pos (hπ.pos _) (hπ.pos _)
  have hL : q 0 (bladeLeft i) ≤ π (bladeLeft i) := by
    rw [← hq.isSymm.apply 0 (bladeLeft i)]
    exact le_trans (sum_filter_ne_bladeLeft_ge_zero hq i) (hq.sum_le_pi (bladeLeft i))
  have hR : q 0 (bladeRight i) ≤ π (bladeRight i) := by
    rw [← hq.isSymm.apply 0 (bladeRight i)]
    exact le_trans (sum_filter_ne_bladeRight_ge_zero hq i) (hq.sum_le_pi (bladeRight i))
  rw [avgSpokeRate_def, div_le_one hS]
  linarith

/-- Center-degree budget $\sum_i (q_{0, 2i-1} + q_{0, 2i}) \le \pi_0$ for feasible weights. -/
theorem sum_spoke_le_center {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    (∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i))) ≤ π 0 := by
  have h0 := hq.sum_le_pi 0
  rw [Finset.sum_filter, sum_fin_two_mul_add_one] at h0
  simpa [centerVertex_eq_zero, bladeLeft_ne_zero, bladeRight_ne_zero] using h0

/-- Normalized center-degree budget $\sum_i \overline{\mu}_i(q) \vartheta_i^2 \le 1$. -/
theorem sum_avgSpokeRate_mul_sq_le_one {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    (∑ i : Fin m, avgSpokeRate π q i * (starSqrtRatio π i) ^ 2) ≤ 1 := by
  have heq : (∑ i : Fin m, avgSpokeRate π q i * (starSqrtRatio π i) ^ 2) =
      (∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i))) / π 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hS : π (bladeLeft i) + π (bladeRight i) ≠ 0 :=
      (add_pos (hπ.pos _) (hπ.pos _)).ne'
    rw [avgSpokeRate_def, starSqrtRatio_sq hπ i, div_mul_div_cancel₀ hS]
  rw [heq, div_le_one (hπ.pos 0)]
  exact sum_spoke_le_center hq

/-! ### Lifted Star Vector Identities -/

/-- Preservation of $\pi$-weighted linear sums under the lifting matrix $\Lambda$. -/
theorem sum_pi_mul_liftMat_mulVec {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (w : Fin (m + 1) → ℝ) :
    (∑ v : Fin (2 * m + 1), π v * (liftMat m *ᵥ w) v) =
      ∑ k : Fin (m + 1), starEquilibria π k * w k := by
  rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, liftMat_mulVec_zero,
    Fin.sum_univ_succ, starEquilibria_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [liftMat_mulVec_bladeLeft, liftMat_mulVec_bladeRight, starEquilibria_succ]
  ring

/-- Preservation of $\pi$-weighted squared norms under the lifting matrix $\Lambda$. -/
theorem sum_pi_mul_sq_liftMat_mulVec {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (w : Fin (m + 1) → ℝ) :
    (∑ v : Fin (2 * m + 1), π v * (liftMat m *ᵥ w) v ^ 2) =
      ∑ k : Fin (m + 1), starEquilibria π k * w k ^ 2 := by
  rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, liftMat_mulVec_zero,
    Fin.sum_univ_succ, starEquilibria_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [liftMat_mulVec_bladeLeft, liftMat_mulVec_bladeRight, starEquilibria_succ]
  ring

/-- Exact Laplacian quadratic form of the star weight matrix `starWeightMatrix πStar μ`. -/
theorem dotProduct_symmLaplacian_starWeightMatrix_mulVec {m : ℕ} (πStar : Fin (m + 1) → ℝ)
    (μ : Fin m → ℝ) (w : Fin (m + 1) → ℝ) :
    dotProduct w (symmLaplacian (starWeightMatrix πStar μ) *ᵥ w) =
      ∑ i : Fin m, μ i * πStar i.succ * (w 0 - w i.succ) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec (isSymm_starWeightMatrix πStar μ) w, Fin.sum_univ_succ]
  have h0 : (∑ v : Fin (m + 1), starWeightMatrix πStar μ 0 v * (w 0 - w v) ^ 2) =
      ∑ i : Fin m, μ i * πStar i.succ * (w 0 - w i.succ) ^ 2 := by
    rw [Fin.sum_univ_succ, starWeightMatrix_zero_zero, sub_self, sq, mul_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [starWeightMatrix_zero_succ]
  have hi : ∀ i : Fin m,
      (∑ v : Fin (m + 1), starWeightMatrix πStar μ i.succ v * (w i.succ - w v) ^ 2) =
        μ i * πStar i.succ * (w 0 - w i.succ) ^ 2 := fun i ↦ by
    rw [Fin.sum_univ_succ, starWeightMatrix_succ_zero]
    have hrest : (∑ j : Fin m, starWeightMatrix πStar μ i.succ j.succ * (w i.succ - w j.succ) ^ 2) =
        0 := Finset.sum_eq_zero fun j _ ↦ by rw [starWeightMatrix_succ_succ, zero_mul]
    rw [hrest, add_zero]; ring
  simp only [h0, hi]
  ring

private theorem sum_friendship_adj_left {m : ℕ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (i : Fin m) (f : Fin (2 * m + 1) → ℝ) (hf : f (bladeLeft i) = 0) :
    (∑ v : Fin (2 * m + 1), q (bladeLeft i) v * f v) =
      q (bladeLeft i) 0 * f 0 + q (bladeLeft i) (bladeRight i) * f (bladeRight i) := by
  rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, add_right_inj, Finset.sum_eq_single i]
  · rw [hf, mul_zero, zero_add]
  · intro j _ hji
    have h1 : ¬ (friendshipGraph m).Adj (bladeLeft i) (bladeLeft j) := by
      rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
      · exact bladeLeft_ne_zero j h
      · exact bladeLeft_ne_bladeRight_of_all j i h
    have h2 : ¬ (friendshipGraph m).Adj (bladeLeft i) (bladeRight j) := by
      rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
      · exact bladeRight_ne_zero j h
      · exact hji (bladeRight_injective m h)
    rw [hq_supp _ _ h1, hq_supp _ _ h2, zero_mul, zero_mul, add_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem sum_friendship_adj_right {m : ℕ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (i : Fin m) (f : Fin (2 * m + 1) → ℝ) (hf : f (bladeRight i) = 0) :
    (∑ v : Fin (2 * m + 1), q (bladeRight i) v * f v) =
      q (bladeRight i) 0 * f 0 + q (bladeRight i) (bladeLeft i) * f (bladeLeft i) := by
  rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, add_right_inj, Finset.sum_eq_single i]
  · rw [hf, mul_zero, add_zero]
  · intro j _ hji
    have h1 : ¬ (friendshipGraph m).Adj (bladeRight i) (bladeLeft j) := by
      rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
      · exact bladeLeft_ne_zero j h
      · exact hji (bladeLeft_injective m h)
    have h2 : ¬ (friendshipGraph m).Adj (bladeRight i) (bladeRight j) := by
      rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
      · exact bladeRight_ne_zero j h
      · exact bladeRight_ne_bladeLeft_of_all j i h
    rw [hq_supp _ _ h1, hq_supp _ _ h2, zero_mul, zero_mul, add_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact Laplacian quadratic form on lifted star vectors `liftMat m *ᵥ w`, for **arbitrary**
symmetric friendship-supported weights $q$ (the $q_{2i-1, 2i}$ friend terms cancel identically). -/
theorem dotProduct_liftMat_mulVec_symmLaplacian {m : ℕ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (w : Fin (m + 1) → ℝ) :
    dotProduct (liftMat m *ᵥ w) (symmLaplacian q *ᵥ (liftMat m *ᵥ w)) =
      ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2 := by
  let x := liftMat m *ᵥ w
  rw [dotProduct_symmLaplacian_mulVec hq_symm x, sum_fin_two_mul_add_one, centerVertex_eq_zero]
  have h0 : (∑ v : Fin (2 * m + 1), q 0 v * (x 0 - x v) ^ 2) =
      ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2 := by
    rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, sub_self, sq, mul_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [x, liftMat_mulVec_zero, liftMat_mulVec_bladeLeft, liftMat_mulVec_bladeRight]
    ring
  have hL : ∀ i : Fin m, (∑ v : Fin (2 * m + 1), q (bladeLeft i) v * (x (bladeLeft i) - x v) ^ 2) =
      q 0 (bladeLeft i) * (w 0 - w i.succ) ^ 2 := fun i ↦ by
    rw [sum_friendship_adj_left hq_supp i (fun v ↦ (x (bladeLeft i) - x v) ^ 2) (by simp)]
    simp only [x, liftMat_mulVec_zero, liftMat_mulVec_bladeLeft, liftMat_mulVec_bladeRight,
      sub_self, sq, mul_zero, add_zero, hq_symm.apply (bladeLeft i) 0]
    ring
  have hR : ∀ i : Fin m,
      (∑ v : Fin (2 * m + 1), q (bladeRight i) v * (x (bladeRight i) - x v) ^ 2) =
      q 0 (bladeRight i) * (w 0 - w i.succ) ^ 2 := fun i ↦ by
    rw [sum_friendship_adj_right hq_supp i (fun v ↦ (x (bladeRight i) - x v) ^ 2) (by simp)]
    simp only [x, liftMat_mulVec_zero, liftMat_mulVec_bladeLeft, liftMat_mulVec_bladeRight,
      sub_self, sq, mul_zero, add_zero, hq_symm.apply (bladeRight i) 0]
    ring
  have hLR : (∑ i : Fin m,
      ((∑ v : Fin (2 * m + 1), q (bladeLeft i) v * (x (bladeLeft i) - x v) ^ 2) +
        (∑ v : Fin (2 * m + 1), q (bladeRight i) v * (x (bladeRight i) - x v) ^ 2))) =
      ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hL i, hR i]; ring
  rw [h0, hLR]
  ring

/-- Equality between lifted friendship Laplacian form and reduced star Laplacian form. -/
theorem dotProduct_liftMat_mulVec_symmLaplacian_eq_star {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (w : Fin (m + 1) → ℝ) :
    dotProduct (liftMat m *ᵥ w) (symmLaplacian q *ᵥ (liftMat m *ᵥ w)) =
      dotProduct w
        (symmLaplacian (starWeightMatrix (starEquilibria π) (avgSpokeRate π q)) *ᵥ w) := by
  rw [dotProduct_liftMat_mulVec_symmLaplacian hq_symm hq_supp w,
    dotProduct_symmLaplacian_starWeightMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : π (bladeLeft i) + π (bladeRight i) ≠ 0 := (add_pos (hπ.pos _) (hπ.pos _)).ne'
  rw [avgSpokeRate_def, starEquilibria_succ, div_mul_cancel₀ _ hS]

private theorem matrix_eq_of_isSymm_of_dotProduct_mulVec_eq {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hquad : ∀ z : V → ℝ, dotProduct z (A *ᵥ z) = dotProduct z (B *ᵥ z)) : A = B := by
  classical
  let M : Matrix V V ℝ := A - B
  have hM : M.IsSymm := hA.sub hB
  have hM0 : ∀ z : V → ℝ, dotProduct z (M *ᵥ z) = 0 := fun z ↦ by
    dsimp [M]; rw [sub_mulVec, dotProduct_sub, sub_eq_zero]; exact hquad z
  have hbasis : ∀ a b : V, dotProduct (Pi.single a (1 : ℝ)) (M *ᵥ Pi.single b 1) = M a b :=
    fun a b ↦ by
      rw [dotProduct, Finset.sum_eq_single a]
      · rw [Pi.single_eq_same, one_mul, mulVec, dotProduct, Finset.sum_eq_single b]
        · rw [Pi.single_eq_same, mul_one]
        · intro k _ hkb; rw [Pi.single_eq_of_ne hkb, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro k _ hka; rw [Pi.single_eq_of_ne hka, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  ext i j
  have hii : M i i = 0 := by rw [← hbasis i i]; exact hM0 _
  have hjj : M j j = 0 := by rw [← hbasis j j]; exact hM0 _
  have hij := hM0 (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hbasis, hbasis, hbasis, hbasis,
    hii, hjj, hM.apply j i] at hij
  have hji : M j i = 0 := by linarith
  have hij0 : M i j = 0 := by rw [hM.apply j i]; exact hji
  exact sub_eq_zero.mp hij0

/-- **General star-compression identity**: for any symmetric friendship-supported weight matrix $q$
(even with unbalanced spoke rates), compressing
$\widehat{\boldsymbol{P}}(q) - \widetilde{\boldsymbol{J}}$ along $\boldsymbol{U}_S$ gives
$\widehat{\boldsymbol{P}}_S(\overline{\mu}(q)) - \widetilde{\boldsymbol{J}}_S$. -/
theorem orthLiftMat_transpose_mul_deflatedSymmTransition_mul_of_supported {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0) :
    (orthLiftMat π)ᵀ * deflatedSymmTransition π q * orthLiftMat π =
      deflatedSymmTransition (starEquilibria π)
        (starWeightMatrix (starEquilibria π) (avgSpokeRate π q)) := by
  let πS := starEquilibria π
  let qS := starWeightMatrix πS (avgSpokeRate π q)
  have hπS : IsPositiveDist πS := isPositiveDist_starEquilibria hπ
  have hsymL : ((orthLiftMat π)ᵀ * deflatedSymmTransition π q * orthLiftMat π).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_deflatedSymmTransition π hq_symm).eq, Matrix.mul_assoc]
  have hsymR : (deflatedSymmTransition πS qS).IsSymm :=
    isSymm_deflatedSymmTransition πS (isSymm_starWeightMatrix πS (avgSpokeRate π q))
  refine matrix_eq_of_isSymm_of_dotProduct_mulVec_eq hsymL hsymR fun z ↦ ?_
  let u : Fin (2 * m + 1) → ℝ := orthLiftMat π *ᵥ z
  let w : Fin (m + 1) → ℝ := diagInvSqrtPi πS *ᵥ z
  have hu_eq : u = diagSqrtPi π *ᵥ (liftMat m *ᵥ w) := by
    dsimp [u, w]
    rw [orthLiftMat_eq_diagSqrtPi_mul_liftMat hπ, mulVec_mulVec, mulVec_mulVec]
  have hinv_u : diagInvSqrtPi π *ᵥ u = liftMat m *ᵥ w := by
    rw [hu_eq, mulVec_mulVec, diagInvSqrtPi_mul_diagSqrtPi hπ, one_mulVec]
  have hL_quad :
      dotProduct z (((orthLiftMat π)ᵀ * deflatedSymmTransition π q * orthLiftMat π) *ᵥ z) =
      dotProduct u u -
        dotProduct (liftMat m *ᵥ w) (symmLaplacian q *ᵥ (liftMat m *ᵥ w)) -
        dotProduct z (((orthLiftMat π)ᵀ * projJ π * orthLiftMat π) *ᵥ z) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hdu : dotProduct u (deflatedSymmTransition π q *ᵥ u) =
        dotProduct u u -
          dotProduct (liftMat m *ᵥ w) (symmLaplacian q *ᵥ (liftMat m *ᵥ w)) -
          dotProduct u (projJ π *ᵥ u) := by
      have hLvec : u ᵥ* diagInvSqrtPi π = liftMat m *ᵥ w := by
        rw [← mulVec_transpose, (isSymm_diagInvSqrtPi π).eq, hinv_u]
      rw [deflatedSymmTransition_def, sub_mulVec, sub_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_sub]
      congr 2
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hinv_u, hLvec]
    have hproj : dotProduct u (projJ π *ᵥ u) =
        dotProduct z (((orthLiftMat π)ᵀ * projJ π * orthLiftMat π) *ᵥ z) := by
      calc dotProduct u (projJ π *ᵥ u)
          = dotProduct (orthLiftMat π *ᵥ z) (projJ π *ᵥ (orthLiftMat π *ᵥ z)) := rfl
        _ = dotProduct (vecMul z (orthLiftMat π)ᵀ) (projJ π *ᵥ (orthLiftMat π *ᵥ z)) := by
              rw [← vecMul_transpose]
        _ = dotProduct z ((orthLiftMat π)ᵀ *ᵥ (projJ π *ᵥ (orthLiftMat π *ᵥ z))) :=
              (dotProduct_mulVec _ _ _).symm
        _ = dotProduct z (((orthLiftMat π)ᵀ * projJ π * orthLiftMat π) *ᵥ z) := by
              rw [mulVec_mulVec, mulVec_mulVec]
    rw [hdu, hproj]
  have hR_quad : dotProduct z (deflatedSymmTransition πS qS *ᵥ z) =
      dotProduct z z - dotProduct w (symmLaplacian qS *ᵥ w) - dotProduct z (projJ πS *ᵥ z) := by
    have hSvec : z ᵥ* diagInvSqrtPi πS = w := by
      rw [← mulVec_transpose, (isSymm_diagInvSqrtPi πS).eq]
    rw [deflatedSymmTransition_def, sub_mulVec, sub_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_sub]
    congr 2
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hSvec]
  have huu : dotProduct u u = dotProduct z z := by
    calc dotProduct u u = dotProduct (orthLiftMat π *ᵥ z) u := rfl
      _ = dotProduct (vecMul z (orthLiftMat π)ᵀ) u := by rw [← vecMul_transpose]
      _ = dotProduct z ((orthLiftMat π)ᵀ *ᵥ u) := (dotProduct_mulVec _ _ _).symm
      _ = dotProduct z (((orthLiftMat π)ᵀ * orthLiftMat π) *ᵥ z) := by
            dsimp [u]; rw [mulVec_mulVec]
      _ = dotProduct z z := by rw [orthLiftMat_transpose_mul_self hπ, one_mulVec]
  rw [hL_quad, hR_quad, huu, orthLiftMat_transpose_mul_projJ_mul hπ,
    dotProduct_liftMat_mulVec_symmLaplacian_eq_star hπ hq_symm hq_supp w]

/-- **Global star-compression lower bound**: for any feasible friendship weights $q$,
the SLEM of the averaged star chain $\overline{\mu}(q)$ is at most `slem π q`. -/
theorem starSlem_avgSpokeRate_le_slem {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    slem (starEquilibria π) (starWeightMatrix (starEquilibria π) (avgSpokeRate π q)) ≤
      slem π q := by
  let πS := starEquilibria π
  let qS := starWeightMatrix πS (avgSpokeRate π q)
  have hS : (slem π q • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
        deflatedSymmTransition π q).PosSemidef ∧
      (slem π q • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
        deflatedSymmTransition π q).PosSemidef := by
    have h := (slem_le_iff_posSemidef π hq.isSymm (slem π q)).mp le_rfl
    have eq1 : slem π q • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
        deflatedSymmTransition π q =
        (slem π q - 1) • 1 + diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π + projJ π := by
      rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
    have eq2 : slem π q • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
        deflatedSymmTransition π q =
        (slem π q + 1) • 1 - diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π - projJ π := by
      rw [deflatedSymmTransition_def, add_smul, one_smul]; abel
    rw [eq1, eq2]; exact h
  have hU : (orthLiftMat π)ᴴ * orthLiftMat π = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact orthLiftMat_transpose_mul_self hπ
  have hcomp := orthLiftMat_transpose_mul_deflatedSymmTransition_mul_of_supported hπ hq.isSymm
    hq.zero_of_not_adj
  have h1 := hS.1.conjTranspose_mul_mul_same (orthLiftMat π)
  have h2 := hS.2.conjTranspose_mul_mul_same (orthLiftMat π)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU,
    Matrix.conjTranspose_eq_transpose_of_trivial, hcomp] at h1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU,
    Matrix.conjTranspose_eq_transpose_of_trivial, hcomp] at h2
  rw [slem_le_iff_posSemidef πS (isSymm_starWeightMatrix πS (avgSpokeRate π q)) (slem π q)]
  have eq1 : (slem π q - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      diagInvSqrtPi πS * symmLaplacian qS * diagInvSqrtPi πS + projJ πS =
      slem π q • 1 - deflatedSymmTransition πS qS := by
    rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
  have eq2 : (slem π q + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      diagInvSqrtPi πS * symmLaplacian qS * diagInvSqrtPi πS - projJ πS =
      slem π q • 1 + deflatedSymmTransition πS qS := by
    rw [deflatedSymmTransition_def, add_smul, one_smul]; abel
  rw [eq1, eq2]
  exact ⟨h1, h2⟩

/-! ### Lifted Star Test-Vector Lower Bounds -/

/-- Rayleigh test-vector lower bound on `slem π q` (upper eigenvalue tail) from a star test vector
$w \in \mathbb{R}^{m+1}$ orthogonal to $\mathbf{1}$ with respect to `starEquilibria π`. -/
theorem le_slem_of_star_test_vector_lower {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    {B : ℝ} (w : Fin (m + 1) → ℝ)
    (horth : ∑ k : Fin (m + 1), starEquilibria π k * w k = 0)
    (hpos : 0 < ∑ k : Fin (m + 1), starEquilibria π k * w k ^ 2)
    (hquad : (∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) ≤
      (1 - B) * (∑ k : Fin (m + 1), starEquilibria π k * w k ^ 2)) :
    B ≤ slem π q := by
  refine le_slem_of_test_vector_lower hπ hq_symm (liftMat m *ᵥ w) ?_ ?_ ?_
  · rwa [sum_pi_mul_liftMat_mulVec]
  · rwa [sum_pi_mul_sq_liftMat_mulVec]
  · rwa [dotProduct_liftMat_mulVec_symmLaplacian hq_symm hq_supp, sum_pi_mul_sq_liftMat_mulVec]

/-- Rayleigh test-vector lower bound on `slem π q` (lower eigenvalue tail) from a star test vector
$w \in \mathbb{R}^{m+1}$ orthogonal to $\mathbf{1}$ with respect to `starEquilibria π`. -/
theorem le_slem_of_star_test_vector_upper {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    {B : ℝ} (w : Fin (m + 1) → ℝ)
    (horth : ∑ k : Fin (m + 1), starEquilibria π k * w k = 0)
    (hpos : 0 < ∑ k : Fin (m + 1), starEquilibria π k * w k ^ 2)
    (hquad : (1 + B) * (∑ k : Fin (m + 1), starEquilibria π k * w k ^ 2) ≤
      ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) :
    B ≤ slem π q := by
  refine le_slem_of_test_vector_upper hπ hq_symm (liftMat m *ᵥ w) ?_ ?_ ?_
  · rwa [sum_pi_mul_liftMat_mulVec]
  · rwa [sum_pi_mul_sq_liftMat_mulVec]
  · rwa [dotProduct_liftMat_mulVec_symmLaplacian hq_symm hq_supp, sum_pi_mul_sq_liftMat_mulVec]

/-! ### Friend-Star Spoke Asymmetry Coupling -/

private theorem orthLiftCol_succ_apply_of_ne_left {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {i j : Fin m} (hij : i ≠ j) : orthLiftCol π i.succ (bladeLeft j) = 0 := by
  simp [orthLiftCol_succ, bladeLeft_inj.not.mpr hij, bladeRight_ne_bladeLeft_of_all i j]

private theorem orthLiftCol_succ_apply_of_ne_right {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {i j : Fin m} (hij : i ≠ j) : orthLiftCol π i.succ (bladeRight j) = 0 := by
  simp [orthLiftCol_succ, bladeLeft_ne_bladeRight_of_all i j, bladeRight_inj.not.mpr hij]

/-- Off-diagonal coupling between a friend-blade mode `orthFriendCol π j` and a star mode
`orthLiftCol π i.succ` under `symmTransition π q`. -/
theorem orthFriendCol_dotProduct_symmTransition_orthLiftCol {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    (j i : Fin m) :
    dotProduct (orthFriendCol π j) (symmTransition π q *ᵥ orthLiftCol π i.succ) =
      if j = i then
        (Real.sqrt (π (bladeLeft j) * π (bladeRight j)) /
          (π (bladeLeft j) + π (bladeRight j))) *
          (q 0 (bladeRight j) / π (bladeRight j) - q 0 (bladeLeft j) / π (bladeLeft j))
      else 0 := by
  have hS : 0 < π (bladeLeft j) + π (bladeRight j) := add_pos (hπ.pos _) (hπ.pos _)
  have hS_ne : Real.sqrt (π (bladeLeft j) + π (bladeRight j)) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  have horth : dotProduct (orthFriendCol π j) (orthLiftCol π i.succ) = 0 := by
    have h := congrArg (fun M ↦ M i.succ j) (orthLiftMat_transpose_mul_orthFriendMat π)
    simpa [Matrix.mul_apply, dotProduct, mul_comm] using h
  rw [symmTransition_def, sub_mulVec, one_mulVec, dotProduct_sub, horth, zero_sub]
  let f : Fin (2 * m + 1) → ℝ := diagInvSqrtPi π *ᵥ orthFriendCol π j
  let g : Fin (2 * m + 1) → ℝ := diagInvSqrtPi π *ᵥ orthLiftCol π i.succ
  have hdot : dotProduct (orthFriendCol π j)
      ((diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π) *ᵥ orthLiftCol π i.succ) =
      dotProduct f (symmLaplacian q *ᵥ g) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    congr 1
    ext u
    simp only [vecMul, dotProduct, f, diagInvSqrtPi_def, mulVec_diagonal]
    rw [Finset.sum_eq_single u]
    · rw [Matrix.diagonal_apply_eq, mul_comm]
    · intro k _ hku; rw [Matrix.diagonal_apply_ne _ hku, mul_zero]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hdot, dotProduct]
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthFriendCol_apply_zero, mul_zero]
  have hfi : ∀ k : Fin m, k ≠ j →
      f (bladeLeft k) = 0 ∧ f (bladeRight k) = 0 := fun k hk ↦ by
    dsimp [f]
    rw [diagInvSqrtPi_def, mulVec_diagonal, mulVec_diagonal]
    have hL : orthFriendCol π j (bladeLeft k) = 0 := by
      simp [orthFriendCol_def, bladeLeft_inj.not.mpr hk.symm, bladeRight_ne_bladeLeft_of_all j k]
    have hR : orthFriendCol π j (bladeRight k) = 0 := by
      simp [orthFriendCol_def, bladeLeft_ne_bladeRight_of_all j k, bladeRight_inj.not.mpr hk.symm]
    rw [hL, hR, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩
  have hsum_j :
      (∑ k : Fin m,
        (f (bladeLeft k) * (symmLaplacian q *ᵥ g) (bladeLeft k) +
          f (bladeRight k) * (symmLaplacian q *ᵥ g) (bladeRight k))) =
        f (bladeLeft j) * (symmLaplacian q *ᵥ g) (bladeLeft j) +
          f (bladeRight j) * (symmLaplacian q *ᵥ g) (bladeRight j) := by
    rw [Finset.sum_eq_single j]
    · intro k _ hkj; rw [(hfi k hkj).1, (hfi k hkj).2, zero_mul, zero_mul, add_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [sum_fin_two_mul_add_one, centerVertex_eq_zero, hf0, zero_mul, zero_add, hsum_j]
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthLiftCol_succ_apply_zero, mul_zero]
  have hfL : f (bladeLeft j) =
      Real.sqrt (π (bladeRight j)) /
        (Real.sqrt (π (bladeLeft j)) * Real.sqrt (π (bladeLeft j) + π (bladeRight j))) := by
    dsimp [f]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthFriendCol_apply_bladeLeft]; ring
  have hfR : f (bladeRight j) =
      -(Real.sqrt (π (bladeLeft j)) /
        (Real.sqrt (π (bladeRight j)) * Real.sqrt (π (bladeLeft j) + π (bladeRight j)))) := by
    dsimp [f]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthFriendCol_apply_bladeRight]; ring
  have hrowL : (symmLaplacian q *ᵥ g) (bladeLeft j) =
      q (bladeLeft j) 0 * (g (bladeLeft j) - g 0) +
        q (bladeLeft j) (bladeRight j) * (g (bladeLeft j) - g (bladeRight j)) := by
    rw [symmLaplacian_mulVec_apply]
    exact sum_friendship_adj_left hq_supp j (fun v ↦ g (bladeLeft j) - g v) (sub_self _)
  have hrowR : (symmLaplacian q *ᵥ g) (bladeRight j) =
      q (bladeRight j) 0 * (g (bladeRight j) - g 0) +
        q (bladeRight j) (bladeLeft j) * (g (bladeRight j) - g (bladeLeft j)) := by
    rw [symmLaplacian_mulVec_apply]
    exact sum_friendship_adj_right hq_supp j (fun v ↦ g (bladeRight j) - g v) (sub_self _)
  by_cases hji : j = i
  · subst hji
    have hgL : g (bladeLeft j) = 1 / Real.sqrt (π (bladeLeft j) + π (bladeRight j)) := by
      dsimp [g]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthLiftCol_succ_apply_bladeLeft,
        mul_div_assoc', inv_mul_cancel₀ (hπ.sqrt_ne_zero _), one_div]
    have hgR : g (bladeRight j) = 1 / Real.sqrt (π (bladeLeft j) + π (bladeRight j)) := by
      dsimp [g]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthLiftCol_succ_apply_bladeRight,
        mul_div_assoc', inv_mul_cancel₀ (hπ.sqrt_ne_zero _), one_div]
    simp only [↓reduceIte]
    rw [hrowL, hrowR, hg0, hgL, hgR, sub_self, mul_zero, add_zero, sub_zero, hfL, hfR,
      ← hq_symm.apply 0 (bladeLeft j), ← hq_symm.apply 0 (bladeRight j)]
    have hL_pos : 0 < π (bladeLeft j) := hπ.pos _
    have hR_pos : 0 < π (bladeRight j) := hπ.pos _
    rw [Real.sqrt_mul hL_pos.le]
    field_simp [hπ.ne_zero _, hπ.sqrt_ne_zero _, hS_ne, hS.ne']
    ring_nf
    rw [Real.sq_sqrt hL_pos.le, Real.sq_sqrt hR_pos.le, Real.sq_sqrt hS.le]
    ring
  · have hgL : g (bladeLeft j) = 0 := by
      dsimp [g]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthLiftCol_succ_apply_of_ne_left π
        (Ne.symm hji), mul_zero]
    have hgR : g (bladeRight j) = 0 := by
      dsimp [g]; rw [diagInvSqrtPi_def, mulVec_diagonal, orthLiftCol_succ_apply_of_ne_right π
        (Ne.symm hji), mul_zero]
    simp only [hji, ↓reduceIte]
    rw [hrowL, hrowR, hg0, hgL, hgR]
    simp

/-- Coupling of a friend-blade mode `orthFriendCol π j` with the difference of two star modes
`orthLiftCol π j.succ - orthLiftCol π k.succ` under `deflatedSymmTransition π q` ($j \ne k$). -/
theorem orthFriendCol_dotProduct_deflatedSymmTransition_orthLiftCol_diff {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq_symm : q.IsSymm)
    (hq_supp : ∀ u v : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj u v → q u v = 0)
    {j k : Fin m} (hjk : j ≠ k) :
    dotProduct (orthFriendCol π j)
        (deflatedSymmTransition π q *ᵥ (orthLiftCol π j.succ - orthLiftCol π k.succ)) =
      (Real.sqrt (π (bladeLeft j) * π (bladeRight j)) / (π (bladeLeft j) + π (bladeRight j))) *
        (q 0 (bladeRight j) / π (bladeRight j) - q 0 (bladeLeft j) / π (bladeLeft j)) := by
  have hproj0 : ∀ x : Fin (2 * m + 1) → ℝ, dotProduct (orthFriendCol π j) (projJ π *ᵥ x) = 0 := by
    intro x
    have hmat : (orthFriendMat π)ᵀ * projJ π = 0 := by
      rw [← Matrix.transpose_transpose (projJ π), ← Matrix.transpose_mul,
        (isSymm_projJ π).eq, projJ_mul_orthFriendMat π, Matrix.transpose_zero]
    have hrow : dotProduct (orthFriendCol π j) (projJ π *ᵥ x) =
        (((orthFriendMat π)ᵀ * projJ π) *ᵥ x) j := by
      rw [← mulVec_mulVec, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [orthFriendMat_apply]
    rw [hrow, hmat, zero_mulVec, Pi.zero_apply]
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec, dotProduct_sub, hproj0,
    sub_zero, mulVec_sub, dotProduct_sub,
    orthFriendCol_dotProduct_symmTransition_orthLiftCol hπ hq_symm hq_supp j j,
    orthFriendCol_dotProduct_symmTransition_orthLiftCol hπ hq_symm hq_supp j k]
  simp [hjk]

end arxiv_2501_02117

end Papers

