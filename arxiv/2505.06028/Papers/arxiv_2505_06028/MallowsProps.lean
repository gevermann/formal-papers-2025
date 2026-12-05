module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06028.ImpartialProps

/-!
# Mallows Models $\mathcal{M}_{m\text{ last}}$ and $\mathcal{M}_{m\text{ first}}$

Block-swap ranking equilibrium, exact logarithmic and multiplicative saddle points for the Mallows
cultures $\mathcal{M}_{m\text{ last}}$ and $\mathcal{M}_{m\text{ first}}$, explicit partition and
cumulant Hessian constants for $\mathcal{M}_{3\text{ last}}$ and $\mathcal{M}_{4\text{ last}}$, and
inclusion-exclusion, univariate transformed polynomials, subcritical saddle points, and strict
exponential base dominance for $\mathcal{M}_{3\text{ first}}$ from Sections 4.2, 6.2, and 7.2 and
Appendices C.2 and C.3 of Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, and Vlady
Ravelomanana, *Probability of a Condorcet Winner for Large Electorates: An Analytic Combinatorics
Approach* (`arXiv:2505.06028v1`).

## Main declarations

- `mallowsLastLogSaddle`, `mallowsLastSaddle`, `mallowsFirstLogSaddle`, `mallowsFirstSaddle`,
  `blockSwapRanking`, `two_mul_kendallTauDist_blockSwapRanking_sub`,
  `mallowsLastCulture_subsetProb_mul_exp_logSaddle_eq`, `mallowsLastCulture_logSaddlePoint`,
  `mallowsLastCulture_saddlePoint`, `mallowsFirstCulture_logSaddlePoint`,
  `mallowsFirstCulture_saddlePoint`.
- `subcriticalSet_mallowsLastLogSaddle_three`, `criticalSet_mallowsLastLogSaddle_three`,
  `mallowsNormConst_three_eq`, `mallowsLastCulture_three_evalReal_saddle`,
  `mallowsLastCulture_three_det_cumulantHessian`, `subcriticalSet_mallowsLastLogSaddle_four`,
  `criticalSet_mallowsLastLogSaddle_four`, `mallowsLastCulture_four_evalReal_saddle`,
  `mallowsLastCulture_four_prose_formula_ne_at_log_two`,
  `mallowsLastCulture_four_prose_formula_ne_at_zero`.
- `mallowsFirstCulture_three_one_sub_condorcetWinnerProb`,
  `mallowsFirstCulture_three_eval_transformedCharPoly_candOne`,
  `mallowsFirstCulture_three_eval_transformedCharPoly_candTwo`,
  `mallowsFirstThreeSaddleOne`, `mallowsFirstThreeSaddleTwo`,
  `mallowsFirstCulture_three_transformedSaddlePoint_candOne`,
  `mallowsFirstCulture_three_transformedSaddlePoint_candTwo`,
  `mallowsFirstThreeSaddleOne_lt_one`, `mallowsFirstThreeSaddleTwo_lt_one`,
  `mallowsFirstThreeBaseOne`, `mallowsFirstThreeBaseTwo`, `mallowsFirstThreeBaseOne_lt_baseTwo`.

## Source correspondence

- `arxiv.tex`:
  - Section 4.2 (`\label{th_saddle-point-mallows}`, lines 908–985) and
    Section 6.2 (`\label{th_mallows-4-last}`, lines 1259–1280).
  - Section 7.2 (`\label{th_saddle-point-mallows-m-first}`, lines
    1421–1458) and Appendices C.2–C.3 (lines 4659–4755).

## Formalization notes

- In Section 6.2 (line 1276 of `arXiv:2505.06028v1`), the prose display writes
  $P(\bm{\zeta}) = 8 \gamma e^{-3\rho}(1 + e^{-\rho})(1/2 + e^{-\rho})^2$ for
  $\mathcal{M}_{4\text{ last}}$, whereas the exact evaluation proved in
  `mallowsLastCulture_four_evalReal_saddle` is
  $2 \gamma e^{-3\rho}(1 + e^{-\rho})(1 + 4e^{-\rho} + e^{-2\rho})$, disproved for all
  $\rho \in \mathbb{R}$ (`mallowsLastCulture_four_prose_formula_ne`), at $\rho = \log 2 > 0$
  (`mallowsLastCulture_four_prose_formula_ne_at_log_two`), and at $\rho = 0$
  (`mallowsLastCulture_four_prose_formula_ne_at_zero`).
-/

public section

namespace Papers.arxiv_2505_06028

open MvPowerSeries

/-! ### 1. Saddle Points in Mallows Models $\mathcal{M}_{m\text{ last}}$ and
$\mathcal{M}_{m\text{ first}}$ -/

/-- Logarithmic saddle-point vector $\bm{\tau}$ of $\mathcal{M}_{m\text{ last}}$ for the Condorcet
threshold, with $0$-indexed $j$-th component $(-m + 2j)\rho / 2$. -/
noncomputable def mallowsLastLogSaddle (m : ℕ) (ρ : ℝ) (j : Fin (m - 1)) : ℝ :=
  (-(m : ℝ) + 2 * (j.1 : ℝ)) * ρ / 2

/-- Unfolding definition of `mallowsLastLogSaddle`. -/
theorem mallowsLastLogSaddle_def (m : ℕ) (ρ : ℝ) :
    mallowsLastLogSaddle m ρ = fun j ↦ (-(m : ℝ) + 2 * (j.1 : ℝ)) * ρ / 2 := by rfl

@[simp, grind =]
theorem mallowsLastLogSaddle_apply (m : ℕ) (ρ : ℝ) (j : Fin (m - 1)) :
    mallowsLastLogSaddle m ρ j = (-(m : ℝ) + 2 * (j.1 : ℝ)) * ρ / 2 := by rfl

/-- Multiplicative saddle-point vector $\bm{\zeta} = e^{\bm{\tau}}$ of
$\mathcal{M}_{m\text{ last}}$. -/
noncomputable def mallowsLastSaddle (m : ℕ) (ρ : ℝ) : Fin (m - 1) → ℝ :=
  Real.expVec (mallowsLastLogSaddle m ρ)

/-- Unfolding definition of `mallowsLastSaddle`. -/
theorem mallowsLastSaddle_def (m : ℕ) (ρ : ℝ) :
    mallowsLastSaddle m ρ = Real.expVec (mallowsLastLogSaddle m ρ) := by rfl

@[simp, grind =]
theorem mallowsLastSaddle_apply (m : ℕ) (ρ : ℝ) (j : Fin (m - 1)) :
    mallowsLastSaddle m ρ j = Real.exp ((-(m : ℝ) + 2 * (j.1 : ℝ)) * ρ / 2) := by
  rw [mallowsLastSaddle_def, Real.expVec_apply, mallowsLastLogSaddle_apply]

/-- Logarithmic saddle-point vector $\bm{\tau}$ of $\mathcal{M}_{m\text{ first}}$ for the Condorcet
threshold, with $0$-indexed $j$-th component $(m - 2j)\rho / 2$. -/
noncomputable def mallowsFirstLogSaddle (m : ℕ) (ρ : ℝ) (j : Fin (m - 1)) : ℝ :=
  ((m : ℝ) - 2 * (j.1 : ℝ)) * ρ / 2

/-- Unfolding definition of `mallowsFirstLogSaddle`. -/
theorem mallowsFirstLogSaddle_def (m : ℕ) (ρ : ℝ) :
    mallowsFirstLogSaddle m ρ = fun j ↦ ((m : ℝ) - 2 * (j.1 : ℝ)) * ρ / 2 := by rfl

@[simp, grind =]
theorem mallowsFirstLogSaddle_apply (m : ℕ) (ρ : ℝ) (j : Fin (m - 1)) :
    mallowsFirstLogSaddle m ρ j = ((m : ℝ) - 2 * (j.1 : ℝ)) * ρ / 2 := by rfl

/-- Multiplicative saddle-point vector $\bm{\zeta} = e^{\bm{\tau}}$ of
$\mathcal{M}_{m\text{ first}}$. -/
noncomputable def mallowsFirstSaddle (m : ℕ) (ρ : ℝ) : Fin (m - 1) → ℝ :=
  Real.expVec (mallowsFirstLogSaddle m ρ)

/-- Unfolding definition of `mallowsFirstSaddle`. -/
theorem mallowsFirstSaddle_def (m : ℕ) (ρ : ℝ) :
    mallowsFirstSaddle m ρ = Real.expVec (mallowsFirstLogSaddle m ρ) := by rfl

@[simp, grind =]
theorem mallowsFirstSaddle_apply (m : ℕ) (ρ : ℝ) (j : Fin (m - 1)) :
    mallowsFirstSaddle m ρ j = Real.exp (((m : ℝ) - 2 * (j.1 : ℝ)) * ρ / 2) := by
  rw [mallowsFirstSaddle_def, Real.expVec_apply, mallowsFirstLogSaddle_apply]

/-- Natural-number block-swap rank map around pivot $k < m$: shifts $p < k$ by $+(m - k)$, sends
$k \mapsto m - 1 - k$, and shifts $p > k$ by $-(k + 1)$. -/
def blockSwapRankVal (m k p : ℕ) : ℕ :=
  if p < k then p + (m - k) else if p = k then m - 1 - k else p - (k + 1)

private theorem blockSwapRankVal_lt {m k p : ℕ} (hk : k < m) (hp : p < m) :
    blockSwapRankVal m k p < m := by dsimp [blockSwapRankVal]; split_ifs <;> omega

private theorem blockSwapRankVal_inv {m k p : ℕ} (hk : k < m) (hp : p < m) :
    blockSwapRankVal m (m - 1 - k) (blockSwapRankVal m k p) = p := by
  dsimp [blockSwapRankVal]; split_ifs <;> omega

private theorem blockSwapRankVal_self (m k : ℕ) : blockSwapRankVal m k k = m - 1 - k := by
  dsimp [blockSwapRankVal]; split_ifs <;> omega

private theorem blockSwapRankVal_lt_self_iff {m k p : ℕ}
    (hk : k < m) (hp : p < m) (hne : p ≠ k) :
    blockSwapRankVal m k p < blockSwapRankVal m k k ↔ ¬ (p < k) := by
  dsimp [blockSwapRankVal]; split_ifs <;> omega

private theorem blockSwapRankVal_adv_sub {m k p₁ p₂ : ℕ}
    (hk : k < m) (hp₁ : p₁ < m) (hp₂ : p₂ < m) (hne₁ : p₁ ≠ k) (hne₂ : p₂ ≠ k) :
    (if blockSwapRankVal m k p₂ < blockSwapRankVal m k p₁ then (1 : ℝ) else 0) -
      (if p₂ < p₁ then (1 : ℝ) else 0) =
    (if p₁ < k then (1 : ℝ) else 0) - (if p₂ < k then (1 : ℝ) else 0) := by
  dsimp [blockSwapRankVal]; split_ifs <;> norm_num <;> omega

private theorem blockSwapRankVal_target_sub {m k p : ℕ} (hk : k < m) (hp : p < m) (hne : p ≠ k) :
    (if blockSwapRankVal m k k < blockSwapRankVal m k p then (1 : ℝ) else 0) -
      (if k < p then (1 : ℝ) else 0) = 2 * (if p < k then (1 : ℝ) else 0) - 1 := by
  dsimp [blockSwapRankVal]; split_ifs <;> norm_num <;> omega

/-- Block-swap rank permutation around pivot rank $k \in \mathrm{Fin}\, m$. -/
def blockSwapRankPerm {m : ℕ} (k : Fin m) : Equiv.Perm (Fin m) where
  toFun p := ⟨blockSwapRankVal m k.1 p.1, blockSwapRankVal_lt k.2 p.2⟩
  invFun p := ⟨blockSwapRankVal m (m - 1 - k.1) p.1, blockSwapRankVal_lt (by omega) p.2⟩
  left_inv p := Fin.ext (blockSwapRankVal_inv k.2 p.2)
  right_inv p := by
    ext; dsimp
    have hk : m - 1 - (m - 1 - k.1) = k.1 := by omega
    have h := blockSwapRankVal_inv (k := m - 1 - k.1) (by omega) p.2
    rwa [hk] at h

@[simp]
theorem val_blockSwapRankPerm {m : ℕ} (k p : Fin m) :
    (blockSwapRankPerm k p).1 = blockSwapRankVal m k.1 p.1 := by rfl

/-- Block-swap involution on rankings $r \in S_m$: swaps the blocks of candidates ranked above and
below candidate $m$ while preserving relative order within each block. -/
def blockSwapRanking {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  r.trans (blockSwapRankPerm (r (targetCand m)))

/-- Unfolding definition of `blockSwapRanking`. -/
theorem blockSwapRanking_def {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    blockSwapRanking r = r.trans (blockSwapRankPerm (r (targetCand m))) := by rfl

@[simp]
theorem val_blockSwapRanking_apply {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) (c : Fin m) :
    (blockSwapRanking r c).1 = blockSwapRankVal m (r (targetCand m)).1 (r c).1 := by rfl

/-- `blockSwapRanking` is an involution on `Equiv.Perm (Fin m)`. -/
@[simp]
theorem blockSwapRanking_involutive {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    blockSwapRanking (blockSwapRanking r) = r := by
  ext c; simp only [val_blockSwapRanking_apply, blockSwapRankVal_self]
  exact blockSwapRankVal_inv (r (targetCand m)).2 (r c).2

/-- `blockSwapRanking` complements the set of adversaries ranked above target candidate $m$. -/
theorem adversariesAbove_blockSwapRanking {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    adversariesAbove (blockSwapRanking r) = Finset.univ \ adversariesAbove r := by
  ext j
  simp only [mem_adversariesAbove_iff, prefersAdversary_iff, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Fin.lt_def, val_blockSwapRanking_apply]
  have hne : (r (adversaryCand j)).1 ≠ (r (targetCand m)).1 :=
    fun h ↦ adversaryCand_ne_targetCand j (r.injective (Fin.ext h))
  exact blockSwapRankVal_lt_self_iff (r (targetCand m)).2 (r (adversaryCand j)).2 hne

private theorem ite_blockSwapRanking_adv_sub {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j l : Fin (m - 1)) :
    (if blockSwapRanking r (adversaryCand l) < blockSwapRanking r (adversaryCand j) then
        (1 : ℝ) else 0) -
      (if r (adversaryCand l) < r (adversaryCand j) then (1 : ℝ) else 0) =
    (if j ∈ adversariesAbove r then (1 : ℝ) else 0) -
      (if l ∈ adversariesAbove r then (1 : ℝ) else 0) := by
  simp only [mem_adversariesAbove_iff, prefersAdversary_iff, Fin.lt_def, val_blockSwapRanking_apply]
  exact blockSwapRankVal_adv_sub (r (targetCand m)).2 (r (adversaryCand j)).2
    (r (adversaryCand l)).2 (fun h ↦ adversaryCand_ne_targetCand j (r.injective (Fin.ext h)))
    (fun h ↦ adversaryCand_ne_targetCand l (r.injective (Fin.ext h)))

private theorem ite_blockSwapRanking_target_sub {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    (if blockSwapRanking r (targetCand m) < blockSwapRanking r (adversaryCand j) then
        (1 : ℝ) else 0) -
      (if r (targetCand m) < r (adversaryCand j) then (1 : ℝ) else 0) =
    2 * (if j ∈ adversariesAbove r then (1 : ℝ) else 0) - 1 := by
  simp only [mem_adversariesAbove_iff, prefersAdversary_iff, Fin.lt_def, val_blockSwapRanking_apply]
  exact blockSwapRankVal_target_sub (r (targetCand m)).2 (r (adversaryCand j)).2
    (fun h ↦ adversaryCand_ne_targetCand j (r.injective (Fin.ext h)))

private theorem kendallTauDist_one_eq_sum {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    (kendallTauDist r 1 : ℝ) =
      (∑ j : Fin (m - 1), ∑ l : Fin (m - 1),
        if j < l then (if r (adversaryCand l) < r (adversaryCand j) then (1 : ℝ) else 0) else 0) +
      ∑ j : Fin (m - 1), (if r (targetCand m) < r (adversaryCand j) then (1 : ℝ) else 0) := by
  rw [kendallTauDist_def]
  have hcard : (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦
      p.1 < p.2 ∧ (r p.1 < r p.2 ↔ (1 : Equiv.Perm (Fin m)) p.2 < (1 : Equiv.Perm (Fin m)) p.1)
    ).card : ℝ) = ∑ a : Fin m, ∑ b : Fin m, if a < b then (if r b < r a then 1 else 0) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Equiv.Perm.coe_one, id_eq, Nat.cast_one]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a < b
    · have hiff : (r a < r b ↔ b < a) ↔ r b < r a := by
        simp only [lt_asymm hab, iff_false, not_lt]
        exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun h ↦ hab.ne (r.injective h.symm)), le_of_lt⟩
      simp [hab, hiff]
    · simp [hab]
  rw [hcard]
  have hsplit (f : Fin m → ℝ) :
      (∑ c : Fin m, f c) = (∑ j : Fin (m - 1), f (adversaryCand j)) + f (targetCand m) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (targetCand m))]; congr 1; symm
    refine Finset.sum_bij (fun (j : Fin (m - 1)) _ ↦ adversaryCand (m := m) j)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨adversaryCand_ne_targetCand j, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ adversaryCand_injective h) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
    have hne : c.1 ≠ m - 1 := fun h ↦
      (Finset.mem_erase.mp hc).1 (Fin.ext (h.trans (val_targetCand m).symm))
    exact ⟨⟨c.1, by omega⟩, Finset.mem_univ _, Fin.ext (val_adversaryCand _)⟩
  rw [hsplit]
  have htarget : (∑ b : Fin m,
      if targetCand m < b then (if r b < r (targetCand m) then (1 : ℝ) else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      have hnot : ¬ (targetCand m < b) := by rw [← Fin.val_fin_lt, val_targetCand]; omega
      simp [hnot]
  rw [htarget, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsplit]
  have hlt : adversaryCand j < targetCand m := by
    rw [← Fin.val_fin_lt, val_adversaryCand, val_targetCand]; exact j.2
  simp only [hlt, ↓reduceIte]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hjl : (adversaryCand j < adversaryCand l) ↔ j < l := by
    simp only [← Fin.val_fin_lt, val_adversaryCand]
  by_cases h : j < l <;> simp [hjl, h]

/-- Exact Kendall-tau distance shift under `blockSwapRanking`: for every ranking $r \in S_m$ with
$X = \mathrm{adversariesAbove}(r)$, $2(d(\mathrm{blockSwapRanking}(r), 1) - d(r, 1)) =
\sum_{j \in X} (m - 2 j) - \sum_{j \in \mathcal{A} \setminus X} (m - 2 j)$. -/
theorem two_mul_kendallTauDist_blockSwapRanking_sub {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) :
    2 * ((kendallTauDist (blockSwapRanking r) 1 : ℝ) - (kendallTauDist r 1 : ℝ)) =
      (∑ j ∈ adversariesAbove r, ((m : ℝ) - 2 * (j.1 : ℝ))) -
        (∑ j ∈ Finset.univ \ adversariesAbove r, ((m : ℝ) - 2 * (j.1 : ℝ))) := by
  set X : Finset (Fin (m - 1)) := adversariesAbove r
  rw [kendallTauDist_one_eq_sum (blockSwapRanking r), kendallTauDist_one_eq_sum r]
  have hdiff : ((kendallTauDist (blockSwapRanking r) 1 : ℝ) - (kendallTauDist r 1 : ℝ)) =
      (∑ j : Fin (m - 1), ∑ l : Fin (m - 1),
        if j < l then ((if j ∈ X then (1 : ℝ) else 0) - (if l ∈ X then 1 else 0)) else 0) +
      ∑ j : Fin (m - 1), (2 * (if j ∈ X then (1 : ℝ) else 0) - 1) := by
    rw [kendallTauDist_one_eq_sum (blockSwapRanking r), kendallTauDist_one_eq_sum r,
      add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hjl : j < l
      · simp only [hjl, ↓reduceIte]; exact ite_blockSwapRanking_adv_sub r j l
      · simp [hjl]
    · exact Finset.sum_congr rfl fun j _ ↦ ite_blockSwapRanking_target_sub r j
  rw [← kendallTauDist_one_eq_sum (blockSwapRanking r), ← kendallTauDist_one_eq_sum r, hdiff]
  have hlt_l : ∀ l : Fin (m - 1), (∑ j : Fin (m - 1), if j < l then (1 : ℝ) else 0) = l.1 := by
    intro l
    have hf : Finset.univ.filter (fun j : Fin (m - 1) ↦ j < l) = Finset.Iio l := by ext; simp
    rw [← Finset.sum_filter, hf, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]
  have hlt_r : ∀ j : Fin (m - 1),
      (∑ l : Fin (m - 1), if j < l then (1 : ℝ) else 0) = ((m - 1 : ℕ) : ℝ) - 1 - j.1 := fun j ↦ by
    have htri : (∑ l : Fin (m - 1), if j < l then (1 : ℝ) else 0) +
        (∑ l : Fin (m - 1), if l < j then (1 : ℝ) else 0) +
        (∑ l : Fin (m - 1), if j = l then (1 : ℝ) else 0) = ((m - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h1 : (∑ l : Fin (m - 1), ((if j < l then (1 : ℝ) else 0) + (if l < j then 1 else 0) +
          (if j = l then 1 else 0))) = ∑ _l : Fin (m - 1), (1 : ℝ) := Finset.sum_congr rfl fun l _ ↦
        by
          rcases lt_trichotomy j l with h | rfl | h
          · simp [h, lt_asymm h, h.ne]
          · simp
          · simp [h, lt_asymm h, h.ne']
      rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have heq : (∑ l : Fin (m - 1), if j = l then (1 : ℝ) else 0) = 1 := by simp
    rw [hlt_l j, heq] at htri; linarith
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one]
  have hpair_X : (∑ j : Fin (m - 1), ∑ l : Fin (m - 1),
      if j < l then ((if j ∈ X then (1 : ℝ) else 0) - (if l ∈ X then 1 else 0)) else 0) =
      ∑ j ∈ X, ((m : ℝ) - 2 - 2 * (j.1 : ℝ)) := by
    have hite : ∀ j l : Fin (m - 1),
        (if j < l then ((if j ∈ X then (1 : ℝ) else 0) - (if l ∈ X then 1 else 0)) else 0) =
          (if j ∈ X then 1 else 0) * (if j < l then 1 else 0) -
            (if l ∈ X then 1 else 0) * (if j < l then 1 else 0) := fun j l ↦ by split_ifs <;> ring
    simp_rw [hite, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j l ↦ (if l ∈ X then (1 : ℝ) else 0) * (if j < l then 1 else 0))]
    simp_rw [← Finset.mul_sum, hlt_r, hlt_l]
    rw [← Finset.sum_sub_distrib]
    have hsub : ∀ j : Fin (m - 1),
        (if j ∈ X then (1 : ℝ) else 0) * (((m - 1 : ℕ) : ℝ) - 1 - j.1) -
          (if j ∈ X then (1 : ℝ) else 0) * j.1 =
        if j ∈ X then ((m : ℝ) - 2 - 2 * (j.1 : ℝ)) else 0 := fun j ↦ by
      rw [hm_cast]; split_ifs <;> ring
    simp_rw [hsub]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have htot0 : (∑ j : Fin (m - 1), (((m - 1 : ℕ) : ℝ) - 1 - 2 * (j.1 : ℝ))) = 0 := by
    have hc := Finset.sum_comm (s := (Finset.univ : Finset (Fin (m - 1))))
      (t := Finset.univ) (f := fun j l ↦ if j < l then (1 : ℝ) else 0)
    simp_rw [hlt_r, hlt_l] at hc
    have hs : (∑ j : Fin (m - 1), (((m - 1 : ℕ) : ℝ) - 1 - 2 * (j.1 : ℝ))) =
        (∑ j : Fin (m - 1), (((m - 1 : ℕ) : ℝ) - 1 - j.1)) - ∑ j : Fin (m - 1), (j.1 : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hcompl : Finset.univ \ X = Xᶜ := (Finset.compl_eq_univ_sdiff X).symm
  have hpart : (∑ j ∈ X, ((m : ℝ) - 2 - 2 * (j.1 : ℝ))) +
      (∑ j ∈ Finset.univ \ X, ((m : ℝ) - 2 - 2 * (j.1 : ℝ))) = 0 := by
    rw [hcompl, Finset.sum_add_sum_compl, ← htot0]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hm_cast]; ring
  have htgt_X : (∑ j : Fin (m - 1), (2 * (if j ∈ X then (1 : ℝ) else 0) - 1)) =
      (∑ _j ∈ X, (1 : ℝ)) - ∑ _j ∈ Finset.univ \ X, (1 : ℝ) := by
    rw [← Finset.sum_add_sum_compl X (fun j ↦ 2 * (if j ∈ X then (1 : ℝ) else 0) - 1), ← hcompl]
    have h1 : (∑ j ∈ X, (2 * (if j ∈ X then (1 : ℝ) else 0) - 1)) = ∑ _j ∈ X, 1 :=
      Finset.sum_congr rfl fun j hj ↦ by simp only [hj, ↓reduceIte]; norm_num
    have h2 : (∑ j ∈ Finset.univ \ X, (2 * (if j ∈ X then (1 : ℝ) else 0) - 1)) =
        -∑ _j ∈ Finset.univ \ X, (1 : ℝ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [(Finset.mem_sdiff.mp hj).2, ↓reduceIte]; norm_num
    linarith
  have hsplit_S : ∀ S : Finset (Fin (m - 1)), (∑ j ∈ S, ((m : ℝ) - 2 * (j.1 : ℝ))) =
      (∑ j ∈ S, ((m : ℝ) - 2 - 2 * (j.1 : ℝ))) + 2 * ∑ _j ∈ S, (1 : ℝ) := fun S ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpair_X, htgt_X, hsplit_S X, hsplit_S (Finset.univ \ X)]; linarith

/-- Ranking-level equilibrium identity for $\mathcal{M}_{m\text{ last}}$: every ranking $r$
balances in tilted probability with `blockSwapRanking r`. -/
theorem mallowsLastCulture_prob_mul_exp_logSaddle_blockSwapRanking
    (m : ℕ) [NeZero m] (ρ : ℝ) (r : Equiv.Perm (Fin m)) :
    (mallowsLastCulture m ρ).prob r *
        Real.exp (∑ j ∈ adversariesAbove r, mallowsLastLogSaddle m ρ j) =
      (mallowsLastCulture m ρ).prob (blockSwapRanking r) *
        Real.exp (∑ j ∈ Finset.univ \ adversariesAbove r, mallowsLastLogSaddle m ρ j) := by
  simp only [mallowsLastCulture_def, mallowsCulture_prob, mul_assoc, ← Real.exp_add]
  congr 2
  have hsum : ∀ S : Finset (Fin (m - 1)), (∑ j ∈ S, mallowsLastLogSaddle m ρ j) =
      -(ρ / 2) * ∑ j ∈ S, ((m : ℝ) - 2 * (j.1 : ℝ)) := fun S ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mallowsLastLogSaddle_apply]; ring
  rw [hsum, hsum]
  have hmul := congr_arg (fun x : ℝ ↦ (ρ / 2) * x) (two_mul_kendallTauDist_blockSwapRanking_sub r)
  linarith

/-- Subset-complement equilibrium law for $\mathcal{M}_{m\text{ last}}$ at
`mallowsLastLogSaddle`. -/
theorem mallowsLastCulture_subsetProb_mul_exp_logSaddle_eq
    (m : ℕ) [NeZero m] (ρ : ℝ) (X : Finset (Fin (m - 1))) :
    (mallowsLastCulture m ρ).subsetProb X *
        Real.exp (∑ j ∈ X, mallowsLastLogSaddle m ρ j) =
      (mallowsLastCulture m ρ).subsetProb (Finset.univ \ X) *
        Real.exp (∑ j ∈ Finset.univ \ X, mallowsLastLogSaddle m ρ j) := by
  simp only [subsetProb_def, Finset.sum_mul]
  refine Finset.sum_bij (fun r _ ↦ blockSwapRanking r) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, by rw [adversariesAbove_blockSwapRanking, hr.2]⟩
  · intro r₁ _ r₂ _ h; simpa using congr_arg blockSwapRanking h
  · intro r hr; rw [Finset.mem_filter] at hr
    refine ⟨blockSwapRanking r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      blockSwapRanking_involutive r⟩
    rw [adversariesAbove_blockSwapRanking, hr.2]; ext j; simp
  · intro r hr; rw [Finset.mem_filter] at hr
    have h := mallowsLastCulture_prob_mul_exp_logSaddle_blockSwapRanking m ρ r
    rwa [hr.2] at h

/-- Under $\mathcal{M}_{m\text{ last}}$, the cumulant gradient at `mallowsLastLogSaddle m ρ`
equals `condorcetThreshold m`. -/
theorem mallowsLastCulture_cumulantGrad_logSaddle (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsLastCulture m ρ).cumulantGrad (mallowsLastLogSaddle m ρ) = condorcetThreshold m :=
  cumulantGrad_eq_condorcetThreshold_of_subsetProb_mul_exp_eq_compl (mallowsLastCulture m ρ)
    (mallowsLastLogSaddle m ρ) (mallowsLastCulture_subsetProb_mul_exp_logSaddle_eq m ρ)

/-- Under $\mathcal{M}_{m\text{ last}}$, `mallowsLastLogSaddle m ρ` satisfies `IsLogSaddlePoint`
for `condorcetThreshold m`. -/
theorem mallowsLastCulture_isLogSaddlePoint (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsLastCulture m ρ).IsLogSaddlePoint (condorcetThreshold m)
      (mallowsLastLogSaddle m ρ) := by
  rw [isLogSaddlePoint_iff, complementThreshold_condorcetThreshold]
  exact mallowsLastCulture_cumulantGrad_logSaddle m ρ

/-- Under $\mathcal{M}_{m\text{ last}}$, the Condorcet log saddle point equals
`mallowsLastLogSaddle m ρ`. -/
@[simp]
theorem mallowsLastCulture_logSaddlePoint (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsLastCulture m ρ).logSaddlePoint (condorcetThreshold m) = mallowsLastLogSaddle m ρ :=
  ((mallowsLastCulture m ρ).eq_logSaddlePoint_of_isLogSaddlePoint
    (mallowsLastCulture_isLogSaddlePoint m ρ)).symm

/-- Under $\mathcal{M}_{m\text{ last}}$, the Condorcet multiplicative saddle point equals
`mallowsLastSaddle m ρ`. -/
@[simp]
theorem mallowsLastCulture_saddlePoint (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsLastCulture m ρ).saddlePoint (condorcetThreshold m) = mallowsLastSaddle m ρ := by
  rw [saddlePoint_def, mallowsLastCulture_logSaddlePoint, mallowsLastSaddle_def]

/-- Left multiplication by `Fin.revPerm` preserves Kendall-tau distance:
$d(\mathrm{revPerm} \cdot r, \mathrm{revPerm}) = d(r, 1)$. -/
theorem kendallTauDist_revPerm_mul_revPerm {m : ℕ} (r : Equiv.Perm (Fin m)) :
    kendallTauDist (Fin.revPerm * r) Fin.revPerm = kendallTauDist r 1 := by
  simp only [kendallTauDist_def]; congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_congr_right_iff]
  intro hp
  change (Fin.rev (r p.1) < Fin.rev (r p.2) ↔ Fin.rev p.2 < Fin.rev p.1) ↔
    (r p.1 < r p.2 ↔ p.2 < p.1)
  rw [Fin.rev_lt_rev, Fin.rev_lt_rev]
  rcases lt_or_gt_of_ne (fun h ↦ hp.ne (r.injective h)) with hlt | hgt
  · simp [hp, lt_asymm hp, hlt, lt_asymm hlt]
  · simp [hp, lt_asymm hp, hgt, lt_asymm hgt]

/-- The Mallows normalization constants for reference rankings `Fin.revPerm` and `1` coincide. -/
theorem mallowsNormConst_revPerm_eq_one (m : ℕ) (ρ : ℝ) :
    mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin m)) ρ =
      mallowsNormConst (1 : Equiv.Perm (Fin m)) ρ := by
  simp only [mallowsNormConst_def]; congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft Fin.revPerm)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change Real.exp (-ρ * (kendallTauDist (Fin.revPerm * r) Fin.revPerm : ℝ)) = _
  rw [kendallTauDist_revPerm_mul_revPerm]

/-- Left multiplication by `Fin.revPerm` complements `adversariesAbove`. -/
theorem adversariesAbove_revPerm_mul {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    adversariesAbove (Fin.revPerm * r) = Finset.univ \ adversariesAbove r := by
  ext j; rw [Finset.mem_sdiff, mem_adversariesAbove_iff, mem_adversariesAbove_iff,
    prefersAdversary_revPerm_mul_iff]; simp

/-- Under $\mathcal{M}_{m\text{ first}}$, $p_X$ equals $p_{\mathcal{A} \setminus X}$ under
$\mathcal{M}_{m\text{ last}}$. -/
theorem mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl
    (m : ℕ) [NeZero m] (ρ : ℝ) (X : Finset (Fin (m - 1))) :
    (mallowsFirstCulture m ρ).subsetProb X =
      (mallowsLastCulture m ρ).subsetProb (Finset.univ \ X) := by
  simp only [subsetProb_def, mallowsFirstCulture_def, mallowsLastCulture_def,
    mallowsCulture_prob, mallowsNormConst_revPerm_eq_one]
  refine Finset.sum_bij (fun r _ ↦ Fin.revPerm * r) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_
  · intro r hr; rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, by rw [adversariesAbove_revPerm_mul, hr.2]⟩
  · intro r hr; rw [Finset.mem_filter] at hr
    refine ⟨Fin.revPerm * r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by ext c; simp [Equiv.Perm.coe_mul]⟩
    rw [adversariesAbove_revPerm_mul, hr.2]; ext j; simp
  · intro r _
    have hinv : Fin.revPerm * (Fin.revPerm * r) = r := by ext c; simp [Equiv.Perm.coe_mul]
    have hdist := kendallTauDist_revPerm_mul_revPerm (Fin.revPerm * r)
    rw [hinv] at hdist; rw [hdist]

/-- Subset-complement equilibrium law for $\mathcal{M}_{m\text{ first}}$ at
`mallowsFirstLogSaddle`. -/
theorem mallowsFirstCulture_subsetProb_mul_exp_logSaddle_eq
    (m : ℕ) [NeZero m] (ρ : ℝ) (X : Finset (Fin (m - 1))) :
    (mallowsFirstCulture m ρ).subsetProb X *
        Real.exp (∑ j ∈ X, mallowsFirstLogSaddle m ρ j) =
      (mallowsFirstCulture m ρ).subsetProb (Finset.univ \ X) *
        Real.exp (∑ j ∈ Finset.univ \ X, mallowsFirstLogSaddle m ρ j) := by
  rw [mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl,
    mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl]
  have hcompl : Finset.univ \ (Finset.univ \ X) = X := by ext j; simp
  have hneg : ∀ Y : Finset (Fin (m - 1)),
      (∑ j ∈ Y, mallowsFirstLogSaddle m ρ j) = -∑ j ∈ Y, mallowsLastLogSaddle m ρ j := fun Y ↦ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [mallowsFirstLogSaddle_apply, mallowsLastLogSaddle_apply]; ring
  rw [hcompl, hneg X, hneg (Finset.univ \ X), Real.exp_neg, Real.exp_neg]
  have heq := mallowsLastCulture_subsetProb_mul_exp_logSaddle_eq m ρ X
  have he1 : Real.exp (∑ j ∈ X, mallowsLastLogSaddle m ρ j) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (∑ j ∈ Finset.univ \ X, mallowsLastLogSaddle m ρ j) ≠ 0 :=
    (Real.exp_pos _).ne'
  field_simp [he1, he2]; linarith

/-- Under $\mathcal{M}_{m\text{ first}}$, the cumulant gradient at `mallowsFirstLogSaddle m ρ`
equals `condorcetThreshold m`. -/
theorem mallowsFirstCulture_cumulantGrad_logSaddle (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsFirstCulture m ρ).cumulantGrad (mallowsFirstLogSaddle m ρ) = condorcetThreshold m :=
  cumulantGrad_eq_condorcetThreshold_of_subsetProb_mul_exp_eq_compl (mallowsFirstCulture m ρ)
    (mallowsFirstLogSaddle m ρ) (mallowsFirstCulture_subsetProb_mul_exp_logSaddle_eq m ρ)

/-- Under $\mathcal{M}_{m\text{ first}}$, `mallowsFirstLogSaddle m ρ` satisfies `IsLogSaddlePoint`
for `condorcetThreshold m`. -/
theorem mallowsFirstCulture_isLogSaddlePoint (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsFirstCulture m ρ).IsLogSaddlePoint (condorcetThreshold m)
      (mallowsFirstLogSaddle m ρ) := by
  rw [isLogSaddlePoint_iff, complementThreshold_condorcetThreshold]
  exact mallowsFirstCulture_cumulantGrad_logSaddle m ρ

/-- Under $\mathcal{M}_{m\text{ first}}$, the Condorcet log saddle point equals
`mallowsFirstLogSaddle m ρ`. -/
@[simp]
theorem mallowsFirstCulture_logSaddlePoint (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsFirstCulture m ρ).logSaddlePoint (condorcetThreshold m) = mallowsFirstLogSaddle m ρ :=
  ((mallowsFirstCulture m ρ).eq_logSaddlePoint_of_isLogSaddlePoint
    (mallowsFirstCulture_isLogSaddlePoint m ρ)).symm

/-- Under $\mathcal{M}_{m\text{ first}}$, the Condorcet multiplicative saddle point equals
`mallowsFirstSaddle m ρ`. -/
@[simp]
theorem mallowsFirstCulture_saddlePoint (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsFirstCulture m ρ).saddlePoint (condorcetThreshold m) = mallowsFirstSaddle m ρ := by
  rw [saddlePoint_def, mallowsFirstCulture_logSaddlePoint, mallowsFirstSaddle_def]

/-- The transformed characteristic polynomial $P_{\mathcal{A}}^{\emptyset}$ of
$\mathcal{M}_{m\text{ first}}$ equals the characteristic polynomial $P$ of
$\mathcal{M}_{m\text{ last}}$. -/
theorem mallowsFirstCulture_transformedCharPoly_empty_univ (m : ℕ) [NeZero m] (ρ : ℝ) :
    (mallowsFirstCulture m ρ).transformedCharPoly ∅ Finset.univ =
      (mallowsLastCulture m ρ).charPoly := by
  rw [transformedCharPoly_def, charPoly_def]
  let e : Finset (Fin (m - 1)) ≃ Finset (Fin (m - 1)) :=
    { toFun := fun S ↦ Finset.univ \ S, invFun := fun S ↦ Finset.univ \ S
      left_inv := fun S ↦ by ext j; simp
      right_inv := fun S ↦ by ext j; simp }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  dsimp [e]; rw [mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl]
  have hcompl : Finset.univ \ (Finset.univ \ S) = S := by ext j; simp
  have hexp : transformedExponents ∅ Finset.univ (Finset.univ \ S) = indicatorExponents S := by
    ext j; simp
  rw [hcompl, hexp]

/-! ### 2. Explicit $\mathcal{M}_{3\text{ last}}$ and $\mathcal{M}_{4\text{ last}}$ Constants and
Section 6.2 Partition Formula Disproof -/

private def invCount {m : ℕ} (r : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ r p.2 < r p.1).card

private theorem kendallTauDist_one_eq_invCount {m : ℕ} (r : Equiv.Perm (Fin m)) :
    kendallTauDist r 1 = invCount r := by
  rw [kendallTauDist_def, invCount]; congr 1; ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_congr_right_iff]
  intro hab
  simp only [Equiv.Perm.one_apply, not_lt.mpr hab.le, iff_false, not_lt]
  exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun h ↦ hab.ne (r.injective h.symm)), le_of_lt⟩

private def advAbove {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun j : Fin (m - 1) ↦
    r ⟨j.1, by omega⟩ < r ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩

private theorem adversariesAbove_eq_advAbove {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    adversariesAbove r = advAbove r := by
  ext j; simp [adversariesAbove_def, advAbove, adversaryCand_def, targetCand_def]

private theorem forall_fin_three {P : Fin 3 → Prop} : (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ ⟨j, hj⟩
  interval_cases j
  · exact (Fin.ext rfl : (⟨0, hj⟩ : Fin 3) = 0) ▸ h0
  · exact (Fin.ext rfl : (⟨1, hj⟩ : Fin 3) = 1) ▸ h1
  · exact (Fin.ext rfl : (⟨2, hj⟩ : Fin 3) = 2) ▸ h2

private theorem sum_filter_eq_sum_range {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (w : α → ℕ) (K : ℕ)
    (hw : ∀ a : α, P a → w a < K) (g : ℕ → ℝ) :
    (∑ a ∈ Finset.univ.filter P, g (w a)) =
      ∑ d ∈ Finset.range K, ((Finset.univ.filter fun a : α ↦ P a ∧ w a = d).card : ℝ) * g d := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_range.mpr
    (hw a (Finset.mem_filter.mp ha).2))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.filter_filter]
  have hc : (∑ a ∈ Finset.univ.filter (fun a ↦ P a ∧ w a = d), g (w a)) =
      ∑ _a ∈ Finset.univ.filter (fun a ↦ P a ∧ w a = d), g d :=
    Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2.2]
  rw [hc, Finset.sum_const, nsmul_eq_mul]

/-- First coordinate of `mallowsLastLogSaddle 3 ρ`. -/
theorem mallowsLastLogSaddle_three_zero (ρ : ℝ) : mallowsLastLogSaddle 3 ρ 0 = -3 * ρ / 2 := by
  simp only [mallowsLastLogSaddle_apply, Fin.val_zero]; ring

/-- Second coordinate of `mallowsLastLogSaddle 3 ρ`. -/
theorem mallowsLastLogSaddle_three_one (ρ : ℝ) : mallowsLastLogSaddle 3 ρ 1 = -ρ / 2 := by
  simp only [mallowsLastLogSaddle_apply, Fin.val_one]; ring

/-- For $\rho > 0$, both coordinates of `mallowsLastLogSaddle 3 ρ` are subcritical. -/
theorem subcriticalSet_mallowsLastLogSaddle_three {ρ : ℝ} (hρ : 0 < ρ) :
    subcriticalSet (mallowsLastLogSaddle 3 ρ) = Finset.univ := by
  ext j; simp only [mem_subcriticalSet_iff, Finset.mem_univ, iff_true, Real.exp_lt_one_iff]
  revert j; rw [Fin.forall_fin_two]; constructor
  · rw [mallowsLastLogSaddle_three_zero]; linarith
  · rw [mallowsLastLogSaddle_three_one]; linarith

/-- For $\rho > 0$, `mallowsLastLogSaddle 3 ρ` has no critical coordinates. -/
theorem criticalSet_mallowsLastLogSaddle_three {ρ : ℝ} (hρ : 0 < ρ) :
    criticalSet (mallowsLastLogSaddle 3 ρ) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    Finset.disjoint_left.mp (disjoint_subcriticalSet_criticalSet _)
      (by rw [subcriticalSet_mallowsLastLogSaddle_three hρ]; exact Finset.mem_univ j) hj

private theorem invCount_three_lt_four : ∀ r : Equiv.Perm (Fin 3), invCount r < 4 := by decide

/-- Explicit normalization constant $\gamma = ((1 + e^{-\rho})(1 + e^{-\rho} + e^{-2\rho}))^{-1}$
for $\mathcal{M}_{3\text{ last}}$. -/
theorem mallowsNormConst_three_eq (ρ : ℝ) :
    mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ =
      ((1 + Real.exp (-ρ)) * (1 + Real.exp (-ρ) + Real.exp (-2 * ρ)))⁻¹ := by
  rw [mallowsNormConst_def]; congr 1
  simp_rw [kendallTauDist_one_eq_invCount]
  have hf : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = Finset.univ.filter fun _ ↦ True := by simp
  rw [hf, sum_filter_eq_sum_range (fun _ : Equiv.Perm (Fin 3) ↦ True)
    invCount 4 (fun r _ ↦ invCount_three_lt_four r) (fun d ↦ Real.exp (-ρ * (d : ℝ)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, true_and]
  rw [show (Finset.univ.filter fun r : Equiv.Perm (Fin 3) ↦ invCount r = 0).card = 1 by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 3) ↦ invCount r = 1).card = 2 by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 3) ↦ invCount r = 2).card = 2 by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 3) ↦ invCount r = 3).card = 1 by decide]
  push_cast
  have he2 : Real.exp (-ρ * 2) = Real.exp (-ρ) * Real.exp (-ρ) := by rw [← Real.exp_add]; ring_nf
  have he2' : Real.exp (-2 * ρ) = Real.exp (-ρ) * Real.exp (-ρ) := by rw [← Real.exp_add]; ring_nf
  have he3 : Real.exp (-ρ * 3) = Real.exp (-ρ) * Real.exp (-ρ) * Real.exp (-ρ) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  simp only [mul_zero, Real.exp_zero, mul_one, he2, he2', he3]; ring

private def countSubDistThree (X : Finset (Fin 2)) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Equiv.Perm (Fin 3) ↦ advAbove r = X ∧ invCount r = d).card

/-- Closed-form expressions for the four subset probabilities $p_{\emptyset}, p_{\{0\}}, p_{\{1\}},
p_{\{0,1\}}$ in $\mathcal{M}_{3\text{ last}}$. -/
theorem mallowsLastCulture_three_subsetProb (ρ : ℝ) :
    (mallowsLastCulture 3 ρ).subsetProb ∅ =
        mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ * (Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) ∧
      (mallowsLastCulture 3 ρ).subsetProb {0} =
        mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ * Real.exp (-ρ) ∧
      (mallowsLastCulture 3 ρ).subsetProb {1} =
        mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ * Real.exp (-2 * ρ) ∧
      (mallowsLastCulture 3 ρ).subsetProb {0, 1} =
        mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ * (1 + Real.exp (-ρ)) := by
  have heval : ∀ X : Finset (Fin 2), (mallowsLastCulture 3 ρ).subsetProb X =
      mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ * ∑ d ∈ Finset.range 4,
        (countSubDistThree X d : ℝ) * Real.exp (-ρ * (d : ℝ)) := fun X ↦ by
    rw [subsetProb_def]; simp only [mallowsLastCulture_def, mallowsCulture_prob, ← Finset.mul_sum,
      adversariesAbove_eq_advAbove, kendallTauDist_one_eq_invCount]
    congr 1; dsimp only [countSubDistThree]
    exact sum_filter_eq_sum_range (fun r : Equiv.Perm (Fin 3) ↦ advAbove r = X)
      invCount 4 (fun r _ ↦ invCount_three_lt_four r) (fun d ↦ Real.exp (-ρ * (d : ℝ)))
  have he2 : Real.exp (-ρ * 2) = Real.exp (-2 * ρ) := by ring_nf
  have he3 : Real.exp (-ρ * 3) = Real.exp (-3 * ρ) := by ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval ∅]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show countSubDistThree ∅ 0 = 0 by decide, show countSubDistThree ∅ 1 = 0 by decide,
      show countSubDistThree ∅ 2 = 1 by decide, show countSubDistThree ∅ 3 = 1 by decide]
    push_cast; rw [he2, he3]; ring
  · rw [heval {0}]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show countSubDistThree {0} 0 = 0 by decide, show countSubDistThree {0} 1 = 1 by decide,
      show countSubDistThree {0} 2 = 0 by decide, show countSubDistThree {0} 3 = 0 by decide]
    push_cast; simp only [mul_one]; ring
  · rw [heval {1}]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show countSubDistThree {1} 0 = 0 by decide, show countSubDistThree {1} 1 = 0 by decide,
      show countSubDistThree {1} 2 = 1 by decide, show countSubDistThree {1} 3 = 0 by decide]
    push_cast; rw [he2]; ring
  · rw [heval {0, 1}]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show countSubDistThree {0, 1} 0 = 1 by decide,
      show countSubDistThree {0, 1} 1 = 1 by decide,
      show countSubDistThree {0, 1} 2 = 0 by decide,
      show countSubDistThree {0, 1} 3 = 0 by decide]
    push_cast; simp only [mul_zero, mul_one, Real.exp_zero]; ring

private theorem sum_finset_fin_two (f : Finset (Fin 2) → ℝ) :
    (∑ X : Finset (Fin 2), f X) = f ∅ + f {0} + f {1} + f {0, 1} := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- Closed-form evaluation of $P(\bm{\zeta})$ at $\bm{\zeta} = (e^{-3\rho/2}, e^{-\rho/2})$ in
$\mathcal{M}_{3\text{ last}}$. -/
theorem mallowsLastCulture_three_evalReal_saddle (ρ : ℝ) :
    (mallowsLastCulture 3 ρ).charSeries.evalReal (mallowsLastSaddle 3 ρ) =
      2 * Real.exp (-2 * ρ) * (1 + Real.exp (-ρ / 2) + Real.exp (-ρ)) /
        ((1 + Real.exp (-ρ)) * (1 + Real.exp (-ρ) + Real.exp (-2 * ρ))) := by
  rw [mallowsLastSaddle_def, evalReal_charSeries_expVec_eq_sum_subset, sum_finset_fin_two]
  rcases mallowsLastCulture_three_subsetProb ρ with ⟨hp0, hp1, hp2, hp12⟩
  rw [hp0, hp1, hp2, hp12, Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), Finset.sum_singleton,
    mallowsLastLogSaddle_three_zero, mallowsLastLogSaddle_three_one, mallowsNormConst_three_eq]
  set u : ℝ := Real.exp (-ρ / 2)
  have hu2 : Real.exp (-ρ) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu3 : Real.exp (-3 * ρ / 2) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu4 : Real.exp (-2 * ρ) = u ^ 4 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu4' : Real.exp (-3 * ρ / 2 + -ρ / 2) = u ^ 4 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu6 : Real.exp (-3 * ρ) = u ^ 6 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_zero, hu4', hu2, hu3, hu4, hu6, div_eq_mul_inv]; ring

/-- Closed-form determinant of $\mathcal{H}_K(\bm{\tau})$ at $\bm{\tau} = (-3\rho/2, -\rho/2)$ in
$\mathcal{M}_{3\text{ last}}$:
$\det(\mathcal{H}_K(\bm{\tau})) = \frac{1}{4}\frac{e^{-\rho/2}(1 + e^{-\rho})}{(1 + e^{-\rho/2} +
e^{-\rho})^2}$. -/
theorem mallowsLastCulture_three_det_cumulantHessian (ρ : ℝ) :
    ((mallowsLastCulture 3 ρ).cumulantHessian (mallowsLastLogSaddle 3 ρ)).det =
      (1 / 4 : ℝ) *
        (Real.exp (-ρ / 2) * (1 + Real.exp (-ρ)) /
          (1 + Real.exp (-ρ / 2) + Real.exp (-ρ)) ^ 2) := by
  set C := mallowsLastCulture 3 ρ; set τ := mallowsLastLogSaddle 3 ρ; set H := C.cumulantHessian τ
  rw [Matrix.det_fin_two]
  have hentry : ∀ j k : Fin 2, H j k = ∑ X : Finset (Fin 2),
      (C.subsetProb X * Real.exp (∑ i ∈ X, τ i) / C.charSeries.evalReal (Real.expVec τ)) *
        (((indicatorExponents X j : ℝ) - 1 / 2) * ((indicatorExponents X k : ℝ) - 1 / 2)) := by
    intro j k; dsimp [H]
    rw [Culture.cumulantHessian_apply, MvPowerSeries.cumulantHessian_apply,
      ← Culture.cumulantGrad_apply, ← Culture.cumulantGrad_apply,
      mallowsLastCulture_cumulantGrad_logSaddle]
    simp only [condorcetThreshold_apply, mul_assoc]
    exact C.tsum_boltzmannProb_charSeries_mul_eq_sum_subset τ _
  have hsq : ∀ (X : Finset (Fin 2)) (j : Fin 2),
      ((indicatorExponents X j : ℝ) - 1 / 2) * ((indicatorExponents X j : ℝ) - 1 / 2) = 1 / 4 := by
    intro X j; rw [indicatorExponents_apply]; split_ifs <;> norm_num
  have hdiag : ∀ j : Fin 2, H j j = 1 / 4 := fun j ↦ by
    rw [hentry j j]
    simp_rw [hsq _ j, ← Finset.sum_mul, ← Finset.sum_div,
      ← C.evalReal_charSeries_expVec_eq_sum_subset,
      div_self (C.evalReal_expVec_charSeries_pos τ).ne', one_mul]
  rcases mallowsLastCulture_three_subsetProb ρ with ⟨hp0, hp1, hp2, hp12⟩
  set u : ℝ := Real.exp (-ρ / 2); set γ : ℝ := mallowsNormConst (1 : Equiv.Perm (Fin 3)) ρ
  have hu_pos : 0 < u := Real.exp_pos _; have hγ_pos : 0 < γ := mallowsNormConst_pos _ _
  have hS_pos : 0 < 1 + u + u ^ 2 := by positivity
  have hu1 : Real.exp (-ρ / 2) = u := rfl
  have hu2 : Real.exp (-ρ) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu3 : Real.exp (-3 * ρ / 2) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu4 : Real.exp (-2 * ρ) = u ^ 4 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu4' : Real.exp (-3 * ρ / 2 + -ρ / 2) = u ^ 4 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu6 : Real.exp (-3 * ρ) = u ^ 6 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hZ : C.charSeries.evalReal (Real.expVec τ) = 2 * γ * u ^ 4 * (1 + u + u ^ 2) := by
    rw [evalReal_charSeries_expVec_eq_sum_subset, sum_finset_fin_two]; dsimp [C, τ]
    rw [hp0, hp1, hp2, hp12, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_insert h01, Finset.sum_singleton, mallowsLastLogSaddle_three_zero,
      mallowsLastLogSaddle_three_one, Real.exp_zero, hu4', hu1, hu2, hu3, hu4, hu6]; ring
  have hH01 : H 0 1 = (1 / 4 : ℝ) * ((1 - u + u ^ 2) / (1 + u + u ^ 2)) := by
    rw [hentry 0 1, sum_finset_fin_two, hZ]; dsimp [C, τ]
    rw [hp0, hp1, hp2, hp12, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_insert h01, Finset.sum_singleton, mallowsLastLogSaddle_three_zero,
      mallowsLastLogSaddle_three_one, Real.exp_zero, hu4', hu1, hu2, hu3, hu4, hu6]
    simp only [indicatorExponents_apply, Finset.notMem_empty,
      (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))), h01,
      (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))),
      (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))),
      (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))),
      ↓reduceIte, Nat.cast_zero, Nat.cast_one]
    field_simp [hγ_pos.ne', hu_pos.ne', hS_pos.ne']; ring
  have hH10 : H 1 0 = H 0 1 := by
    simpa [H, Culture.cumulantHessian_def] using (isSymm_cumulantHessian C.charSeries τ).apply 0 1
  rw [hdiag 0, hdiag 1, hH10, hH01, hu2]; field_simp [hS_pos.ne']; ring

/-- First coordinate of `mallowsLastLogSaddle 4 ρ`. -/
theorem mallowsLastLogSaddle_four_zero (ρ : ℝ) : mallowsLastLogSaddle 4 ρ 0 = -2 * ρ := by
  simp only [mallowsLastLogSaddle_apply, Fin.val_zero]; ring

/-- Second coordinate of `mallowsLastLogSaddle 4 ρ`. -/
theorem mallowsLastLogSaddle_four_one (ρ : ℝ) : mallowsLastLogSaddle 4 ρ 1 = -ρ := by
  simp only [mallowsLastLogSaddle_apply, Fin.val_one]; ring

/-- Third coordinate of `mallowsLastLogSaddle 4 ρ`. -/
theorem mallowsLastLogSaddle_four_two (ρ : ℝ) : mallowsLastLogSaddle 4 ρ 2 = 0 := by
  simp only [mallowsLastLogSaddle_apply, Fin.val_two]; ring

/-- For $\rho > 0$, the subcritical coordinate set of `mallowsLastLogSaddle 4 ρ` is $\{0, 1\}$. -/
theorem subcriticalSet_mallowsLastLogSaddle_four {ρ : ℝ} (hρ : 0 < ρ) :
    subcriticalSet (mallowsLastLogSaddle 4 ρ) = {0, 1} := by
  ext j; simp only [mem_subcriticalSet_iff, Real.exp_lt_one_iff, Finset.mem_insert,
    Finset.mem_singleton]
  revert j; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩
  · rw [mallowsLastLogSaddle_four_zero]; simp only [true_or, iff_true]; linarith
  · rw [mallowsLastLogSaddle_four_one]
    simp only [(by decide : (1 : Fin 3) ≠ 0), false_or, iff_true]; linarith
  · rw [mallowsLastLogSaddle_four_two]
    simp [(by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]

/-- For $\rho > 0$, `subcriticalSet (mallowsLastLogSaddle 4 ρ)` has cardinality $2$. -/
theorem card_subcriticalSet_mallowsLastLogSaddle_four {ρ : ℝ} (hρ : 0 < ρ) :
    (subcriticalSet (mallowsLastLogSaddle 4 ρ)).card = 2 := by
  rw [subcriticalSet_mallowsLastLogSaddle_four hρ]; decide

/-- For $\rho > 0$, the critical coordinate set of `mallowsLastLogSaddle 4 ρ` is $\{2\}$. -/
theorem criticalSet_mallowsLastLogSaddle_four {ρ : ℝ} (hρ : 0 < ρ) :
    criticalSet (mallowsLastLogSaddle 4 ρ) = {2} := by
  ext j; simp only [mem_criticalSet_iff, Real.exp_eq_one_iff, Finset.mem_singleton]
  revert j; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩
  · rw [mallowsLastLogSaddle_four_zero]; simp [(by decide : (0 : Fin 3) ≠ 2), hρ.ne']
  · rw [mallowsLastLogSaddle_four_one]; simp [(by decide : (1 : Fin 3) ≠ 2), hρ.ne']
  · rw [mallowsLastLogSaddle_four_two]; simp

/-- For $\rho > 0$, `criticalSet (mallowsLastLogSaddle 4 ρ)` has cardinality $1$. -/
theorem card_criticalSet_mallowsLastLogSaddle_four {ρ : ℝ} (hρ : 0 < ρ) :
    (criticalSet (mallowsLastLogSaddle 4 ρ)).card = 1 := by
  rw [criticalSet_mallowsLastLogSaddle_four hρ]; decide

private def mallowsFourSaddleDeg (r : Equiv.Perm (Fin 4)) : ℕ :=
  invCount r + (if (0 : Fin 3) ∈ advAbove r then 2 else 0) +
    (if (1 : Fin 3) ∈ advAbove r then 1 else 0)

private theorem mallowsFourSaddleDeg_lt_seven :
    ∀ r : Equiv.Perm (Fin 4), mallowsFourSaddleDeg r < 7 := by decide

/-- Exact closed-form evaluation of $P(\bm{\zeta})$ at $\bm{\zeta} = (e^{-2\rho}, e^{-\rho}, 1)$
in $\mathcal{M}_{4\text{ last}}$:
$P(\bm{\zeta}) = 2 \gamma e^{-3\rho}(1 + e^{-\rho})(1 + 4e^{-\rho} + e^{-2\rho})$. -/
theorem mallowsLastCulture_four_evalReal_saddle (ρ : ℝ) :
    (mallowsLastCulture 4 ρ).charSeries.evalReal (mallowsLastSaddle 4 ρ) =
      2 * mallowsNormConst (1 : Equiv.Perm (Fin 4)) ρ * Real.exp (-3 * ρ) *
        (1 + Real.exp (-ρ)) * (1 + 4 * Real.exp (-ρ) + Real.exp (-2 * ρ)) := by
  rw [evalReal_charSeries_eq_sum_ranking]
  simp only [mallowsLastCulture_def, mallowsCulture_prob, mul_assoc, ← Finset.mul_sum]
  have hterm : ∀ r : Equiv.Perm (Fin 4),
      Real.exp (-ρ * (kendallTauDist r 1 : ℝ)) *
        ∏ j ∈ adversariesAbove r, mallowsLastSaddle 4 ρ j =
      Real.exp (-ρ * (mallowsFourSaddleDeg r : ℝ)) := fun r ↦ by
    rw [kendallTauDist_one_eq_invCount, adversariesAbove_eq_advAbove, mallowsLastSaddle_def,
      Real.expVec_def, ← Real.exp_sum, ← Real.exp_add]; congr 1
    have hsub : (∑ j ∈ advAbove r, mallowsLastLogSaddle 4 ρ j) =
        ∑ j : Fin 3, if j ∈ advAbove r then mallowsLastLogSaddle 4 ρ j else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsub, (by decide : (Finset.univ : Finset (Fin 3)) = {0, 1, 2}),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      mallowsLastLogSaddle_four_zero, mallowsLastLogSaddle_four_one, mallowsLastLogSaddle_four_two]
    dsimp [mallowsFourSaddleDeg]; push_cast; split_ifs <;> ring
  simp_rw [hterm]
  have hf : (Finset.univ : Finset (Equiv.Perm (Fin 4))) = Finset.univ.filter fun _ ↦ True := by simp
  rw [hf, sum_filter_eq_sum_range (fun _ : Equiv.Perm (Fin 4) ↦ True)
    mallowsFourSaddleDeg 7 (fun r _ ↦ mallowsFourSaddleDeg_lt_seven r)
    (fun d ↦ Real.exp (-ρ * (d : ℝ)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, true_and]
  rw [show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 0).card = 0
        by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 1).card = 0
        by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 2).card = 0
        by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 3).card = 2
        by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 4).card = 10
        by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 5).card = 10
        by decide,
    show (Finset.univ.filter fun r : Equiv.Perm (Fin 4) ↦ mallowsFourSaddleDeg r = 6).card = 2
        by decide]
  push_cast
  set q : ℝ := Real.exp (-ρ)
  have hq2 : Real.exp (-2 * ρ) = q ^ 2 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hq3 : Real.exp (-3 * ρ) = q ^ 3 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hq3' : Real.exp (-ρ * 3) = q ^ 3 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hq4' : Real.exp (-ρ * 4) = q ^ 4 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hq5' : Real.exp (-ρ * 5) = q ^ 5 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hq6' : Real.exp (-ρ * 6) = q ^ 6 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  rw [hq2, hq3, hq3', hq4', hq5', hq6']; ring

/-- For every $\rho \in \mathbb{R}$, $P(\bm{\zeta})$ in $\mathcal{M}_{4\text{ last}}$ differs from
$8 \gamma e^{-3\rho}(1 + e^{-\rho})(1/2 + e^{-\rho})^2$. -/
theorem mallowsLastCulture_four_prose_formula_ne (ρ : ℝ) :
    (mallowsLastCulture 4 ρ).charSeries.evalReal (mallowsLastSaddle 4 ρ) ≠
      8 * mallowsNormConst (1 : Equiv.Perm (Fin 4)) ρ * Real.exp (-3 * ρ) *
        (1 + Real.exp (-ρ)) * ((1 / 2 : ℝ) + Real.exp (-ρ)) ^ 2 := by
  rw [mallowsLastCulture_four_evalReal_saddle ρ]; intro heq
  set γ := mallowsNormConst (1 : Equiv.Perm (Fin 4)) ρ; set q := Real.exp (-ρ)
  have hγ : 0 < γ := mallowsNormConst_pos _ _; have hq : 0 < q := Real.exp_pos _
  have he3 : 0 < Real.exp (-3 * ρ) := Real.exp_pos _
  have hq2 : Real.exp (-2 * ρ) = q ^ 2 := by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  rw [hq2] at heq
  have hdiff : 8 * γ * Real.exp (-3 * ρ) * (1 + q) * ((1 / 2 : ℝ) + q) ^ 2 -
      2 * γ * Real.exp (-3 * ρ) * (1 + q) * (1 + 4 * q + q ^ 2) =
      6 * γ * Real.exp (-3 * ρ) * (1 + q) * q ^ 2 := by ring
  have hpos : 0 < 6 * γ * Real.exp (-3 * ρ) * (1 + q) * q ^ 2 := by positivity
  linarith

/-- Disproof of $P(\bm{\zeta}) = 8 \gamma e^{-3\rho}(1 + e^{-\rho})(1/2 + e^{-\rho})^2$ in the
strictly concentrated regime $\rho = \log 2 > 0$. -/
theorem mallowsLastCulture_four_prose_formula_ne_at_log_two :
    0 < Real.log 2 ∧
      (mallowsLastCulture 4 (Real.log 2)).charSeries.evalReal
          (mallowsLastSaddle 4 (Real.log 2)) ≠
        8 * mallowsNormConst (1 : Equiv.Perm (Fin 4)) (Real.log 2) *
          Real.exp (-3 * Real.log 2) * (1 + Real.exp (-Real.log 2)) *
          ((1 / 2 : ℝ) + Real.exp (-Real.log 2)) ^ 2 :=
  ⟨Real.log_pos (by norm_num), mallowsLastCulture_four_prose_formula_ne (Real.log 2)⟩

@[simp]
theorem mallowsNormConst_four_zero :
    mallowsNormConst (1 : Equiv.Perm (Fin 4)) 0 = (1 / 24 : ℝ) := by
  rw [mallowsNormConst_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num

/-- Disproof of $P(\bm{\zeta}) = 8 \gamma e^{-3\rho}(1 + e^{-\rho})(1/2 + e^{-\rho})^2$ at
$\rho = 0$. -/
theorem mallowsLastCulture_four_prose_formula_ne_at_zero :
    (mallowsLastCulture 4 0).charSeries.evalReal (mallowsLastSaddle 4 0) ≠
      8 * mallowsNormConst (1 : Equiv.Perm (Fin 4)) 0 * Real.exp (-3 * (0 : ℝ)) *
        (1 + Real.exp (-(0 : ℝ))) * ((1 / 2 : ℝ) + Real.exp (-(0 : ℝ))) ^ 2 :=
  mallowsLastCulture_four_prose_formula_ne 0

/-! ### 3. $\mathcal{M}_{3\text{ first}}$: Inclusion-Exclusion, Univariate Transformed Polynomials,
Subcritical Saddle Points, and Base Dominance -/

/-- First coordinate of `mallowsFirstLogSaddle 3 ρ`. -/
theorem mallowsFirstLogSaddle_three_zero (ρ : ℝ) : mallowsFirstLogSaddle 3 ρ 0 = 3 * ρ / 2 := by
  simp only [mallowsFirstLogSaddle_apply, Fin.val_zero]; ring

/-- Second coordinate of `mallowsFirstLogSaddle 3 ρ`. -/
theorem mallowsFirstLogSaddle_three_one (ρ : ℝ) : mallowsFirstLogSaddle 3 ρ 1 = ρ / 2 := by
  simp only [mallowsFirstLogSaddle_apply, Fin.val_one]; ring

/-- For $\rho > 0$, both coordinates of `mallowsFirstLogSaddle 3 ρ` are supercritical. -/
theorem supercriticalSet_mallowsFirstLogSaddle_three {ρ : ℝ} (hρ : 0 < ρ) :
    supercriticalSet (mallowsFirstLogSaddle 3 ρ) = Finset.univ := by
  ext j; simp only [mem_supercriticalSet_iff, Finset.mem_univ, iff_true, Real.one_lt_exp_iff]
  revert j; rw [Fin.forall_fin_two]; constructor
  · rw [mallowsFirstLogSaddle_three_zero]; linarith
  · rw [mallowsFirstLogSaddle_three_one]; linarith

@[simp]
theorem Culture.mixedOutcomeProb_empty_empty {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) : C.mixedOutcomeProb α n ∅ ∅ = 1 := by
  rw [mixedOutcomeProb_def]
  have hf : Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
      (∀ j ∈ (∅ : Finset (Fin (m - 1))), winsAgainst α π j) ∧
        (∀ j ∈ (∅ : Finset (Fin (m - 1))), losesOrTiesAgainst α π j)) = Finset.univ := by
    ext π; simp
  rw [hf, C.sum_profileProb_eq_one]

/-- Every mixed-outcome probability `C.mixedOutcomeProb α n X Y` is non-negative. -/
theorem Culture.mixedOutcomeProb_nonneg {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) (X Y : Finset (Fin (m - 1))) :
    0 ≤ C.mixedOutcomeProb α n X Y := by
  rw [mixedOutcomeProb_def]; exact Finset.sum_nonneg fun π _ ↦ C.profileProb_nonneg n π

/-- Enlarging the non-victory constraint set $\mathcal{Y}$ decreases `C.mixedOutcomeProb`. -/
theorem Culture.mixedOutcomeProb_anti_right {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) (X : Finset (Fin (m - 1)))
    {Y₁ Y₂ : Finset (Fin (m - 1))} (hY : Y₁ ⊆ Y₂) :
    C.mixedOutcomeProb α n X Y₂ ≤ C.mixedOutcomeProb α n X Y₁ := by
  rw [mixedOutcomeProb_def, mixedOutcomeProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ ?_) fun π _ _ ↦ C.profileProb_nonneg n π
  rw [Finset.mem_filter] at hπ ⊢; exact ⟨hπ.1, hπ.2.1, fun j hj ↦ hπ.2.2 j (hY hj)⟩

/-- Inclusion-exclusion decomposition of $1 - \mathbb{P}(3\text{ is an }\bm{\alpha}\text{-winner})$
for any $3$-candidate culture $C$. -/
theorem Culture.three_one_sub_alphaWinnerProb (C : Culture 3) (α : Fin 2 → ℝ) (n : ℕ) :
    1 - C.alphaWinnerProb α n = C.mixedOutcomeProb α n ∅ {0} + C.mixedOutcomeProb α n ∅ {1} -
      C.mixedOutcomeProb α n ∅ {0, 1} := by
  rw [← C.mixedOutcomeProb_univ_empty, (by decide : (Finset.univ : Finset (Fin 2)) = {0, 1})]
  have h1 := C.mixedOutcomeProb_eq_sub α n (Y := ∅) (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset _))
  rw [(by decide : ({0, 1} : Finset (Fin 2)).erase 0 = {1}),
    (by decide : insert (0 : Fin 2) ∅ = ({0} : Finset (Fin 2)))] at h1
  have h2 := C.mixedOutcomeProb_eq_sub α n (Y := ∅) (by decide : (1 : Fin 2) ∈ ({1} : Finset _))
  rw [(by decide : ({1} : Finset (Fin 2)).erase 1 = ∅),
    (by decide : insert (1 : Fin 2) ∅ = ({1} : Finset (Fin 2))),
    C.mixedOutcomeProb_empty_empty] at h2
  have h3 := C.mixedOutcomeProb_eq_sub α n (Y := {0}) (by decide : (1 : Fin 2) ∈ ({1} : Finset _))
  rw [(by decide : ({1} : Finset (Fin 2)).erase 1 = ∅),
    (by decide : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1})] at h3
  linarith

/-- Inclusion-exclusion identity for $1 - \mathbb{P}(3\text{ CW})$ in
$\mathcal{M}_{3\text{ first}}$. -/
theorem mallowsFirstCulture_three_one_sub_condorcetWinnerProb (ρ : ℝ) (n : ℕ) :
    1 - (mallowsFirstCulture 3 ρ).condorcetWinnerProb n =
      (mallowsFirstCulture 3 ρ).mixedOutcomeProb (condorcetThreshold 3) n ∅ {0} +
        (mallowsFirstCulture 3 ρ).mixedOutcomeProb (condorcetThreshold 3) n ∅ {1} -
        (mallowsFirstCulture 3 ρ).mixedOutcomeProb (condorcetThreshold 3) n ∅ {0, 1} := by
  rw [condorcetWinnerProb_def]
  exact (mallowsFirstCulture 3 ρ).three_one_sub_alphaWinnerProb (condorcetThreshold 3) n

/-- Closed-form subset probabilities $p_{\emptyset}, p_{\{0\}}, p_{\{1\}}, p_{\{0,1\}}$ in
$\mathcal{M}_{3\text{ first}}$. -/
theorem mallowsFirstCulture_three_subsetProb (ρ : ℝ) :
    (mallowsFirstCulture 3 ρ).subsetProb ∅ =
        mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ * (1 + Real.exp (-ρ)) ∧
      (mallowsFirstCulture 3 ρ).subsetProb {0} =
        mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ * Real.exp (-2 * ρ) ∧
      (mallowsFirstCulture 3 ρ).subsetProb {1} =
        mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ * Real.exp (-ρ) ∧
      (mallowsFirstCulture 3 ρ).subsetProb {0, 1} =
        mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ *
          (Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) := by
  rcases mallowsLastCulture_three_subsetProb ρ with ⟨hl0, hl1, hl2, hl12⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl,
      (by decide : (Finset.univ : Finset (Fin 2)) \ ∅ = {0, 1}), hl12,
      mallowsNormConst_revPerm_eq_one]
  · rw [mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl,
      (by decide : (Finset.univ : Finset (Fin 2)) \ {0} = {1}), hl2,
      mallowsNormConst_revPerm_eq_one]
  · rw [mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl,
      (by decide : (Finset.univ : Finset (Fin 2)) \ {1} = {0}), hl1,
      mallowsNormConst_revPerm_eq_one]
  · rw [mallowsFirstCulture_subsetProb_eq_mallowsLastCulture_compl,
      (by decide : (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅), hl0,
      mallowsNormConst_revPerm_eq_one]

/-- Explicit univariate transformed polynomial $P_{\{1\}}^{\{2\}}(y_1, 1)$ for adversary $1$
(`0 : Fin 2`) in $\mathcal{M}_{3\text{ first}}$. -/
theorem mallowsFirstCulture_three_eval_transformedCharPoly_candOne (ρ y₁ : ℝ) :
    MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 y₁)
        ((mallowsFirstCulture 3 ρ).transformedCharPoly {1} {0}) =
      mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ *
        ((2 * Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) + (1 + 2 * Real.exp (-ρ)) * y₁) := by
  rw [(mallowsFirstCulture 3 ρ).eval_transformedCharPoly, sum_finset_fin_two]
  rcases mallowsFirstCulture_three_subsetProb ρ with ⟨hp0, hp1, hp2, hp12⟩
  rw [hp0, hp1, hp2, hp12, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Function.update_self, Function.update_of_ne h01.symm, one_pow, mul_one,
    transformedExponents_apply, Finset.mem_singleton, h01, h01.symm, ↓reduceIte,
    Finset.notMem_empty, not_false_eq_true, not_true_eq_false, pow_one, pow_zero]
  simp only [(by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), not_true_eq_false, ↓reduceIte,
    pow_zero]; ring

/-- `transformedCharPoly ∅ {0}` and `transformedCharPoly {1} {0}` coincide at $(y_1, 1)$. -/
theorem mallowsFirstCulture_three_eval_transformedCharPoly_empty_candOne (ρ y₁ : ℝ) :
    MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 y₁)
        ((mallowsFirstCulture 3 ρ).transformedCharPoly ∅ {0}) =
      mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ *
        ((2 * Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) + (1 + 2 * Real.exp (-ρ)) * y₁) := by
  rw [← mallowsFirstCulture_three_eval_transformedCharPoly_candOne,
    (mallowsFirstCulture 3 ρ).eval_transformedCharPoly,
    (mallowsFirstCulture 3 ρ).eval_transformedCharPoly]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [h01]

/-- Explicit univariate transformed polynomial $P_{\{2\}}^{\{1\}}(1, y_2)$ for adversary $2$
(`1 : Fin 2`) in $\mathcal{M}_{3\text{ first}}$. -/
theorem mallowsFirstCulture_three_eval_transformedCharPoly_candTwo (ρ y₂ : ℝ) :
    MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 y₂)
        ((mallowsFirstCulture 3 ρ).transformedCharPoly {0} {1}) =
      mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ *
        ((Real.exp (-ρ) + Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) +
          (1 + Real.exp (-ρ) + Real.exp (-2 * ρ)) * y₂) := by
  rw [(mallowsFirstCulture 3 ρ).eval_transformedCharPoly, sum_finset_fin_two]
  rcases mallowsFirstCulture_three_subsetProb ρ with ⟨hp0, hp1, hp2, hp12⟩
  rw [hp0, hp1, hp2, hp12, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Function.update_self, Function.update_of_ne h01, one_pow, one_mul,
    transformedExponents_apply, Finset.mem_singleton, h01, h01.symm, ↓reduceIte,
    Finset.notMem_empty, not_false_eq_true, not_true_eq_false, pow_one, pow_zero]
  simp only [(by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), not_true_eq_false, ↓reduceIte,
    pow_zero]; ring

/-- `transformedCharPoly ∅ {1}` and `transformedCharPoly {0} {1}` coincide at $(1, y_2)$. -/
theorem mallowsFirstCulture_three_eval_transformedCharPoly_empty_candTwo (ρ y₂ : ℝ) :
    MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 y₂)
        ((mallowsFirstCulture 3 ρ).transformedCharPoly ∅ {1}) =
      mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ *
        ((Real.exp (-ρ) + Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) +
          (1 + Real.exp (-ρ) + Real.exp (-2 * ρ)) * y₂) := by
  rw [← mallowsFirstCulture_three_eval_transformedCharPoly_candTwo,
    (mallowsFirstCulture 3 ρ).eval_transformedCharPoly,
    (mallowsFirstCulture 3 ρ).eval_transformedCharPoly]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [h01.symm]

/-- Explicit saddle point $\xi_1 = \frac{2e^{-2\rho} + e^{-3\rho}}{1 + 2e^{-\rho}}$ associated with
$\mathbb{P}(3 \preccurlyeq_{\bm{1}/2} \{1\})$ in $\mathcal{M}_{3\text{ first}}$. -/
noncomputable def mallowsFirstThreeSaddleOne (ρ : ℝ) : ℝ :=
  (2 * Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) / (1 + 2 * Real.exp (-ρ))

/-- Unfolding definition of `mallowsFirstThreeSaddleOne`. -/
theorem mallowsFirstThreeSaddleOne_def (ρ : ℝ) :
    mallowsFirstThreeSaddleOne ρ =
      (2 * Real.exp (-2 * ρ) + Real.exp (-3 * ρ)) / (1 + 2 * Real.exp (-ρ)) := by rfl

/-- Explicit saddle point $\xi_2 = e^{-\rho}$ associated with
$\mathbb{P}(3 \preccurlyeq_{\bm{1}/2} \{2\})$ in $\mathcal{M}_{3\text{ first}}$. -/
noncomputable def mallowsFirstThreeSaddleTwo (ρ : ℝ) : ℝ :=
  Real.exp (-ρ)

/-- Unfolding definition of `mallowsFirstThreeSaddleTwo`. -/
theorem mallowsFirstThreeSaddleTwo_def (ρ : ℝ) :
    mallowsFirstThreeSaddleTwo ρ = Real.exp (-ρ) := by rfl

/-- `mallowsFirstThreeSaddleOne ρ` is strictly positive for all $\rho \in \mathbb{R}$. -/
theorem mallowsFirstThreeSaddleOne_pos (ρ : ℝ) : 0 < mallowsFirstThreeSaddleOne ρ := by
  rw [mallowsFirstThreeSaddleOne_def]; positivity

/-- `mallowsFirstThreeSaddleTwo ρ` is strictly positive for all $\rho \in \mathbb{R}$. -/
theorem mallowsFirstThreeSaddleTwo_pos (ρ : ℝ) : 0 < mallowsFirstThreeSaddleTwo ρ := by
  rw [mallowsFirstThreeSaddleTwo_def]; exact Real.exp_pos (-ρ)

/-- For $\rho > 0$, $\xi_1 < \xi_2$, i.e. `mallowsFirstThreeSaddleOne ρ < Real.exp (-ρ)`. -/
theorem mallowsFirstThreeSaddleOne_lt_saddleTwo {ρ : ℝ} (hρ : 0 < ρ) :
    mallowsFirstThreeSaddleOne ρ < mallowsFirstThreeSaddleTwo ρ := by
  rw [mallowsFirstThreeSaddleOne_def, mallowsFirstThreeSaddleTwo_def]
  set u := Real.exp (-ρ)
  have hu_pos : 0 < u := Real.exp_pos _; have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu2 : Real.exp (-2 * ρ) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu3 : Real.exp (-3 * ρ) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  rw [hu2, hu3, div_lt_iff₀ (by positivity)]
  have hdiff : u * (1 + 2 * u) - (2 * u ^ 2 + u ^ 3) = u * (1 - u) * (1 + u) := by ring
  have hpos : 0 < u * (1 - u) * (1 + u) :=
    mul_pos (mul_pos hu_pos (sub_pos.mpr hu_lt)) (by linarith)
  linarith

/-- For $\rho > 0$, $\xi_2 = e^{-\rho} < 1$. -/
theorem mallowsFirstThreeSaddleTwo_lt_one {ρ : ℝ} (hρ : 0 < ρ) :
    mallowsFirstThreeSaddleTwo ρ < 1 := by
  rw [mallowsFirstThreeSaddleTwo_def]; exact Real.exp_lt_one_iff.mpr (by linarith)

/-- For $\rho > 0$, $\xi_1 = \frac{2e^{-2\rho} + e^{-3\rho}}{1 + 2e^{-\rho}} < 1$. -/
theorem mallowsFirstThreeSaddleOne_lt_one {ρ : ℝ} (hρ : 0 < ρ) :
    mallowsFirstThreeSaddleOne ρ < 1 :=
  (mallowsFirstThreeSaddleOne_lt_saddleTwo hρ).trans (mallowsFirstThreeSaddleTwo_lt_one hρ)

/-- In $\mathcal{M}_{3\text{ first}}$, the transformed saddle point for $(\emptyset, \{0\})$
(`3 ≼ {1}`) at `condorcetThreshold 3` equals `mallowsFirstThreeSaddleOne ρ`. -/
theorem mallowsFirstCulture_three_transformedSaddlePoint_candOne (ρ : ℝ) :
    (mallowsFirstCulture 3 ρ).transformedSaddlePoint ∅ {0} (condorcetThreshold 3)
      ⟨0, by simp⟩ = mallowsFirstThreeSaddleOne ρ := by
  set C := mallowsFirstCulture 3 ρ; set ξ₁ := mallowsFirstThreeSaddleOne ρ
  have hξ₁_pos : 0 < ξ₁ := mallowsFirstThreeSaddleOne_pos ρ
  let τ₀ : ↥((∅ : Finset (Fin 2)) ∪ {0}) → ℝ := fun _ ↦ Real.log ξ₁
  have hpad : Real.expVec (padActiveZero (∅ : Finset (Fin 2)) {0} τ₀) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 ξ₁ := by
    ext j; revert j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · simp [τ₀, Real.exp_log hξ₁_pos]
    · simp [(by decide : (1 : Fin 2) ≠ 0)]
  have hτ₀ : C.IsTransformedLogSaddlePoint ∅ {0} (condorcetThreshold 3) τ₀ := by
    rw [isTransformedLogSaddlePoint_iff]; ext j; revert j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [MvPowerSeries.cumulantGrad_apply, C.tsum_boltzmannProb_transformedCharSeries_mul,
        transformedCharSeries_def, evalReal_coe_mvPolynomial, hpad,
        mallowsFirstCulture_three_eval_transformedCharPoly_empty_candOne, sum_finset_fin_two]
      rcases mallowsFirstCulture_three_subsetProb ρ with ⟨hp0, hp1, hp2, hp12⟩
      rw [hp0, hp1, hp2, hp12, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Function.update_self, Function.update_of_ne h01.symm, mul_one,
        transformedExponents_apply, Finset.notMem_empty, Finset.mem_singleton, h01.symm,
        (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), ↓reduceIte, not_false_eq_true,
        not_true_eq_false, pow_one, pow_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
        transformedThreshold_apply, condorcetThreshold_apply]
      have hγ : 0 < mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ :=
        mallowsNormConst_pos _ _
      have hp_pos : 0 < 1 + 2 * Real.exp (-ρ) := by positivity
      dsimp [ξ₁, mallowsFirstThreeSaddleOne]; field_simp [hγ.ne', hp_pos.ne']; ring
    · rw [C.cumulantGrad_transformedCharSeries_of_notMem _ _ _
        (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) ∪ {0})]
      simp [(by decide : (1 : Fin 2) ≠ 0)]
  have heq := C.eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint
    (Finset.disjoint_empty_left _) hτ₀
  rw [transformedSaddlePoint_apply, ← congr_fun heq ⟨0, by simp⟩]; exact Real.exp_log hξ₁_pos

/-- In $\mathcal{M}_{3\text{ first}}$, the transformed saddle point for $(\emptyset, \{1\})$
(`3 ≼ {2}`) at `condorcetThreshold 3` equals `mallowsFirstThreeSaddleTwo ρ = exp(-ρ)`. -/
theorem mallowsFirstCulture_three_transformedSaddlePoint_candTwo (ρ : ℝ) :
    (mallowsFirstCulture 3 ρ).transformedSaddlePoint ∅ {1} (condorcetThreshold 3)
      ⟨1, by simp⟩ = mallowsFirstThreeSaddleTwo ρ := by
  set C := mallowsFirstCulture 3 ρ
  let τ₀ : ↥((∅ : Finset (Fin 2)) ∪ {1}) → ℝ := fun _ ↦ -ρ
  have hpad : Real.expVec (padActiveZero (∅ : Finset (Fin 2)) {1} τ₀) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (Real.exp (-ρ)) := by
    ext j; revert j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · simp [(by decide : (0 : Fin 2) ≠ 1)]
    · simp [τ₀]
  have hτ₀ : C.IsTransformedLogSaddlePoint ∅ {1} (condorcetThreshold 3) τ₀ := by
    rw [isTransformedLogSaddlePoint_iff]; ext j; revert j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [C.cumulantGrad_transformedCharSeries_of_notMem _ _ _
        (by decide : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) ∪ {1})]
      simp [(by decide : (0 : Fin 2) ≠ 1)]
    · rw [MvPowerSeries.cumulantGrad_apply, C.tsum_boltzmannProb_transformedCharSeries_mul,
        transformedCharSeries_def, evalReal_coe_mvPolynomial, hpad,
        mallowsFirstCulture_three_eval_transformedCharPoly_empty_candTwo, sum_finset_fin_two]
      rcases mallowsFirstCulture_three_subsetProb ρ with ⟨hp0, hp1, hp2, hp12⟩
      rw [hp0, hp1, hp2, hp12, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Function.update_self, Function.update_of_ne h01, one_mul,
        transformedExponents_apply, Finset.notMem_empty, Finset.mem_singleton, h01, h01.symm,
        (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), ↓reduceIte, not_false_eq_true,
        not_true_eq_false, pow_one, pow_zero, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one,
        transformedThreshold_apply, condorcetThreshold_apply]
      set γ := mallowsNormConst (Fin.revPerm : Equiv.Perm (Fin 3)) ρ; set u := Real.exp (-ρ)
      have hγ : 0 < γ := mallowsNormConst_pos _ _; have hu : 0 < u := Real.exp_pos _
      have hS : 0 < 1 + u + u ^ 2 := by positivity
      have hu2 : Real.exp (-2 * ρ) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
      have hu3 : Real.exp (-3 * ρ) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
      rw [hu2, hu3]; field_simp [hγ.ne', hu.ne', hS.ne']; ring
  have heq := C.eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint
    (Finset.disjoint_empty_left _) hτ₀
  rw [transformedSaddlePoint_apply, ← congr_fun heq ⟨1, by simp⟩, mallowsFirstThreeSaddleTwo_def]

/-- Evaluation of $P_{\{2\}}^{\{1\}}(1, \xi_2) = \frac{2 e^{-\rho}}{1 + e^{-\rho}}$ at
$\xi_2 = e^{-\rho}$ in $\mathcal{M}_{3\text{ first}}$. -/
theorem mallowsFirstCulture_three_eval_candTwo_at_saddle (ρ : ℝ) :
    MvPolynomial.eval
        (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (mallowsFirstThreeSaddleTwo ρ))
        ((mallowsFirstCulture 3 ρ).transformedCharPoly {0} {1}) =
      2 * Real.exp (-ρ) / (1 + Real.exp (-ρ)) := by
  rw [mallowsFirstThreeSaddleTwo_def, mallowsFirstCulture_three_eval_transformedCharPoly_candTwo,
    mallowsNormConst_revPerm_eq_one, mallowsNormConst_three_eq]
  set u := Real.exp (-ρ)
  have hu1 : 0 < 1 + u := by positivity
  have hu2_pos : 0 < 1 + u + u ^ 2 := by positivity
  have hu2 : Real.exp (-2 * ρ) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu3 : Real.exp (-3 * ρ) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  rw [hu2, hu3]; field_simp [hu1.ne', hu2_pos.ne']; ring

/-- Exponential growth base $P_{\{1\}}^{\{2\}}(\xi_1, 1) / \sqrt{\xi_1}$ of
$\mathbb{P}(3 \preccurlyeq_{\bm{1}/2} \{1\})$ in $\mathcal{M}_{3\text{ first}}$. -/
noncomputable def mallowsFirstThreeBaseOne (ρ : ℝ) : ℝ :=
  MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (mallowsFirstThreeSaddleOne ρ))
      ((mallowsFirstCulture 3 ρ).transformedCharPoly {1} {0}) /
    Real.sqrt (mallowsFirstThreeSaddleOne ρ)

/-- Unfolding definition of `mallowsFirstThreeBaseOne`. -/
theorem mallowsFirstThreeBaseOne_def (ρ : ℝ) :
    mallowsFirstThreeBaseOne ρ =
      MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (mallowsFirstThreeSaddleOne ρ))
          ((mallowsFirstCulture 3 ρ).transformedCharPoly {1} {0}) /
        Real.sqrt (mallowsFirstThreeSaddleOne ρ) := by rfl

/-- Exponential growth base $P_{\{2\}}^{\{1\}}(1, \xi_2) / \sqrt{\xi_2}$ of
$\mathbb{P}(3 \preccurlyeq_{\bm{1}/2} \{2\})$ in $\mathcal{M}_{3\text{ first}}$. -/
noncomputable def mallowsFirstThreeBaseTwo (ρ : ℝ) : ℝ :=
  MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (mallowsFirstThreeSaddleTwo ρ))
      ((mallowsFirstCulture 3 ρ).transformedCharPoly {0} {1}) /
    Real.sqrt (mallowsFirstThreeSaddleTwo ρ)

/-- Unfolding definition of `mallowsFirstThreeBaseTwo`. -/
theorem mallowsFirstThreeBaseTwo_def (ρ : ℝ) :
    mallowsFirstThreeBaseTwo ρ =
      MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (mallowsFirstThreeSaddleTwo ρ))
          ((mallowsFirstCulture 3 ρ).transformedCharPoly {0} {1}) /
        Real.sqrt (mallowsFirstThreeSaddleTwo ρ) := by rfl

/-- Closed form `mallowsFirstThreeBaseOne ρ = 2 * sqrt ξ₁ / (1 + ξ₁)`. -/
theorem mallowsFirstThreeBaseOne_eq (ρ : ℝ) :
    mallowsFirstThreeBaseOne ρ =
      2 * Real.sqrt (mallowsFirstThreeSaddleOne ρ) / (1 + mallowsFirstThreeSaddleOne ρ) := by
  rw [mallowsFirstThreeBaseOne_def, mallowsFirstCulture_three_eval_transformedCharPoly_candOne,
    mallowsNormConst_revPerm_eq_one, mallowsNormConst_three_eq]
  set ξ₁ := mallowsFirstThreeSaddleOne ρ; set u := Real.exp (-ρ)
  have hξ₁_pos : 0 < ξ₁ := mallowsFirstThreeSaddleOne_pos ρ
  have hsq : Real.sqrt ξ₁ ^ 2 = ξ₁ := Real.sq_sqrt hξ₁_pos.le
  have hsqrt_pos : 0 < Real.sqrt ξ₁ := Real.sqrt_pos.mpr hξ₁_pos
  have hu2 : Real.exp (-2 * ρ) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hu3 : Real.exp (-3 * ρ) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf
  have hξ₁_def : 2 * u ^ 2 + u ^ 3 = ξ₁ * (1 + 2 * u) := by
    dsimp [ξ₁, mallowsFirstThreeSaddleOne]; rw [hu2, hu3, div_mul_cancel₀ _ (by positivity)]
  have h1u : 0 < 1 + u := by positivity
  have h1u2 : 0 < 1 + u + u ^ 2 := by positivity
  have h1ξ : 0 < 1 + ξ₁ := by positivity
  rw [hu2, hu3]; field_simp [h1u.ne', h1u2.ne', hsqrt_pos.ne', h1ξ.ne']
  rw [hsq, ← sub_eq_zero]
  calc _ = (1 - ξ₁) * (2 * u ^ 2 + u ^ 3 - ξ₁ * (1 + 2 * u)) := by ring
    _ = 0 := by rw [hξ₁_def]; ring

/-- Closed form `mallowsFirstThreeBaseTwo ρ = 2 * sqrt ξ₂ / (1 + ξ₂)`. -/
theorem mallowsFirstThreeBaseTwo_eq (ρ : ℝ) :
    mallowsFirstThreeBaseTwo ρ =
      2 * Real.sqrt (mallowsFirstThreeSaddleTwo ρ) / (1 + mallowsFirstThreeSaddleTwo ρ) := by
  rw [mallowsFirstThreeBaseTwo_def, mallowsFirstCulture_three_eval_candTwo_at_saddle,
    ← mallowsFirstThreeSaddleTwo_def]
  set ξ₂ := mallowsFirstThreeSaddleTwo ρ
  have hξ₂_pos : 0 < ξ₂ := mallowsFirstThreeSaddleTwo_pos ρ
  have hsqrt_pos : 0 < Real.sqrt ξ₂ := Real.sqrt_pos.mpr hξ₂_pos
  have h1ξ : 0 < 1 + ξ₂ := by positivity
  field_simp [hsqrt_pos.ne', h1ξ.ne']; rw [Real.sq_sqrt hξ₂_pos.le]

/-- Closed form `mallowsFirstThreeBaseTwo ρ = 2 * exp(-ρ/2) / (1 + exp(-ρ))`. -/
theorem mallowsFirstThreeBaseTwo_eq_exp (ρ : ℝ) :
    mallowsFirstThreeBaseTwo ρ = 2 * Real.exp (-ρ / 2) / (1 + Real.exp (-ρ)) := by
  have hexp : Real.exp (-ρ) = Real.exp (-ρ / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [mallowsFirstThreeBaseTwo_eq, mallowsFirstThreeSaddleTwo_def, hexp,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- Strict exponential base dominance in $\mathcal{M}_{3\text{ first}}$: for every $\rho > 0$,
$0 < \mathrm{mallowsFirstThreeBaseOne}(\rho) < \mathrm{mallowsFirstThreeBaseTwo}(\rho) < 1$. -/
theorem mallowsFirstThreeBaseOne_lt_baseTwo {ρ : ℝ} (hρ : 0 < ρ) :
    0 < mallowsFirstThreeBaseOne ρ ∧
      mallowsFirstThreeBaseOne ρ < mallowsFirstThreeBaseTwo ρ ∧
      mallowsFirstThreeBaseTwo ρ < 1 := by
  rw [mallowsFirstThreeBaseOne_eq, mallowsFirstThreeBaseTwo_eq]
  set s₁ := Real.sqrt (mallowsFirstThreeSaddleOne ρ)
  set s₂ := Real.sqrt (mallowsFirstThreeSaddleTwo ρ)
  have hξ₁_pos := mallowsFirstThreeSaddleOne_pos ρ; have hξ₂_pos := mallowsFirstThreeSaddleTwo_pos ρ
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hξ₁_pos
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hξ₂_pos
  have hs₁_lt_s₂ : s₁ < s₂ :=
    Real.sqrt_lt_sqrt hξ₁_pos.le (mallowsFirstThreeSaddleOne_lt_saddleTwo hρ)
  have hs₂_lt_one : s₂ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hξ₂_pos.le (mallowsFirstThreeSaddleTwo_lt_one hρ)
  rw [← Real.sq_sqrt hξ₁_pos.le, ← Real.sq_sqrt hξ₂_pos.le]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 2 * s₂ * (1 + s₁ ^ 2) - 2 * s₁ * (1 + s₂ ^ 2) =
        2 * (s₂ - s₁) * (1 - s₁ * s₂) := by ring
    have hpos : 0 < 2 * (s₂ - s₁) * (1 - s₁ * s₂) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hs₁_lt_s₂)) (sub_pos.mpr (by nlinarith))
    linarith
  · rw [div_lt_one (by positivity)]
    have hsq_pos : 0 < (1 - s₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs₂_lt_one)
    nlinarith

end Papers.arxiv_2505_06028

end
