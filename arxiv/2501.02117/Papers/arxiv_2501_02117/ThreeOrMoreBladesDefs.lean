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

public import Papers.arxiv_2501_02117.StarCompression

/-!
# Equal-Blade-Sum Formulas, Weight Parameterization, and Lower Bound for $m \ge 3$

This module defines the equal-blade-sum regularity condition `HasEqualBladeSums`, the closed-form
$m \ge 3$ optimal SLEM `starThreePlusSlem`, common spoke rate `starThreePlusMu`, friend-weight
thresholds `starThreePlusLimit`, optimal weight matrix `starThreePlusWeights`, and establishes the
universal Rayleigh lower bound `starThreePlusSlem_le_slem_of_feasible` (valid for all $m \ge 2$).

## Main declarations

* `Papers.arxiv_2501_02117.HasEqualBladeSums`: equality of blade equilibrium sums
  $\pi_{2i-1} + \pi_{2i} = \pi_{2j-1} + \pi_{2j}$ across all $i, j \in \mathrm{Fin}\, m$.
* `Papers.arxiv_2501_02117.starThreePlusSlem`, `starThreePlusMu`, `starThreePlusLimit`,
  `starThreePlusWeights`: closed-form $m \ge 3$ optimal SLEM, spoke rate, friend limits, and
  weight matrix from Section 3 (`sec:MainResults`).
* `Papers.arxiv_2501_02117.starThreePlusWeights_feasible`,
  `Papers.arxiv_2501_02117.starThreePlus_spokeTransition_eq`,
  `Papers.arxiv_2501_02117.starThreePlus_hubTransition_apply`: feasibility inside the friend
  limits and transition probability identities (`remark:201902032012`).
* `Papers.arxiv_2501_02117.starThreePlusSlem_le_slem_of_feasible`: global lower bound
  `starThreePlusSlem π ≤ slem π q` for all $m \ge 2$ under `HasEqualBladeSums π`.

## Source correspondence

* Section 3, Eqs. `(eq:corner-constraints-star-interior)`,
  `(eq:Eq201807237981)`, `(eq:Eq201807237991)`, `(eq:corner-constraints-star-non-interior)`,
  `(eq:Eq201807278235)`, `(eq:Eq201807278283)`, and `remark:201902032012` of Saber Jafarizadeh,
  arXiv:2501.02117v1 (repaired with `HasEqualBladeSums π`, proved in `ThreeOrMoreBlades.lean`;
  general-$\pi$ counterexamples in `ThreeOrMoreBladesErrata.lean` and
  `ThreeOrMoreBladesErrata2.lean`).
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Equal-Blade-Sum Condition and Closed-Form Parameters -/

/-- Equal blade equilibrium sums across all blades of $\mathcal{F}_m$:
$\pi_{2i-1} + \pi_{2i} = \pi_{2j-1} + \pi_{2j}$ for all $i, j \in \mathrm{Fin}\, m$. -/
def HasEqualBladeSums {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : Prop :=
  ∀ i j : Fin m, π (bladeLeft i) + π (bladeRight i) = π (bladeLeft j) + π (bladeRight j)

/-- Unfolding lemma for `HasEqualBladeSums`. -/
theorem hasEqualBladeSums_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    HasEqualBladeSums π ↔
      ∀ i j : Fin m,
        π (bladeLeft i) + π (bladeRight i) = π (bladeLeft j) + π (bladeRight j) :=
  Iff.rfl

/-- Under `HasEqualBladeSums π`, the total leaf equilibrium weight equals $m$ times any blade
equilibrium sum. -/
theorem HasEqualBladeSums.sum_blade_eq_mul {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (heq : HasEqualBladeSums π) (i : Fin m) :
    (∑ j : Fin m, (π (bladeLeft j) + π (bladeRight j))) =
      (m : ℝ) * (π (bladeLeft i) + π (bladeRight i)) := by
  rw [Finset.sum_congr rfl fun j _ ↦ heq j i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Under `HasEqualBladeSums π` and $0 < m$, every blade equilibrium sum equals $\Pi / m$. -/
theorem HasEqualBladeSums.blade_sum_eq_div_m {m : ℕ} (hm : 0 < m) {π : Fin (2 * m + 1) → ℝ}
    (heq : HasEqualBladeSums π) (i : Fin m) :
    π (bladeLeft i) + π (bladeRight i) =
      (∑ j : Fin m, (π (bladeLeft j) + π (bladeRight j))) / m := by
  rw [heq.sum_blade_eq_mul i, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

private theorem blade_sum_pos {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) : 0 < ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i)) :=
  Finset.sum_pos' (fun _ _ ↦ (add_pos (hπ.pos _) (hπ.pos _)).le)
    ⟨⟨0, hm⟩, Finset.mem_univ _, add_pos (hπ.pos _) (hπ.pos _)⟩

private theorem blade_sum_nonneg {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) : 0 ≤ ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i)) :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (hπ.nonneg _) (hπ.nonneg _)

/-- Optimal SLEM formula (`eq:Eq201807237991` / `eq:Eq201807278283`) for $m \ge 3$ under equal
blade sums: $\Pi / (2\pi_0 + \Pi)$ when $\Pi \le 2\pi_0$, and $(\Pi - \pi_0) / \Pi$ when
$\Pi > 2\pi_0$, where $\Pi = \sum_{i=1}^m (\pi_{2i-1} + \pi_{2i})$. -/
noncomputable def starThreePlusSlem {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : ℝ :=
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  if leafSum ≤ 2 * π 0 then leafSum / (2 * π 0 + leafSum) else (leafSum - π 0) / leafSum

/-- Definitional formula for `starThreePlusSlem`. -/
theorem starThreePlusSlem_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    starThreePlusSlem π =
      let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
      if leafSum ≤ 2 * π 0 then leafSum / (2 * π 0 + leafSum) else (leafSum - π 0) / leafSum := by
  rfl

/-- Interior branch formula for `starThreePlusSlem` when $\Pi \le 2\pi_0$. -/
theorem starThreePlusSlem_of_le {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (h : (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) ≤ 2 * π 0) :
    starThreePlusSlem π =
      (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) /
        (2 * π 0 + ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) := by
  rw [starThreePlusSlem_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

/-- Non-interior branch formula for `starThreePlusSlem` when $\Pi > 2\pi_0$. -/
theorem starThreePlusSlem_of_gt {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (h : 2 * π 0 < ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) :
    starThreePlusSlem π =
      ((∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) - π 0) /
        ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i)) := by
  rw [starThreePlusSlem_def]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le_of_gt h)

/-- Nonnegativity of `starThreePlusSlem`. -/
theorem starThreePlusSlem_nonneg {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    0 ≤ starThreePlusSlem π := by
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hleaf : 0 ≤ leafSum := blade_sum_nonneg hπ
  have h0 : 0 < π 0 := hπ.pos 0
  by_cases hle : leafSum ≤ 2 * π 0
  · rw [starThreePlusSlem_of_le hle]; positivity
  · rw [starThreePlusSlem_of_gt (lt_of_not_ge hle)]
    exact div_nonneg (by linarith [lt_of_not_ge hle]) hleaf

/-- Strict positivity of `starThreePlusSlem` when $1 \le m$ and $\pi > 0$. -/
theorem starThreePlusSlem_pos {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) : 0 < starThreePlusSlem π := by
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hleaf : 0 < leafSum := blade_sum_pos hm hπ
  have h0 : 0 < π 0 := hπ.pos 0
  by_cases hle : leafSum ≤ 2 * π 0
  · rw [starThreePlusSlem_of_le hle]; positivity
  · rw [starThreePlusSlem_of_gt (lt_of_not_ge hle)]
    exact div_pos (by linarith [lt_of_not_ge hle]) hleaf

/-- Strict upper bound `starThreePlusSlem π < 1` for $\pi > 0$. -/
theorem starThreePlusSlem_lt_one {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    starThreePlusSlem π < 1 := by
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hleaf : 0 ≤ leafSum := blade_sum_nonneg hπ
  have h0 : 0 < π 0 := hπ.pos 0
  by_cases hle : leafSum ≤ 2 * π 0
  · rw [starThreePlusSlem_of_le hle, div_lt_one (by linarith)]; linarith
  · rw [starThreePlusSlem_of_gt (lt_of_not_ge hle), div_lt_one (by linarith [lt_of_not_ge hle])]
    linarith

/-- Strict inequality `starThreePlusSlem π < 1 / 2` when $\Pi < 2\pi_0$. -/
theorem starThreePlusSlem_lt_half_of_lt {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (hlt : (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) < 2 * π 0) :
    starThreePlusSlem π < 1 / 2 := by
  have hleaf : 0 ≤ ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i)) := blade_sum_nonneg hπ
  rw [starThreePlusSlem_of_le hlt.le, div_lt_div_iff₀ (by linarith [hπ.pos 0]) (by norm_num)]
  linarith

/-- Exact boundary value `starThreePlusSlem π = 1 / 2` when $\Pi = 2\pi_0$. -/
theorem starThreePlusSlem_eq_half_of_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (heq : (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) = 2 * π 0) :
    starThreePlusSlem π = 1 / 2 := by
  rw [starThreePlusSlem_of_le heq.le, heq]
  field_simp [hπ.ne_zero 0]; ring

/-- Strict inequality `1 / 2 < starThreePlusSlem π` when $\Pi > 2\pi_0$. -/
theorem starThreePlusSlem_gt_half_of_gt {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (hgt : 2 * π 0 < ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) :
    1 / 2 < starThreePlusSlem π := by
  rw [starThreePlusSlem_of_gt hgt, div_lt_div_iff₀ (by norm_num) (by linarith [hπ.pos 0])]
  linarith

/-- Optimal common spoke rate (`eq:Eq201807237981` / `eq:Eq201807278235`) for $m \ge 3$:
$\mu^* = 1 - s^*$. -/
noncomputable def starThreePlusMu {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : ℝ :=
  1 - starThreePlusSlem π

/-- Definitional formula for `starThreePlusMu`. -/
theorem starThreePlusMu_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    starThreePlusMu π = 1 - starThreePlusSlem π := by rfl

/-- Interior branch formula for `starThreePlusMu`: $2\pi_0 / (2\pi_0 + \Pi)$ when $\Pi \le 2\pi_0$.
-/
theorem starThreePlusMu_of_le {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (hle : (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) ≤ 2 * π 0) :
    starThreePlusMu π =
      (2 * π 0) / (2 * π 0 + ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) := by
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hleaf : 0 ≤ leafSum := blade_sum_nonneg hπ
  have h0 : 0 < π 0 := hπ.pos 0
  rw [starThreePlusMu_def, starThreePlusSlem_of_le hle]
  change 1 - leafSum / (2 * π 0 + leafSum) = (2 * π 0) / (2 * π 0 + leafSum)
  field_simp [show 2 * π 0 + leafSum ≠ 0 by linarith]; ring

/-- Non-interior branch formula for `starThreePlusMu`: $\pi_0 / \Pi$ when $\Pi > 2\pi_0$. -/
theorem starThreePlusMu_of_gt {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (hgt : 2 * π 0 < ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) :
    starThreePlusMu π = π 0 / ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i)) := by
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have h0 : 0 < π 0 := hπ.pos 0
  rw [starThreePlusMu_def, starThreePlusSlem_of_gt hgt]
  change 1 - (leafSum - π 0) / leafSum = π 0 / leafSum
  field_simp [show leafSum ≠ 0 by linarith]; ring

/-- Strict positivity of `starThreePlusMu` when $\pi > 0$. -/
theorem starThreePlusMu_pos {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    0 < starThreePlusMu π := by
  rw [starThreePlusMu_def]; linarith [starThreePlusSlem_lt_one hπ]

/-- Upper bound `starThreePlusMu π ≤ 1` for $\pi > 0$. -/
theorem starThreePlusMu_le_one {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    starThreePlusMu π ≤ 1 := by
  rw [starThreePlusMu_def]; linarith [starThreePlusSlem_nonneg hπ]

/-- Strict upper bound `starThreePlusMu π < 1` when $1 \le m$ and $\pi > 0$. -/
theorem starThreePlusMu_lt_one {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) : starThreePlusMu π < 1 := by
  rw [starThreePlusMu_def]; linarith [starThreePlusSlem_pos hm hπ]

/-- Hub degree budget $\sum_i \mu^* \vartheta_i^2 \le 1$ for `starThreePlusMu`. -/
theorem starThreePlusMu_mul_sum_sq_le_one {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) :
    (∑ i : Fin m, starThreePlusMu π * (starSqrtRatio π i) ^ 2) ≤ 1 := by
  let leafSum := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hsum : (∑ i : Fin m, starThreePlusMu π * (starSqrtRatio π i) ^ 2) =
      starThreePlusMu π * leafSum / π 0 := by
    calc
      ∑ i : Fin m, starThreePlusMu π * (starSqrtRatio π i) ^ 2
          = ∑ i : Fin m, starThreePlusMu π * (π (bladeLeft i) + π (bladeRight i)) / π 0 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [starSqrtRatio_sq hπ i, mul_div_assoc']
      _ = (∑ i : Fin m, starThreePlusMu π * (π (bladeLeft i) + π (bladeRight i))) / π 0 :=
            (Finset.sum_div _ _ _).symm
      _ = starThreePlusMu π * leafSum / π 0 := by rw [← Finset.mul_sum]
  rw [hsum, div_le_one (hπ.pos 0)]
  have hleaf : 0 ≤ leafSum := blade_sum_nonneg hπ
  have h0 : 0 < π 0 := hπ.pos 0
  by_cases hle : leafSum ≤ 2 * π 0
  · rw [starThreePlusMu_of_le hπ hle]
    have hden : 0 < 2 * π 0 + leafSum := by linarith
    have hq : 2 * leafSum / (2 * π 0 + leafSum) ≤ 1 := (div_le_one hden).mpr (by linarith)
    calc (2 * π 0 / (2 * π 0 + leafSum)) * leafSum
        = (2 * leafSum / (2 * π 0 + leafSum)) * π 0 := by ring
      _ ≤ 1 * π 0 := mul_le_mul_of_nonneg_right hq h0.le
      _ = π 0 := one_mul _
  · rw [starThreePlusMu_of_gt hπ (lt_of_not_ge hle),
      div_mul_cancel₀ _ (by linarith [lt_of_not_ge hle])]

/-- Friend-edge threshold (`eq:corner-constraints-star-interior` / `non-interior`) for $m \ge 3$:
$L_i(\pi) = s^*(\pi) \min\{\pi_{2i-1}, \pi_{2i}\}$. -/
noncomputable def starThreePlusLimit {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) : ℝ :=
  starThreePlusSlem π * min (π (bladeLeft i)) (π (bladeRight i))

/-- Definitional formula for `starThreePlusLimit`. -/
theorem starThreePlusLimit_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    starThreePlusLimit π i = starThreePlusSlem π * min (π (bladeLeft i)) (π (bladeRight i)) := by
  rfl

/-- Nonnegativity of `starThreePlusLimit`. -/
theorem starThreePlusLimit_nonneg {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) : 0 ≤ starThreePlusLimit π i :=
  mul_nonneg (starThreePlusSlem_nonneg hπ) (le_min (hπ.nonneg _) (hπ.nonneg _))

/-- Strict positivity of `starThreePlusLimit` when $1 \le m$ and $\pi > 0$. -/
theorem starThreePlusLimit_pos {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (i : Fin m) : 0 < starThreePlusLimit π i :=
  mul_pos (starThreePlusSlem_pos hm hπ) (lt_min (hπ.pos _) (hπ.pos _))

/-- Optimal weight matrix (`eq:Eq201807237981` / `eq:Eq201807278235`) parameterized by friend-edge
weights `qFriend` and common spoke rate `starThreePlusMu π`. -/
noncomputable def starThreePlusWeights {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (qFriend : Fin m → ℝ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  balancedFriendshipWeights π qFriend (fun _ ↦ starThreePlusMu π)

/-- Definitional formula for `starThreePlusWeights`. -/
theorem starThreePlusWeights_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ) :
    starThreePlusWeights π qFriend =
      balancedFriendshipWeights π qFriend (fun _ ↦ starThreePlusMu π) := by
  rfl

/-- Feasibility of `starThreePlusWeights π qFriend` whenever $0 \le q_{2i-1, 2i} \le L_i(\pi)$
(holds without `HasEqualBladeSums`). -/
theorem starThreePlusWeights_feasible {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {qFriend : Fin m → ℝ} (hq0 : ∀ i : Fin m, 0 ≤ qFriend i)
    (hqlim : ∀ i : Fin m, qFriend i ≤ starThreePlusLimit π i) :
    IsFeasibleGivenFriends π qFriend (starThreePlusWeights π qFriend) := by
  rw [starThreePlusWeights_def, isFeasibleGivenFriends_balancedFriendshipWeights_iff hπ]
  refine ⟨hq0, fun _ ↦ (starThreePlusMu_pos hπ).le, fun i ↦ ?_, fun i ↦ ?_,
    starThreePlusMu_mul_sum_sq_le_one hπ⟩
  · have hqL : qFriend i / π (bladeLeft i) ≤ starThreePlusSlem π :=
      (div_le_iff₀ (hπ.pos _)).mpr (le_trans (hqlim i)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (starThreePlusSlem_nonneg hπ)))
    rw [starThreePlusMu_def]; linarith
  · have hqR : qFriend i / π (bladeRight i) ≤ starThreePlusSlem π :=
      (div_le_iff₀ (hπ.pos _)).mpr (le_trans (hqlim i)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (starThreePlusSlem_nonneg hπ)))
    rw [starThreePlusMu_def]; linarith

/-- Spoke transition probabilities from leaves to the central vertex in
`starThreePlusWeights π 0` (`remark:201902032012`): $P_{2i-1, 0} = P_{2i, 0} = \mu^*$. -/
theorem starThreePlus_spokeTransition_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) :
    transitionMatrix π (starThreePlusWeights π 0) (bladeLeft i) 0 = starThreePlusMu π ∧
      transitionMatrix π (starThreePlusWeights π 0) (bladeRight i) 0 = starThreePlusMu π := by
  rw [starThreePlusWeights_def, transitionMatrix_apply_of_ne _ _ (bladeLeft_ne_zero i),
    transitionMatrix_apply_of_ne _ _ (bladeRight_ne_zero i),
    balancedFriendshipWeights_bladeLeft_zero, balancedFriendshipWeights_bladeRight_zero,
    mul_div_cancel_right₀ _ (hπ.ne_zero _), mul_div_cancel_right₀ _ (hπ.ne_zero _)]
  exact ⟨rfl, rfl⟩

/-- Hub-to-leaf transition probabilities in `starThreePlusWeights π 0` (`remark:201902032012`):
$P_{0, u} = \mu^* \pi_u / \pi_0$ for all $u \ne 0$. -/
theorem starThreePlus_hubTransition_apply {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {u : Fin (2 * m + 1)} (hu : u ≠ 0) :
    transitionMatrix π (starThreePlusWeights π 0) 0 u = starThreePlusMu π * π u / π 0 := by
  rw [starThreePlusWeights_def, transitionMatrix_apply_of_ne _ _ hu.symm]
  rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
  · exact absurd rfl hu
  · rw [balancedFriendshipWeights_zero_bladeLeft]
  · rw [balancedFriendshipWeights_zero_bladeRight]

/-! ### Global Rayleigh Lower Bounds Under `HasEqualBladeSums` ($m \ge 2$) -/

/-- For any $2 \le m$, `HasEqualBladeSums π`, any feasible weight matrix $q$, and any blade $k$,
$1 - \frac{(m - 2)\overline{\mu}_k(q) + \overline{\mu}(q)}{m - 1} \le \mathrm{slem}\,\pi\,q$. -/
theorem starThreePlus_one_sub_blade_bound {m : ℕ} (hm : 2 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (k : Fin m) :
    1 - (((m : ℝ) - 2) * avgSpokeRate π q k + (∑ i : Fin m, avgSpokeRate π q i) / m) /
        ((m : ℝ) - 1) ≤ slem π q := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let B : ℝ := π (bladeLeft i₀) + π (bladeRight i₀)
  have hB_pos : 0 < B := add_pos (hπ.pos _) (hπ.pos _)
  have hπS : ∀ i : Fin m, starEquilibria π i.succ = B := fun i ↦ by
    rw [starEquilibria_succ]; exact heq i i₀
  let x : Fin (m + 1) → ℝ := Fin.cases 0 fun j ↦ (if j = k then (m : ℝ) else 0) - 1
  have hsum_x : (∑ j : Fin m, x j.succ) = 0 := by
    simp only [x, Fin.cases_succ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sub_self]
  have horth : ∑ u : Fin (m + 1), starEquilibria π u * x u = 0 := by
    rw [Fin.sum_univ_succ, show x 0 = 0 from rfl, mul_zero, zero_add,
      Finset.sum_congr rfl fun j _ ↦ by rw [hπS j], ← Finset.mul_sum, hsum_x, mul_zero]
  have hsq_term : ∀ j : Fin m,
      (x j.succ) ^ 2 = (if j = k then (m : ℝ) ^ 2 - 2 * m else 0) + 1 := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [x]; ring
    · simp [x, hjk]
  have hsum_sq : (∑ j : Fin m, (x j.succ) ^ 2) = (m : ℝ) * ((m : ℝ) - 1) := by
    simp only [hsq_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hnorm : (∑ u : Fin (m + 1), starEquilibria π u * x u ^ 2) =
      B * ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [Fin.sum_univ_succ, show x 0 = 0 from rfl, sq, mul_zero, mul_zero, zero_add,
      Finset.sum_congr rfl fun j _ ↦ by rw [hπS j], ← Finset.mul_sum, hsum_sq]
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < ∑ u : Fin (m + 1), starEquilibria π u * x u ^ 2 := by
    rw [hnorm]; exact mul_pos hB_pos (mul_pos (by linarith) (by linarith))
  have hq_sum : (∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (x 0 - x i.succ) ^ 2) =
      B * (((m : ℝ) ^ 2 - 2 * m) * avgSpokeRate π q k + ∑ i : Fin m, avgSpokeRate π q i) := by
    calc
      ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (x 0 - x i.succ) ^ 2
          = ∑ i : Fin m, B * (avgSpokeRate π q i * x i.succ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hSi : π (bladeLeft i) + π (bladeRight i) = B := heq i i₀
            rw [show x 0 = 0 from rfl, zero_sub, neg_sq, avgSpokeRate_def, hSi]
            field_simp [hB_pos.ne']
      _ = B * ∑ i : Fin m, avgSpokeRate π q i * x i.succ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = B * (((m : ℝ) ^ 2 - 2 * m) * avgSpokeRate π q k + ∑ i : Fin m, avgSpokeRate π q i) := by
            congr 1
            have hsplit : ∀ i : Fin m, avgSpokeRate π q i * x i.succ ^ 2 =
                (if i = k then ((m : ℝ) ^ 2 - 2 * m) * avgSpokeRate π q k else 0) +
                  avgSpokeRate π q i := fun i ↦ by
              rw [hsq_term i]; by_cases hik : i = k <;> simp [hik]; ring
            simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
  have hquad :
      (∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (x 0 - x i.succ) ^ 2) ≤
        (1 - (1 - (((m : ℝ) - 2) * avgSpokeRate π q k +
          (∑ i : Fin m, avgSpokeRate π q i) / m) / ((m : ℝ) - 1))) *
          (∑ u : Fin (m + 1), starEquilibria π u * x u ^ 2) := by
    rw [hq_sum, hnorm]
    apply le_of_eq
    field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) - 1 ≠ 0 by linarith]
    ring
  exact le_slem_of_star_test_vector_lower hπ hq.isSymm hq.zero_of_not_adj x horth hpos hquad

/-- Averaged spoke-rate lower bound ($2 \le m$, `HasEqualBladeSums π`):
$1 - \frac{1}{m}\sum_{i=1}^m \overline{\mu}_i(q) \le \mathrm{slem}\,\pi\,q$. -/
theorem starThreePlus_one_sub_avgMu_le_slem {m : ℕ} (hm : 2 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    1 - (∑ i : Fin m, avgSpokeRate π q i) / m ≤ slem π q := by
  let avgMu : ℝ := (∑ i : Fin m, avgSpokeRate π q i) / m
  have hsum : (∑ k : Fin m,
      (1 - (((m : ℝ) - 2) * avgSpokeRate π q k + avgMu) / ((m : ℝ) - 1))) ≤
      ∑ _k : Fin m, slem π q :=
    Finset.sum_le_sum fun k _ ↦ starThreePlus_one_sub_blade_bound hm hπ heq hq k
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hL : (∑ k : Fin m, (1 - (((m : ℝ) - 2) * avgSpokeRate π q k + avgMu) / ((m : ℝ) - 1))) =
      (m : ℝ) * (1 - avgMu) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ x : Fin m, avgSpokeRate π q x) = (m : ℝ) * avgMu from
      (mul_div_cancel₀ _ hm_pos.ne').symm]
    field_simp [hm1_ne]; ring
  rw [hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_left hsum hm_pos

/-- Lower-tail star test-vector bound ($1 \le m$, `HasEqualBladeSums π`):
$\overline{\mu}(q)(1 + \Pi / \pi_0) - 1 \le \mathrm{slem}\,\pi\,q$. -/
theorem starThreePlus_avgMu_mul_le_slem {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    ((∑ i : Fin m, avgSpokeRate π q i) / m) *
        (1 + (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) / π 0) - 1 ≤ slem π q := by
  let leafSum : ℝ := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have hleaf_pos : 0 < leafSum := blade_sum_pos hm hπ
  have h0_pos : 0 < π 0 := hπ.pos 0
  have h0_ne : π 0 ≠ 0 := h0_pos.ne'
  let w : Fin (m + 1) → ℝ := Fin.cases (leafSum / π 0) fun _ ↦ -1
  have horth : ∑ u : Fin (m + 1), starEquilibria π u * w u = 0 := by
    rw [Fin.sum_univ_succ, starEquilibria_zero, show w 0 = leafSum / π 0 from rfl,
      mul_div_cancel₀ _ h0_ne]
    simp_rw [show ∀ i : Fin m, w i.succ = -1 from fun _ ↦ rfl, starEquilibria_succ, mul_neg_one,
      Finset.sum_neg_distrib]
    exact add_neg_cancel leafSum
  have hnorm : (∑ u : Fin (m + 1), starEquilibria π u * w u ^ 2) =
      leafSum * (1 + leafSum / π 0) := by
    rw [Fin.sum_univ_succ, starEquilibria_zero, show w 0 = leafSum / π 0 from rfl]
    simp_rw [show ∀ i : Fin m, w i.succ = -1 from fun _ ↦ rfl, starEquilibria_succ, neg_sq,
      one_pow, mul_one]
    change π 0 * (leafSum / π 0) ^ 2 + leafSum = leafSum * (1 + leafSum / π 0)
    field_simp [h0_ne]; ring
  have hpos : 0 < ∑ u : Fin (m + 1), starEquilibria π u * w u ^ 2 := by rw [hnorm]; positivity
  have hquad_eq :
      (∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2) =
        ((∑ i : Fin m, avgSpokeRate π q i) / m) * leafSum * (1 + leafSum / π 0) ^ 2 := by
    have hterm : ∀ i : Fin m,
        (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2 =
          (avgSpokeRate π q i * (leafSum / m)) * (1 + leafSum / π 0) ^ 2 := fun i ↦ by
      have hSi : π (bladeLeft i) + π (bladeRight i) = leafSum / m :=
        heq.blade_sum_eq_div_m hm i
      rw [show w 0 = leafSum / π 0 from rfl, show w i.succ = -1 from rfl, avgSpokeRate_def, ← hSi,
        div_mul_cancel₀ _ (add_pos (hπ.pos _) (hπ.pos _)).ne']
      ring
    simp_rw [hterm, ← Finset.sum_mul, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad :
      (1 + (((∑ i : Fin m, avgSpokeRate π q i) / m) * (1 + leafSum / π 0) - 1)) *
          (∑ u : Fin (m + 1), starEquilibria π u * w u ^ 2) ≤
        ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) * (w 0 - w i.succ) ^ 2 := by
    rw [hnorm, hquad_eq]; apply le_of_eq; ring
  exact le_slem_of_star_test_vector_upper hπ hq.isSymm hq.zero_of_not_adj w horth hpos hquad

private theorem avgSpokeRate_mul_sum_le_center {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    ((∑ i : Fin m, avgSpokeRate π q i) / m) *
        (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) ≤ π 0 := by
  let leafSum : ℝ := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  have heq_sum : ((∑ i : Fin m, avgSpokeRate π q i) / m) * leafSum =
      ∑ i : Fin m, (q 0 (bladeLeft i) + q 0 (bladeRight i)) := by
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSi := heq.blade_sum_eq_div_m hm i
    rw [show avgSpokeRate π q i * leafSum / m = avgSpokeRate π q i * (leafSum / m) by ring,
      ← hSi, avgSpokeRate_def, div_mul_cancel₀ _ (add_pos (hπ.pos _) (hπ.pos _)).ne']
  rw [heq_sum]; exact sum_spoke_le_center hq

/-- **Universal lower bound ($2 \le m$, `HasEqualBladeSums π`)**: every feasible friendship weight
matrix $q$ has `starThreePlusSlem π ≤ slem π q`. -/
theorem starThreePlusSlem_le_slem_of_feasible {m : ℕ} (hm : 2 ≤ m) {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q) :
    starThreePlusSlem π ≤ slem π q := by
  have hm1 : 1 ≤ m := by omega
  let leafSum : ℝ := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  let avgMu : ℝ := (∑ i : Fin m, avgSpokeRate π q i) / m
  have hleaf_pos : 0 < leafSum := blade_sum_pos hm1 hπ
  have h0_pos : 0 < π 0 := hπ.pos 0
  have h1 : 1 - avgMu ≤ slem π q := starThreePlus_one_sub_avgMu_le_slem hm hπ heq hq
  have h2 : avgMu * (1 + leafSum / π 0) - 1 ≤ slem π q :=
    starThreePlus_avgMu_mul_le_slem hm1 hπ heq hq
  have h3 : avgMu * leafSum ≤ π 0 := avgSpokeRate_mul_sum_le_center hm1 hπ heq hq
  by_cases hle : leafSum ≤ 2 * π 0
  · rw [starThreePlusSlem_of_le hle, div_le_iff₀ (by linarith)]
    have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ π 0 + leafSum)
    have hb := mul_le_mul_of_nonneg_left h2 h0_pos.le
    have hbc : π 0 * (avgMu * (1 + leafSum / π 0) - 1) = avgMu * (π 0 + leafSum) - π 0 := by
      field_simp [h0_pos.ne']
    linarith
  · have hgt : 2 * π 0 < leafSum := lt_of_not_ge hle
    rw [starThreePlusSlem_of_gt hgt, div_le_iff₀ hleaf_pos]
    have ha := mul_le_mul_of_nonneg_left h1 hleaf_pos.le
    linarith

/-- Whenever $2 \le m$, `HasEqualBladeSums π`, $q$ is feasible, and
`slem π q ≤ starThreePlusSlem π`, the mean spoke rate $\overline{\mu}(q)$ must equal
`starThreePlusMu π`. -/
theorem starThreePlus_avgSpokeRate_mean_eq_of_slem_le {m : ℕ} (hm : 2 ≤ m)
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (heq : HasEqualBladeSums π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsFeasibleFriendshipWeights π q)
    (hslem : slem π q ≤ starThreePlusSlem π) :
    (∑ i : Fin m, avgSpokeRate π q i) / m = starThreePlusMu π := by
  have hm1 : 1 ≤ m := by omega
  let leafSum : ℝ := ∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))
  let avgMu : ℝ := (∑ i : Fin m, avgSpokeRate π q i) / m
  have hleaf_pos : 0 < leafSum := blade_sum_pos hm1 hπ
  have h0_pos : 0 < π 0 := hπ.pos 0
  have h1 : 1 - avgMu ≤ slem π q := starThreePlus_one_sub_avgMu_le_slem hm hπ heq hq
  have h2 : avgMu * (1 + leafSum / π 0) - 1 ≤ slem π q :=
    starThreePlus_avgMu_mul_le_slem hm1 hπ heq hq
  have h3 : avgMu * leafSum ≤ π 0 := avgSpokeRate_mul_sum_le_center hm1 hπ heq hq
  have hge : starThreePlusMu π ≤ avgMu := by rw [starThreePlusMu_def]; linarith
  have hle_mu : avgMu ≤ starThreePlusMu π := by
    by_cases hle : leafSum ≤ 2 * π 0
    · rw [starThreePlusMu_of_le hπ hle]
      rw [starThreePlusSlem_of_le hle] at hslem
      have hden : 0 < 2 * π 0 + leafSum := by linarith
      have ha : avgMu * (1 + leafSum / π 0) ≤ 1 + leafSum / (2 * π 0 + leafSum) := by linarith
      have hL : avgMu * (1 + leafSum / π 0) = avgMu * (π 0 + leafSum) / π 0 := by
        field_simp [h0_pos.ne']
      have hR : 1 + leafSum / (2 * π 0 + leafSum) =
          2 * (π 0 + leafSum) / (2 * π 0 + leafSum) := by
        field_simp [hden.ne']; ring
      rw [hL, hR, div_le_div_iff₀ h0_pos hden] at ha
      have hmul' : avgMu * (2 * π 0 + leafSum) * (π 0 + leafSum) ≤
          (2 * π 0) * (π 0 + leafSum) := by linarith
      exact (le_div_iff₀ hden).mpr (le_of_mul_le_mul_right hmul' (by linarith))
    · rw [starThreePlusMu_of_gt hπ (lt_of_not_ge hle)]
      exact (le_div_iff₀ hleaf_pos).mpr h3
  exact le_antisymm hle_mu hge

end arxiv_2501_02117

end Papers
