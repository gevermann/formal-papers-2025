module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Equivalence Foundations, Loss Families, and Regularity Conditions

This module formalizes under standard Lean axioms the foundational empirical level and share
loss definitions, differential, scaled, ratio, and global asymptotic equivalence notions, sharp
equivalence under positive boundedness, weighted exponentiated loss families, algebraic level-share
identities, strictly positive counterexamples, and weighted Cesàro regularity conditions for
Charles D. Coleman, *The Asymptotic Equivalence of Level-Based and Share-Based Loss Functions*
(`arXiv:2511.14812v1`).

## Main declarations

* Empirical sums, shares, and losses: `partialSum`, `sumRatio`, `share`, `totalLevelLoss`,
  `meanLevelLoss`, `totalShareLoss`, `meanShareLoss`.
* Asymptotic equivalence notions and sharp repaired equivalence:
  `IsAsymptoticallyEquivalentWith`, `IsAsymptoticallyEquivalent`,
  `IsLossAsymptoticallyEquivalentWith`, `IsLossAsymptoticallyEquivalent`,
  `IsScaledLossAsymptoticallyEquivalentWith`, `IsScaledLossAsymptoticallyEquivalent`,
  `isScaledLossAsymptoticallyEquivalentWith_zero`,
  `isScaledLossAsymptoticallyEquivalentWith_one_iff`,
  `IsRatioAsymptoticallyEquivalentWith`, `IsRatioAsymptoticallyEquivalent`,
  `IsLossRatioAsymptoticallyEquivalentWith`, `IsLossRatioAsymptoticallyEquivalent`,
  `IsGloballyAsymptoticallyEquivalentWith`, `IsGloballyAsymptoticallyEquivalent`,
  `IsStronglyGloballyAsymptoticallyEquivalentWith`, `IsStronglyGloballyAsymptoticallyEquivalent`,
  `isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd`,
  `isAsymptoticallyEquivalent_iff_ratio_of_eventually_pos_bdd`,
  `isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd_level`,
  `isAsymptoticallyEquivalentWith_iff_ratio_of_ae_tendsto_pos`.
* Loss families, level-share identities, and strictly positive counterexamples:
  `xWeightedLoss`, `yWeightedLoss`, `cobbDouglasYLoss`, `cobbDouglasXLoss`, `absDiffLoss`,
  `sqDiffLoss`, `apeLoss`, `websterChiSqLoss`, `huntingtonHillLoss`, `totalShareAbsError`,
  `indexOfDissimilarity`, `meanIndexOfDissimilarity`, `pearsonChiSqDivergence`,
  `share_sub_rpow_eq`, `share_sub_rpow_eq_y`, `apeLoss_share_eq`,
  `isStronglyGloballyAsymptoticallyEquivalent_ape`, `tendsto_const_div_nat_add`,
  `exists_pos_levels_lossAsymptoticallyEquivalent_not_ratio`,
  `exists_pos_levels_lossRatioEquivalent_not_asymptoticallyEquivalent`.
* Weighted Cesàro regularity conditions: `sparseDevSet`, `CesaroRegularityAssumptions`,
  `CesaroRegularityAssumptions.ae_tendsto_sumRatio`,
  `CesaroRegularityAssumptions.ae_eventually_partialSum_pos`.

## Source correspondence

* Section `aseq` (`arXiv:2511.14812v1`, Section 2): `partialSum`, `share`, `meanLevelLoss`,
  `meanShareLoss`, `IsAsymptoticallyEquivalent`, `IsScaledLossAsymptoticallyEquivalent`,
  `IsRatioAsymptoticallyEquivalent`, `IsGloballyAsymptoticallyEquivalent`,
  `IsStronglyGloballyAsymptoticallyEquivalent`.
* Section `wedlf` opening, `ass:cesaro_conditions`, and `lem:level_share_identity`
  (`arXiv:2511.14812v1`, Section 3): `xWeightedLoss`, `yWeightedLoss`, `cobbDouglasYLoss`,
  `absDiffLoss`, `sqDiffLoss`, `apeLoss`, `websterChiSqLoss`, `huntingtonHillLoss`,
  `sparseDevSet`, `CesaroRegularityAssumptions`, `share_sub_rpow_eq`, `apeLoss_share_eq`.
* Section `aeexamples` (`ID` and Cobb-Douglas / Pearson $\chi^2$ examples, Section 4):
  `totalShareAbsError`, `indexOfDissimilarity`, `meanIndexOfDissimilarity`,
  `pearsonChiSqDivergence`.

## Formalization Notes

In Section 2 (`Asymptotic_Equivalence.tex:55`, `arXiv:2511.14812v1`), after defining differential
asymptotic equivalence ($\lim_{n \to \infty} (\bar{L}_n - K \bar{\ell}_n) = 0$ a.s. for $K > 0$)
and ratio asymptotic equivalence ($\lim_{n \to \infty} \bar{\ell}_n / \bar{L}_n = K'$ a.s. for
$K' > 0$), the text states without side conditions on $\bar{L}_n$ or $\bar{\ell}_n$ that the two
definitions are equivalent. Without eventual positive lower and finite upper bounds on the loss
averages, neither direction holds even on strictly positive level sequences:

1. If $\bar{L}_n \to 0$ and $\bar{\ell}_n \to 0$ with $\bar{\ell}_n = o(\bar{L}_n)$ (e.g.
   $X_0 = 2, Y_0 = 1$ and $X_i = Y_i = 1$ for $i \ge 1$ under $|u - v|$), differential asymptotic
   equivalence holds whereas $\bar{\ell}_n / \bar{L}_n \to 0$
   (`exists_pos_levels_lossAsymptoticallyEquivalent_not_ratio`).
2. If $\bar{L}_n$ grows exponentially while $(S_{yn}/S_{xn} - c) \bar{L}_n$ diverges (e.g.
   $X_{2k} = Y_{2k} = 2$ and $X_{2k+1} = 1, Y_{2k+1} = 2^{-(k+1)}$ under $|u - v| / v$),
   $\bar{\ell}_n / \bar{L}_n \to 2/3$ whereas $\bar{L}_n - K \bar{\ell}_n$ diverges for every
   $K > 0$ (`exists_pos_levels_lossRatioEquivalent_not_asymptoticallyEquivalent`).

Assuming $\bar{\ell}_n$ (or $\bar{L}_n$) is almost surely eventually bounded away from zero and
infinity restores equivalence with $K' = K^{-1}$
(`isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory
open scoped BigOperators Topology NNReal ENNReal

/-! ### Empirical Partial Sums, Shares, and Level/Share Losses -/

section EmpiricalLosses
variable {Ω : Type*}

/-- Empirical partial sum $\sum_{j=0}^{n-1} X_j(\omega)$ of the first `n` units. -/
def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, X j ω

theorem partialSum_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ j ∈ Finset.range n, X j ω := rfl

@[simp, grind =] theorem partialSum_zero (X : ℕ → Ω → ℝ) (ω : Ω) : partialSum X 0 ω = 0 := by
  simp [partialSum]

@[simp, grind =] theorem partialSum_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X (n + 1) ω = partialSum X n ω + X n ω :=
  Finset.sum_range_succ (fun j ↦ X j ω) n

/-- Nonnegative unit levels have nonnegative partial sums. -/
theorem partialSum_nonneg {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} (hX : ∀ j < n, 0 ≤ X j ω) :
    0 ≤ partialSum X n ω := Finset.sum_nonneg fun j hj ↦ hX j (Finset.mem_range.mp hj)

/-- Each unit below `n` is at most `partialSum X n ω` when the first `n` levels are nonnegative. -/
theorem le_partialSum_of_nonneg {X : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hi : i < n) (hX : ∀ j < n, 0 ≤ X j ω) : X i ω ≤ partialSum X n ω :=
  Finset.single_le_sum (fun j hj ↦ hX j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hi)

/-- Strictly positive levels over a nonempty prefix have a strictly positive partial sum. -/
theorem partialSum_pos_of_pos {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ j < n, 0 < X j ω) : 0 < partialSum X n ω :=
  lt_of_lt_of_le (hX 0 hn) (le_partialSum_of_nonneg hn fun j hj ↦ (hX j hj).le)

/-- Ratio $c_n(\omega) = S_{xn}(\omega) / S_{yn}(\omega)$ of the first-`n` partial sums. -/
def sumRatio (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := partialSum X n ω / partialSum Y n ω

theorem sumRatio_def (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sumRatio X Y n ω = partialSum X n ω / partialSum Y n ω := rfl

@[simp, grind =] theorem sumRatio_zero (X Y : ℕ → Ω → ℝ) (ω : Ω) : sumRatio X Y 0 ω = 0 := by
  simp [sumRatio]

/-- Nonnegative partial sums give a nonnegative sum ratio. -/
theorem sumRatio_nonneg {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hX : 0 ≤ partialSum X n ω) (hY : 0 ≤ partialSum Y n ω) : 0 ≤ sumRatio X Y n ω :=
  div_nonneg hX hY

/-- Strictly positive partial sums give a strictly positive sum ratio. -/
theorem sumRatio_pos {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hX : 0 < partialSum X n ω) (hY : 0 < partialSum Y n ω) : 0 < sumRatio X Y n ω := div_pos hX hY

/-- Inverting `sumRatio X Y n ω` swaps `X` and `Y`. -/
theorem sumRatio_inv (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (sumRatio X Y n ω)⁻¹ = sumRatio Y X n ω := inv_div (partialSum X n ω) (partialSum Y n ω)

/-- For `n ≠ 0`, the ratio of partial sums equals the ratio of sample means. -/
theorem sumRatio_eq_div_div {X Y : ℕ → Ω → ℝ} {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    sumRatio X Y n ω = (partialSum X n ω / (n : ℝ)) / (partialSum Y n ω / (n : ℝ)) := by
  rw [sumRatio, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn)]

/-- Convergence of sample means to $\mu_x$ and $\mu_y \ne 0$ implies `sumRatio` converges to
$\mu_x / \mu_y$. -/
theorem tendsto_sumRatio_of_tendsto_means {X Y : ℕ → Ω → ℝ} {ω : Ω} {μx μy : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx))
    (hy : Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy)) (hμy : μy ≠ 0) :
    Tendsto (fun n : ℕ ↦ sumRatio X Y n ω) atTop (𝓝 (μx / μy)) :=
  (hx.div hy hμy).congr' (by filter_upwards [eventually_ne_atTop 0] with n hn; exact
    (sumRatio_eq_div_div hn ω).symm)

/-- Empirical share $x_i(\omega) = X_i(\omega) / \sum_{j=0}^{n-1} X_j(\omega)$ of unit `i`. -/
def share (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ := X i ω / partialSum X n ω

theorem share_def (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :
    share X n i ω = X i ω / partialSum X n ω := rfl

@[simp, grind =] theorem share_zero_left (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : share X 0 i ω = 0 := by
  simp [share]

/-- A nonnegative unit level over a nonnegative partial sum has nonnegative share. -/
theorem share_nonneg {X : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hi : 0 ≤ X i ω) (hS : 0 ≤ partialSum X n ω) : 0 ≤ share X n i ω := div_nonneg hi hS

/-- A positive unit level over a positive partial sum has positive share. -/
theorem share_pos {X : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hi : 0 < X i ω) (hS : 0 < partialSum X n ω) : 0 < share X n i ω := div_pos hi hS

/-- When the partial sum is nonzero, the first `n` empirical shares sum to `1`. -/
theorem sum_share_eq_one {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} (hS : partialSum X n ω ≠ 0) :
    ∑ i ∈ Finset.range n, share X n i ω = 1 := by
  simp only [share, ← Finset.sum_div, ← partialSum_def, div_self hS]

/-- Each empirical share among the first `n` nonnegative levels with positive total is at most
`1`. -/
theorem share_le_one {X : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hi : i < n) (hX : ∀ j < n, 0 ≤ X j ω) (hS : 0 < partialSum X n ω) : share X n i ω ≤ 1 :=
  (div_le_one hS).mpr (le_partialSum_of_nonneg hi hX)

/-- Any strictly positive unit `i < n` among nonnegative levels has share in $(0, 1]$. -/
theorem share_mem_Ioc {X : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hi : i < n) (hX : ∀ j < n, 0 ≤ X j ω) (hpos : 0 < X i ω) :
    share X n i ω ∈ Set.Ioc (0 : ℝ) 1 :=
  let hS := lt_of_lt_of_le hpos (le_partialSum_of_nonneg hi hX)
  ⟨share_pos hpos hS, share_le_one hi hX hS⟩

/-- The $\ell^1$ distance between two empirical share vectors over nonnegative levels with positive
totals is at most `2`. -/
theorem sum_abs_share_sub_share_le_two {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ j < n, 0 ≤ X j ω) (hY : ∀ j < n, 0 ≤ Y j ω)
    (hSX : 0 < partialSum X n ω) (hSY : 0 < partialSum Y n ω) :
    ∑ i ∈ Finset.range n, |share X n i ω - share Y n i ω| ≤ 2 := by
  calc
    ∑ i ∈ Finset.range n, |share X n i ω - share Y n i ω|
      ≤ ∑ i ∈ Finset.range n, (share X n i ω + share Y n i ω) := Finset.sum_le_sum fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (share_nonneg (hX i hi') hSX.le),
          abs_of_nonneg (share_nonneg (hY i hi') hSY.le)])
    _ = 2 := by
        rw [Finset.sum_add_distrib, sum_share_eq_one hSX.ne', sum_share_eq_one hSY.ne']; norm_num

/-- Total level-based loss $\sum_{i=0}^{n-1} L(X_i(\omega), Y_i(\omega))$. -/
def totalLevelLoss (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, L (X i ω) (Y i ω)

theorem totalLevelLoss_def (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    totalLevelLoss L X Y n ω = ∑ i ∈ Finset.range n, L (X i ω) (Y i ω) := rfl

@[simp, grind =] theorem totalLevelLoss_zero (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    totalLevelLoss L X Y 0 ω = 0 := by simp [totalLevelLoss]

@[simp, grind =] theorem totalLevelLoss_succ (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    totalLevelLoss L X Y (n + 1) ω = totalLevelLoss L X Y n ω + L (X n ω) (Y n ω) :=
  Finset.sum_range_succ (fun i ↦ L (X i ω) (Y i ω)) n

/-- Nonnegativity of unit level losses implies nonnegativity of `totalLevelLoss`. -/
theorem totalLevelLoss_nonneg {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hL : ∀ i < n, 0 ≤ L (X i ω) (Y i ω)) : 0 ≤ totalLevelLoss L X Y n ω :=
  Finset.sum_nonneg fun i hi ↦ hL i (Finset.mem_range.mp hi)

/-- Average level-based loss $\bar{L}_n(\omega) = n^{-1} \sum_{i=0}^{n-1} L(X_i(\omega),
Y_i(\omega))$. -/
def meanLevelLoss (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * totalLevelLoss L X Y n ω

theorem meanLevelLoss_def (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    meanLevelLoss L X Y n ω = (n : ℝ)⁻¹ * totalLevelLoss L X Y n ω := rfl

/-- Division form of `meanLevelLoss`. -/
theorem meanLevelLoss_eq_div (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    meanLevelLoss L X Y n ω = totalLevelLoss L X Y n ω / (n : ℝ) := by
  rw [meanLevelLoss, div_eq_inv_mul]

@[simp, grind =] theorem meanLevelLoss_zero (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    meanLevelLoss L X Y 0 ω = 0 := by simp [meanLevelLoss]

/-- Nonnegativity of unit level losses implies nonnegativity of `meanLevelLoss`. -/
theorem meanLevelLoss_nonneg {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hL : ∀ i < n, 0 ≤ L (X i ω) (Y i ω)) : 0 ≤ meanLevelLoss L X Y n ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (totalLevelLoss_nonneg hL)

/-- Total share-based loss $\sum_{i=0}^{n-1} L(x_i(\omega), y_i(\omega))$. -/
def totalShareLoss (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, L (share X n i ω) (share Y n i ω)

theorem totalShareLoss_def (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    totalShareLoss L X Y n ω = ∑ i ∈ Finset.range n, L (share X n i ω) (share Y n i ω) := rfl

@[simp, grind =] theorem totalShareLoss_zero (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    totalShareLoss L X Y 0 ω = 0 := by simp [totalShareLoss]

/-- Nonnegativity of unit share losses implies nonnegativity of `totalShareLoss`. -/
theorem totalShareLoss_nonneg {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hL : ∀ i < n, 0 ≤ L (share X n i ω) (share Y n i ω)) : 0 ≤ totalShareLoss L X Y n ω :=
  Finset.sum_nonneg fun i hi ↦ hL i (Finset.mem_range.mp hi)

/-- Average share-based loss $\bar{\ell}_n(\omega) = n^{-1} \sum_{i=0}^{n-1} L(x_i(\omega),
y_i(\omega))$. -/
def meanShareLoss (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * totalShareLoss L X Y n ω

theorem meanShareLoss_def (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    meanShareLoss L X Y n ω = (n : ℝ)⁻¹ * totalShareLoss L X Y n ω := rfl

/-- Division form of `meanShareLoss`. -/
theorem meanShareLoss_eq_div (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    meanShareLoss L X Y n ω = totalShareLoss L X Y n ω / (n : ℝ) := by
  rw [meanShareLoss, div_eq_inv_mul]

@[simp, grind =] theorem meanShareLoss_zero (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    meanShareLoss L X Y 0 ω = 0 := by simp [meanShareLoss]

/-- Nonnegativity of unit share losses implies nonnegativity of `meanShareLoss`. -/
theorem meanShareLoss_nonneg {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hL : ∀ i < n, 0 ≤ L (share X n i ω) (share Y n i ω)) : 0 ≤ meanShareLoss L X Y n ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (totalShareLoss_nonneg hL)

end EmpiricalLosses

/-! ### Asymptotic Equivalence Definitions and Sharp Repaired Equivalence -/

section AsymptoticEquivalenceDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Differential asymptotic equivalence of $\bar{L}_n$ and $\bar{\ell}_n$ with scale $K > 0$:
$\bar{L}_n - K \bar{\ell}_n \to 0$ almost everywhere. -/
def IsAsymptoticallyEquivalentWith (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Lbar n ω - K * lbar n ω) atTop (𝓝 0)

theorem isAsymptoticallyEquivalentWith_def (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) (K : ℝ) :
    IsAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      0 < K ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Lbar n ω - K * lbar n ω) atTop (𝓝 0) := Iff.rfl

/-- Differential asymptotic equivalence of $\bar{L}_n$ and $\bar{\ell}_n$ for some $K > 0$. -/
def IsAsymptoticallyEquivalent (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) : Prop :=
  ∃ K : ℝ, IsAsymptoticallyEquivalentWith μ Lbar lbar K

theorem isAsymptoticallyEquivalent_def (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) :
    IsAsymptoticallyEquivalent μ Lbar lbar ↔
      ∃ K : ℝ, IsAsymptoticallyEquivalentWith μ Lbar lbar K := Iff.rfl

/-- Differential asymptotic equivalence of level-based and share-based averages of `L` with scale
$K > 0$. -/
def IsLossAsymptoticallyEquivalentWith (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  IsAsymptoticallyEquivalentWith μ (meanLevelLoss L X Y) (meanShareLoss L X Y) K

theorem isLossAsymptoticallyEquivalentWith_def (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) :
    IsLossAsymptoticallyEquivalentWith μ L X Y K ↔
      IsAsymptoticallyEquivalentWith μ (meanLevelLoss L X Y) (meanShareLoss L X Y) K := Iff.rfl

/-- Differential asymptotic equivalence of level-based and share-based averages of `L` for some
$K > 0$. -/
def IsLossAsymptoticallyEquivalent (μ : Measure Ω) (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) : Prop :=
  ∃ K : ℝ, IsLossAsymptoticallyEquivalentWith μ L X Y K

theorem isLossAsymptoticallyEquivalent_def (μ : Measure Ω) (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) :
    IsLossAsymptoticallyEquivalent μ L X Y ↔
      ∃ K : ℝ, IsLossAsymptoticallyEquivalentWith μ L X Y K := Iff.rfl

theorem isLossAsymptoticallyEquivalent_iff (μ : Measure Ω) (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) :
    IsLossAsymptoticallyEquivalent μ L X Y ↔
      IsAsymptoticallyEquivalent μ (meanLevelLoss L X Y) (meanShareLoss L X Y) := Iff.rfl

/-- Scaled differential asymptotic equivalence of level-based and share-based averages of `L`
with scaling exponent `r` and constant $K > 0$:
$\bar{L}_n - K (n^r \bar{\ell}_n) \to 0$ almost everywhere. -/
def IsScaledLossAsymptoticallyEquivalentWith (μ : Measure Ω) (r : ℝ) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ᵐ ω ∂μ,
    Tendsto (fun n : ℕ ↦ meanLevelLoss L X Y n ω - K * ((n : ℝ) ^ r * meanShareLoss L X Y n ω))
      atTop (𝓝 0)

theorem isScaledLossAsymptoticallyEquivalentWith_def (μ : Measure Ω) (r : ℝ) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) :
    IsScaledLossAsymptoticallyEquivalentWith μ r L X Y K ↔
      0 < K ∧ ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦ meanLevelLoss L X Y n ω - K * ((n : ℝ) ^ r * meanShareLoss L X Y n ω))
          atTop (𝓝 0) := Iff.rfl

/-- Scaled differential asymptotic equivalence of level-based and share-based averages of `L`
with scaling exponent `r` for some $K > 0$. -/
def IsScaledLossAsymptoticallyEquivalent (μ : Measure Ω) (r : ℝ) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) : Prop :=
  ∃ K : ℝ, IsScaledLossAsymptoticallyEquivalentWith μ r L X Y K

theorem isScaledLossAsymptoticallyEquivalent_def (μ : Measure Ω) (r : ℝ) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) :
    IsScaledLossAsymptoticallyEquivalent μ r L X Y ↔
      ∃ K : ℝ, IsScaledLossAsymptoticallyEquivalentWith μ r L X Y K := Iff.rfl

/-- At scaling exponent `r = 0`, `IsScaledLossAsymptoticallyEquivalentWith` coincides with
`IsLossAsymptoticallyEquivalentWith`. -/
@[simp, grind =]
theorem isScaledLossAsymptoticallyEquivalentWith_zero (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) :
    IsScaledLossAsymptoticallyEquivalentWith μ 0 L X Y K ↔
      IsLossAsymptoticallyEquivalentWith μ L X Y K := by
  simp [IsScaledLossAsymptoticallyEquivalentWith, IsLossAsymptoticallyEquivalentWith,
    IsAsymptoticallyEquivalentWith]

/-- At scaling exponent `r = 0`, `IsScaledLossAsymptoticallyEquivalent` coincides with
`IsLossAsymptoticallyEquivalent`. -/
@[simp, grind =]
theorem isScaledLossAsymptoticallyEquivalent_zero (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) :
    IsScaledLossAsymptoticallyEquivalent μ 0 L X Y ↔
      IsLossAsymptoticallyEquivalent μ L X Y := by
  simp [IsScaledLossAsymptoticallyEquivalent, IsLossAsymptoticallyEquivalent]

/-- At scaling exponent `r = 1`, `IsScaledLossAsymptoticallyEquivalentWith` compares
`meanLevelLoss` directly against `K * totalShareLoss`. -/
theorem isScaledLossAsymptoticallyEquivalentWith_one_iff (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) :
    IsScaledLossAsymptoticallyEquivalentWith μ 1 L X Y K ↔
      0 < K ∧ ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦ meanLevelLoss L X Y n ω - K * totalShareLoss L X Y n ω)
          atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun ω ↦ tendsto_congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Real.rpow_one, meanShareLoss_def, mul_inv_cancel_left₀ hn0]

/-- Ratio asymptotic equivalence of $\bar{L}_n$ and $\bar{\ell}_n$ with ratio limit $K > 0$:
$\bar{\ell}_n / \bar{L}_n \to K$ almost everywhere. -/
def IsRatioAsymptoticallyEquivalentWith (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lbar n ω / Lbar n ω) atTop (𝓝 K)

theorem isRatioAsymptoticallyEquivalentWith_def (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) (K : ℝ) :
    IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      0 < K ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lbar n ω / Lbar n ω) atTop (𝓝 K) := Iff.rfl

/-- Ratio asymptotic equivalence of $\bar{L}_n$ and $\bar{\ell}_n$ for some $K > 0$. -/
def IsRatioAsymptoticallyEquivalent (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) : Prop :=
  ∃ K : ℝ, IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K

theorem isRatioAsymptoticallyEquivalent_def (μ : Measure Ω) (Lbar lbar : ℕ → Ω → ℝ) :
    IsRatioAsymptoticallyEquivalent μ Lbar lbar ↔
      ∃ K : ℝ, IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K := Iff.rfl

/-- Ratio asymptotic equivalence of level-based and share-based averages of `L` with ratio limit
$K > 0$. -/
def IsLossRatioAsymptoticallyEquivalentWith (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  IsRatioAsymptoticallyEquivalentWith μ (meanLevelLoss L X Y) (meanShareLoss L X Y) K

theorem isLossRatioAsymptoticallyEquivalentWith_def (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) :
    IsLossRatioAsymptoticallyEquivalentWith μ L X Y K ↔
      IsRatioAsymptoticallyEquivalentWith μ (meanLevelLoss L X Y) (meanShareLoss L X Y) K := Iff.rfl

/-- Ratio asymptotic equivalence of level-based and share-based averages of `L` for some $K > 0$. -/
def IsLossRatioAsymptoticallyEquivalent (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) : Prop := ∃ K : ℝ, IsLossRatioAsymptoticallyEquivalentWith μ L X Y K

theorem isLossRatioAsymptoticallyEquivalent_def (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) : IsLossRatioAsymptoticallyEquivalent μ L X Y ↔
      ∃ K : ℝ, IsLossRatioAsymptoticallyEquivalentWith μ L X Y K := Iff.rfl

theorem isLossRatioAsymptoticallyEquivalent_iff (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) : IsLossRatioAsymptoticallyEquivalent μ L X Y ↔
      IsRatioAsymptoticallyEquivalent μ (meanLevelLoss L X Y) (meanShareLoss L X Y) := Iff.rfl

/-- Because $K > 0$, ratio asymptotic equivalence forces both $\bar{\ell}_n(\omega)$ and
$\bar{L}_n(\omega)$ to be eventually nonzero almost everywhere, ruling out $0 / 0 = 0$ limits. -/
theorem eventually_ne_zero_of_isRatioAsymptoticallyEquivalentWith {μ : Measure Ω}
    {Lbar lbar : ℕ → Ω → ℝ} {K : ℝ} (h : IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, lbar n ω ≠ 0 ∧ Lbar n ω ≠ 0 := by
  rcases h with ⟨hK, hae⟩
  filter_upwards [hae] with ω hω
  filter_upwards [hω.eventually_ne hK.ne'] with n hn
  exact ⟨fun hl ↦ by simp [hl] at hn, fun hL ↦ by simp [hL] at hn⟩

/-- Global asymptotic equivalence with scale $K > 0$: for every unit `i`,
$L(X_i, Y_i) - K L(x_i, y_i) \to 0$ almost everywhere as $n \to \infty$. -/
def IsGloballyAsymptoticallyEquivalentWith (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ i : ℕ, ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ L (X i ω) (Y i ω) - K * L (share X n i ω) (share Y n i ω)) atTop (𝓝 0)

theorem isGloballyAsymptoticallyEquivalentWith_def (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : IsGloballyAsymptoticallyEquivalentWith μ L X Y K ↔
      0 < K ∧ ∀ i : ℕ, ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ L (X i ω) (Y i ω) - K * L (share X n i ω) (share Y n i ω)) atTop
          (𝓝 0) := Iff.rfl

/-- Global asymptotic equivalence for some $K > 0$. -/
def IsGloballyAsymptoticallyEquivalent (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) : Prop := ∃ K : ℝ, IsGloballyAsymptoticallyEquivalentWith μ L X Y K

theorem isGloballyAsymptoticallyEquivalent_def (μ : Measure Ω) (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) : IsGloballyAsymptoticallyEquivalent μ L X Y ↔
      ∃ K : ℝ, IsGloballyAsymptoticallyEquivalentWith μ L X Y K := Iff.rfl

end AsymptoticEquivalenceDefs

section StrongGlobalEquivalence
variable {Ω : Type*}

/-- Strong global asymptotic equivalence with scale $K > 0$: for every `ω` and unit `i`,
$L(X_i(\omega), Y_i(\omega)) - K L(x_i(\omega), y_i(\omega)) \to 0$ as $n \to \infty$. -/
def IsStronglyGloballyAsymptoticallyEquivalentWith (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ (ω : Ω) (i : ℕ),
    Tendsto (fun n ↦ L (X i ω) (Y i ω) - K * L (share X n i ω) (share Y n i ω)) atTop (𝓝 0)

theorem isStronglyGloballyAsymptoticallyEquivalentWith_def (L : ℝ → ℝ → ℝ)
    (X Y : ℕ → Ω → ℝ) (K : ℝ) : IsStronglyGloballyAsymptoticallyEquivalentWith L X Y K ↔
      0 < K ∧ ∀ (ω : Ω) (i : ℕ),
        Tendsto (fun n ↦ L (X i ω) (Y i ω) - K * L (share X n i ω) (share Y n i ω)) atTop
          (𝓝 0) := Iff.rfl

/-- Strong global asymptotic equivalence for some $K > 0$. -/
def IsStronglyGloballyAsymptoticallyEquivalent (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) : Prop :=
  ∃ K : ℝ, IsStronglyGloballyAsymptoticallyEquivalentWith L X Y K

theorem isStronglyGloballyAsymptoticallyEquivalent_def (L : ℝ → ℝ → ℝ) (X Y : ℕ → Ω → ℝ) :
    IsStronglyGloballyAsymptoticallyEquivalent L X Y ↔
      ∃ K : ℝ, IsStronglyGloballyAsymptoticallyEquivalentWith L X Y K := Iff.rfl

/-- Strong global asymptotic equivalence implies global asymptotic equivalence under every
measure. -/
theorem IsStronglyGloballyAsymptoticallyEquivalentWith.isGloballyAsymptoticallyEquivalentWith
    [MeasurableSpace Ω] (μ : Measure Ω) {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ} {K : ℝ}
    (h : IsStronglyGloballyAsymptoticallyEquivalentWith L X Y K) :
    IsGloballyAsymptoticallyEquivalentWith μ L X Y K :=
  ⟨h.1, fun i ↦ Eventually.of_forall fun ω ↦ h.2 ω i⟩

/-- Existential strong global asymptotic equivalence implies global asymptotic equivalence. -/
theorem IsStronglyGloballyAsymptoticallyEquivalent.isGloballyAsymptoticallyEquivalent
    [MeasurableSpace Ω] (μ : Measure Ω) {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ}
    (h : IsStronglyGloballyAsymptoticallyEquivalent L X Y) :
    IsGloballyAsymptoticallyEquivalent μ L X Y :=
  let ⟨K, hK⟩ := h; ⟨K, hK.isGloballyAsymptoticallyEquivalentWith μ⟩

end StrongGlobalEquivalence

section GlobalToCesaroAndSharpRatio
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Global asymptotic equivalence implies Cesàro loss asymptotic equivalence whenever tail averages
above a cutoff index vanish uniformly. -/
theorem IsGloballyAsymptoticallyEquivalentWith.isLossAsymptoticallyEquivalentWith_of_uniform_tail
    {μ : Measure Ω} {L : ℝ → ℝ → ℝ} {X Y : ℕ → Ω → ℝ} {K : ℝ}
    (hglob : IsGloballyAsymptoticallyEquivalentWith μ L X Y K)
    (htail : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).filter (N ≤ ·),
        |L (X i ω) (Y i ω) - K * L (share X n i ω) (share Y n i ω)| < ε) :
    IsLossAsymptoticallyEquivalentWith μ L X Y K := by
  rcases hglob with ⟨hK, hcoord⟩
  refine ⟨hK, ?_⟩
  filter_upwards [ae_all_iff.mpr hcoord, htail] with ω hω hω_tail
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hω_tail (ε / 2) (half_pos hε)
  let d : ℕ → ℕ → ℝ := fun n i ↦ L (X i ω) (Y i ω) - K * L (share X n i ω) (share Y n i ω)
  have hfin_sum : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range r, |d n i|) atTop (𝓝 0) := by
    intro r; induction r with
    | zero => simp
    | succ k ih => simp_rw [Finset.sum_range_succ]; simpa using ih.add (hω k).abs
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hhead : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |d n i| < ε / 2 :=
    (tendsto_order.mp (by simpa using hinv.mul (hfin_sum N))).2 (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hN.and (hhead.and (eventually_ge_atTop N)))
  refine ⟨M, fun n hn ↦ ?_⟩
  rcases hM n hn with ⟨ht_n, hh_n, hnN⟩
  rw [Real.dist_eq, sub_zero]
  have hmean_eq : meanLevelLoss L X Y n ω - K * meanShareLoss L X Y n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d n i := by
    simp only [meanLevelLoss, meanShareLoss, totalLevelLoss, totalShareLoss, d,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hsplit : ∑ i ∈ Finset.range n, d n i =
      (∑ i ∈ Finset.range N, d n i) + ∑ i ∈ (Finset.range n).filter (N ≤ ·), d n i := by
    have hnot : (Finset.range n).filter (fun i ↦ ¬ i < N) = (Finset.range n).filter (N ≤ ·) := by
      ext i; simp [not_lt]
    have hlt_eq : (Finset.range n).filter (· < N) = Finset.range N := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← hlt_eq, ← hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hmean_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), hsplit]
  have htri : |∑ i ∈ Finset.range N, d n i + ∑ i ∈ (Finset.range n).filter (N ≤ ·), d n i| ≤
      (∑ i ∈ Finset.range N, |d n i|) + ∑ i ∈ (Finset.range n).filter (N ≤ ·), |d n i| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _))
  calc
    (n : ℝ)⁻¹ * |∑ i ∈ Finset.range N, d n i + ∑ i ∈ (Finset.range n).filter (N ≤ ·), d n i|
      ≤ (n : ℝ)⁻¹ * ((∑ i ∈ Finset.range N, |d n i|) +
          ∑ i ∈ (Finset.range n).filter (N ≤ ·), |d n i|) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |d n i| +
          (n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).filter (N ≤ ·), |d n i| := by ring
    _ < ε / 2 + ε / 2 := add_lt_add hh_n ht_n
    _ = ε := add_halves ε

private lemma tendsto_sub_mul_iff_tendsto_div {Lseq lseq : ℕ → ℝ} {K c C : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (hl_low : ∀ᶠ n : ℕ in atTop, c ≤ lseq n) (hl_high : ∀ᶠ n : ℕ in atTop, |lseq n| ≤ C) :
    Tendsto (fun n ↦ Lseq n - K * lseq n) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ lseq n / Lseq n) atTop (𝓝 K⁻¹) := by
  constructor
  · intro hdiff
    have hzero : Tendsto (fun n ↦ Lseq n / lseq n - K) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hdiff.abs.div_const c)
      filter_upwards [hl_low] with n hn
      have hl_pos : 0 < lseq n := lt_of_lt_of_le hc hn
      rw [Real.norm_eq_abs, show Lseq n / lseq n - K = (Lseq n - K * lseq n) / lseq n by
        field_simp [hl_pos.ne'], abs_div, abs_of_pos hl_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc hn
    simpa using (by simpa using hzero.add_const K :
      Tendsto (fun n ↦ Lseq n / lseq n) atTop (𝓝 K)).inv₀ hK.ne'
  · intro hratio
    have hzero : Tendsto (fun n ↦ Lseq n / lseq n - K) atTop (𝓝 0) := by
      simpa using (by simpa [inv_div] using hratio.inv₀ (inv_ne_zero hK.ne') :
        Tendsto (fun n ↦ Lseq n / lseq n) atTop (𝓝 K)).sub_const K
    refine squeeze_zero_norm' ?_ (by simpa using hzero.abs.mul_const C)
    filter_upwards [hl_low, hl_high] with n hn_low hn_high
    have hl_ne : lseq n ≠ 0 := (lt_of_lt_of_le hc hn_low).ne'
    rw [Real.norm_eq_abs, show Lseq n - K * lseq n = (Lseq n / lseq n - K) * lseq n by
      field_simp [hl_ne], abs_mul]
    exact mul_le_mul_of_nonneg_left hn_high (abs_nonneg _)

/-- **Sharp Repaired Equivalence Theorem** (`lbar`-bounded form): when $\bar{\ell}_n$ is almost
surely eventually bounded away from `0` and `∞`, differential asymptotic equivalence with scale
$K > 0$ is equivalent to ratio asymptotic equivalence with reciprocal constant $K^{-1}$. -/
theorem isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd
    {μ : Measure Ω} {Lbar lbar : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hbdd : ∀ᵐ ω ∂μ, (∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ lbar n ω) ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, |lbar n ω| ≤ C)) :
    IsAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K⁻¹ := by
  constructor <;> rintro ⟨_, hae⟩
  · refine ⟨inv_pos.mpr hK, ?_⟩
    filter_upwards [hae, hbdd] with ω hω ⟨⟨c, hc, hlow⟩, ⟨C, _, hhigh⟩⟩
    exact (tendsto_sub_mul_iff_tendsto_div hK hc hlow hhigh).mp hω
  · refine ⟨hK, ?_⟩
    filter_upwards [hae, hbdd] with ω hω ⟨⟨c, hc, hlow⟩, ⟨C, _, hhigh⟩⟩
    exact (tendsto_sub_mul_iff_tendsto_div hK hc hlow hhigh).mpr hω

/-- Existential equivalence between differential and ratio asymptotic equivalence when
$\bar{\ell}_n$ is almost surely eventually bounded away from `0` and `∞`. -/
theorem isAsymptoticallyEquivalent_iff_ratio_of_eventually_pos_bdd
    {μ : Measure Ω} {Lbar lbar : ℕ → Ω → ℝ}
    (hbdd : ∀ᵐ ω ∂μ, (∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ lbar n ω) ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, |lbar n ω| ≤ C)) :
    IsAsymptoticallyEquivalent μ Lbar lbar ↔ IsRatioAsymptoticallyEquivalent μ Lbar lbar := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K⁻¹,
    (isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd hK.1 hbdd).mp hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨K⁻¹, ?_⟩⟩
  rwa [isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd (inv_pos.mpr hK.1) hbdd,
    inv_inv]

/-- Symmetric sharp equivalence theorem assuming $\bar{L}_n$ is almost surely eventually bounded
away from `0` and `∞`. -/
theorem isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd_level
    {μ : Measure Ω} {Lbar lbar : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hbdd : ∀ᵐ ω ∂μ, (∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ Lbar n ω) ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, |Lbar n ω| ≤ C)) :
    IsAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K⁻¹ := by
  have hsymm_diff : IsAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      IsAsymptoticallyEquivalentWith μ lbar Lbar K⁻¹ := by
    constructor <;> rintro ⟨_, hae⟩
    · refine ⟨inv_pos.mpr hK, ?_⟩
      filter_upwards [hae] with ω hω
      refine (by simpa using hω.const_mul (-K⁻¹) :
        Tendsto (fun n ↦ -K⁻¹ * (Lbar n ω - K * lbar n ω)) atTop (𝓝 0)).congr fun n ↦ ?_
      field_simp [hK.ne']; ring
    · refine ⟨hK, ?_⟩
      filter_upwards [hae] with ω hω
      refine (by simpa using hω.const_mul (-K) :
        Tendsto (fun n ↦ -K * (lbar n ω - K⁻¹ * Lbar n ω)) atTop (𝓝 0)).congr fun n ↦ ?_
      field_simp [hK.ne']; ring
  have hsymm_ratio : IsRatioAsymptoticallyEquivalentWith μ lbar Lbar K ↔
      IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K⁻¹ := by
    constructor <;> rintro ⟨_, hae⟩
    · refine ⟨inv_pos.mpr hK, ?_⟩
      filter_upwards [hae] with ω hω; simpa [inv_div] using hω.inv₀ hK.ne'
    · refine ⟨hK, ?_⟩
      filter_upwards [hae] with ω hω; simpa [inv_div] using hω.inv₀ (inv_ne_zero hK.ne')
  rw [hsymm_diff, ← hsymm_ratio]
  simpa [inv_inv] using
    isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd (inv_pos.mpr hK) hbdd

/-- Existential equivalence between differential and ratio asymptotic equivalence when $\bar{L}_n$
is almost surely eventually bounded away from `0` and `∞`. -/
theorem isAsymptoticallyEquivalent_iff_ratio_of_eventually_pos_bdd_level
    {μ : Measure Ω} {Lbar lbar : ℕ → Ω → ℝ}
    (hbdd : ∀ᵐ ω ∂μ, (∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ Lbar n ω) ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, |Lbar n ω| ≤ C)) :
    IsAsymptoticallyEquivalent μ Lbar lbar ↔ IsRatioAsymptoticallyEquivalent μ Lbar lbar := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K⁻¹,
    (isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd_level hK.1 hbdd).mp hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨K⁻¹, ?_⟩⟩
  rwa [isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd_level
    (inv_pos.mpr hK.1) hbdd, inv_inv]

private lemma eventually_pos_bdd_of_tendsto_pos {s : ℕ → ℝ} {l : ℝ} (hl : 0 < l)
    (ht : Tendsto s atTop (𝓝 l)) :
    (∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ s n) ∧ (∃ C > 0, ∀ᶠ n : ℕ in atTop, |s n| ≤ C) := by
  refine ⟨⟨l / 2, half_pos hl, (tendsto_order.mp ht).1 (l / 2) (half_lt_self hl) |>.mono
      fun _ h ↦ h.le⟩, ⟨l + 1, by linarith, ?_⟩⟩
  filter_upwards [(tendsto_order.mp ht).1 0 hl,
      (tendsto_order.mp ht).2 (l + 1) (lt_add_one l)] with n hpos hlt
  rw [abs_of_pos hpos]; exact hlt.le

/-- When $\bar{\ell}_n$ converges almost everywhere to a positive finite limit, differential
asymptotic equivalence with scale $K > 0$ is equivalent to ratio asymptotic equivalence with
constant $K^{-1}$. -/
theorem isAsymptoticallyEquivalentWith_iff_ratio_of_ae_tendsto_pos
    {μ : Measure Ω} {Lbar lbar : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hlim : ∀ᵐ ω ∂μ, ∃ l > 0, Tendsto (fun n ↦ lbar n ω) atTop (𝓝 l)) :
    IsAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K⁻¹ := by
  refine isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd hK ?_
  filter_upwards [hlim] with ω ⟨l, hl, ht⟩; exact eventually_pos_bdd_of_tendsto_pos hl ht

/-- When $\bar{L}_n$ converges almost everywhere to a positive finite limit, differential
asymptotic equivalence with scale $K > 0$ is equivalent to ratio asymptotic equivalence with
constant $K^{-1}$. -/
theorem isAsymptoticallyEquivalentWith_iff_ratio_of_ae_tendsto_pos_level
    {μ : Measure Ω} {Lbar lbar : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hlim : ∀ᵐ ω ∂μ, ∃ L₀ > 0, Tendsto (fun n ↦ Lbar n ω) atTop (𝓝 L₀)) :
    IsAsymptoticallyEquivalentWith μ Lbar lbar K ↔
      IsRatioAsymptoticallyEquivalentWith μ Lbar lbar K⁻¹ := by
  refine isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd_level hK ?_
  filter_upwards [hlim] with ω ⟨L₀, hL₀, ht⟩; exact eventually_pos_bdd_of_tendsto_pos hL₀ ht

end GlobalToCesaroAndSharpRatio

/-! ### Weighted Exponentiated Loss Family, Level-Share Identity, and Counterexamples -/

section LossFamilyAndIdentity

/-- Realization-weighted ($X$-weighted) exponentiated difference loss $|u - v|^p w(u)$. -/
def xWeightedLoss (p : ℝ) (w : ℝ → ℝ) (u v : ℝ) : ℝ := |u - v| ^ p * w u
theorem xWeightedLoss_def (p : ℝ) (w : ℝ → ℝ) (u v : ℝ) :
    xWeightedLoss p w u v = |u - v| ^ p * w u := rfl
@[simp, grind =] theorem xWeightedLoss_self {p : ℝ} (hp : 0 < p) (w : ℝ → ℝ) (u : ℝ) :
    xWeightedLoss p w u u = 0 := by simp [xWeightedLoss, Real.zero_rpow hp.ne']

/-- Target-weighted ($Y$-weighted) exponentiated difference loss $|u - v|^p w(v)$. -/
def yWeightedLoss (p : ℝ) (w : ℝ → ℝ) (u v : ℝ) : ℝ := |u - v| ^ p * w v
theorem yWeightedLoss_def (p : ℝ) (w : ℝ → ℝ) (u v : ℝ) :
    yWeightedLoss p w u v = |u - v| ^ p * w v := rfl
@[simp, grind =] theorem yWeightedLoss_self {p : ℝ} (hp : 0 < p) (w : ℝ → ℝ) (v : ℝ) :
    yWeightedLoss p w v v = 0 := by simp [yWeightedLoss, Real.zero_rpow hp.ne']

/-- Target-weighted Cobb-Douglas loss $|u - v|^p v^q$. -/
def cobbDouglasYLoss (p q : ℝ) (u v : ℝ) : ℝ := |u - v| ^ p * v ^ q
theorem cobbDouglasYLoss_def (p q : ℝ) (u v : ℝ) :
    cobbDouglasYLoss p q u v = |u - v| ^ p * v ^ q := rfl
theorem cobbDouglasYLoss_eq_yWeightedLoss (p q u v : ℝ) :
    cobbDouglasYLoss p q u v = yWeightedLoss p (fun y ↦ y ^ q) u v := rfl

/-- Realization-weighted Cobb-Douglas loss $|u - v|^p u^q$. -/
def cobbDouglasXLoss (p q : ℝ) (u v : ℝ) : ℝ := |u - v| ^ p * u ^ q
theorem cobbDouglasXLoss_def (p q : ℝ) (u v : ℝ) :
    cobbDouglasXLoss p q u v = |u - v| ^ p * u ^ q := rfl
theorem cobbDouglasXLoss_eq_xWeightedLoss (p q u v : ℝ) :
    cobbDouglasXLoss p q u v = xWeightedLoss p (fun x ↦ x ^ q) u v := rfl

/-- Absolute-difference loss $|u - v|$. -/
def absDiffLoss (u v : ℝ) : ℝ := |u - v|
theorem absDiffLoss_def (u v : ℝ) : absDiffLoss u v = |u - v| := rfl
@[simp, grind =] theorem absDiffLoss_self (u : ℝ) : absDiffLoss u u = 0 := by simp [absDiffLoss]
theorem absDiffLoss_nonneg (u v : ℝ) : 0 ≤ absDiffLoss u v := abs_nonneg (u - v)
theorem absDiffLoss_eq_xWeightedLoss (u v : ℝ) :
    absDiffLoss u v = xWeightedLoss 1 (fun _ ↦ 1) u v := by simp [absDiffLoss, xWeightedLoss]
theorem absDiffLoss_eq_yWeightedLoss (u v : ℝ) :
    absDiffLoss u v = yWeightedLoss 1 (fun _ ↦ 1) u v := by simp [absDiffLoss, yWeightedLoss]
theorem absDiffLoss_eq_cobbDouglasYLoss (u v : ℝ) :
    absDiffLoss u v = cobbDouglasYLoss 1 0 u v := by simp [absDiffLoss, cobbDouglasYLoss]

/-- Squared-difference (quadratic) loss $|u - v|^2$. -/
def sqDiffLoss (u v : ℝ) : ℝ := |u - v| ^ (2 : ℝ)
theorem sqDiffLoss_def (u v : ℝ) : sqDiffLoss u v = |u - v| ^ (2 : ℝ) := rfl
@[simp, grind =] theorem sqDiffLoss_self (u : ℝ) : sqDiffLoss u u = 0 := by simp [sqDiffLoss]
theorem sqDiffLoss_eq_sq (u v : ℝ) : sqDiffLoss u v = (u - v) ^ 2 := by
  rw [sqDiffLoss, Real.rpow_two, sq_abs]
theorem sqDiffLoss_eq_xWeightedLoss (u v : ℝ) :
    sqDiffLoss u v = xWeightedLoss 2 (fun _ ↦ 1) u v := by simp [sqDiffLoss, xWeightedLoss]
theorem sqDiffLoss_eq_yWeightedLoss (u v : ℝ) :
    sqDiffLoss u v = yWeightedLoss 2 (fun _ ↦ 1) u v := by simp [sqDiffLoss, yWeightedLoss]
theorem sqDiffLoss_eq_cobbDouglasYLoss (u v : ℝ) :
    sqDiffLoss u v = cobbDouglasYLoss 2 0 u v := by simp [sqDiffLoss, cobbDouglasYLoss]

/-- Absolute percentage error (APE) loss $|u - v| / v$. -/
def apeLoss (u v : ℝ) : ℝ := |u - v| / v
theorem apeLoss_def (u v : ℝ) : apeLoss u v = |u - v| / v := rfl
@[simp, grind =] theorem apeLoss_self (v : ℝ) : apeLoss v v = 0 := by simp [apeLoss]
theorem apeLoss_eq_yWeightedLoss (u v : ℝ) :
    apeLoss u v = yWeightedLoss 1 (fun y ↦ 1 / y) u v := by
  simp [apeLoss, yWeightedLoss, div_eq_mul_inv]
theorem apeLoss_eq_cobbDouglasYLoss (u v : ℝ) :
    apeLoss u v = cobbDouglasYLoss 1 (-1) u v := by
  simp [apeLoss, cobbDouglasYLoss, Real.rpow_neg_one, div_eq_mul_inv]

/-- Webster / Sainte-Laguë ($\chi^2$) loss $|u - v|^2 / v$. -/
def websterChiSqLoss (u v : ℝ) : ℝ := |u - v| ^ (2 : ℝ) / v
theorem websterChiSqLoss_def (u v : ℝ) : websterChiSqLoss u v = |u - v| ^ (2 : ℝ) / v := rfl
@[simp, grind =] theorem websterChiSqLoss_self (v : ℝ) : websterChiSqLoss v v = 0 := by
  simp [websterChiSqLoss]
theorem websterChiSqLoss_eq_yWeightedLoss (u v : ℝ) :
    websterChiSqLoss u v = yWeightedLoss 2 (fun y ↦ 1 / y) u v := by
  simp [websterChiSqLoss, yWeightedLoss, div_eq_mul_inv]
theorem websterChiSqLoss_eq_cobbDouglasYLoss (u v : ℝ) :
    websterChiSqLoss u v = cobbDouglasYLoss 2 (-1) u v := by
  simp [websterChiSqLoss, cobbDouglasYLoss, Real.rpow_neg_one, div_eq_mul_inv]

/-- Huntington-Hill / Method of Equal Proportions loss $|u - v|^2 / u$. -/
def huntingtonHillLoss (u v : ℝ) : ℝ := |u - v| ^ (2 : ℝ) / u
theorem huntingtonHillLoss_def (u v : ℝ) : huntingtonHillLoss u v = |u - v| ^ (2 : ℝ) / u := rfl
@[simp, grind =] theorem huntingtonHillLoss_self (u : ℝ) : huntingtonHillLoss u u = 0 := by
  simp [huntingtonHillLoss]
theorem huntingtonHillLoss_eq_xWeightedLoss (u v : ℝ) :
    huntingtonHillLoss u v = xWeightedLoss 2 (fun x ↦ 1 / x) u v := by
  simp [huntingtonHillLoss, xWeightedLoss, div_eq_mul_inv]
theorem huntingtonHillLoss_eq_cobbDouglasXLoss (u v : ℝ) :
    huntingtonHillLoss u v = cobbDouglasXLoss 2 (-1) u v := by
  simp [huntingtonHillLoss, cobbDouglasXLoss, Real.rpow_neg_one, div_eq_mul_inv]

variable {Ω : Type*}

/-- Total Absolute Error of Shares $\sum_{i=0}^{n-1} |x_i - y_i|$. -/
def totalShareAbsError (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := totalShareLoss absDiffLoss X Y n ω
theorem totalShareAbsError_def (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    totalShareAbsError X Y n ω = totalShareLoss absDiffLoss X Y n ω := rfl

/-- Standard Index of Dissimilarity $\frac{1}{2} \sum_{i=0}^{n-1} |x_i - y_i|$. -/
def indexOfDissimilarity (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * totalShareAbsError X Y n ω
theorem indexOfDissimilarity_def (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    indexOfDissimilarity X Y n ω = (1 / 2 : ℝ) * totalShareAbsError X Y n ω := rfl

/-- Per-unit normalized Index of Dissimilarity $\frac{1}{2n} \sum_{i=0}^{n-1} |x_i - y_i|$. -/
def meanIndexOfDissimilarity (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * meanShareLoss absDiffLoss X Y n ω
theorem meanIndexOfDissimilarity_def (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    meanIndexOfDissimilarity X Y n ω = (1 / 2 : ℝ) * meanShareLoss absDiffLoss X Y n ω := rfl

/-- `meanIndexOfDissimilarity` equals `n⁻¹ * indexOfDissimilarity`. -/
theorem meanIndexOfDissimilarity_eq (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    meanIndexOfDissimilarity X Y n ω = (n : ℝ)⁻¹ * indexOfDissimilarity X Y n ω := by
  simp only [meanIndexOfDissimilarity, indexOfDissimilarity, totalShareAbsError, meanShareLoss]
  ring

/-- Pearson $\chi^2$ divergence $\sum_{i=0}^{n-1} |x_i - y_i|^2 / y_i$ on empirical shares. -/
def pearsonChiSqDivergence (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  totalShareLoss websterChiSqLoss X Y n ω
theorem pearsonChiSqDivergence_def (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    pearsonChiSqDivergence X Y n ω = totalShareLoss websterChiSqLoss X Y n ω := rfl

/-- Algebraic difference identity $x_i - y_i = S_{xn}^{-1} (X_i - c_n Y_i)$ when $S_{xn}, S_{yn}$
are nonzero. -/
theorem share_sub_eq {X Y : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hSX : partialSum X n ω ≠ 0) (hSY : partialSum Y n ω ≠ 0) :
    share X n i ω - share Y n i ω =
      (partialSum X n ω)⁻¹ * (X i ω - sumRatio X Y n ω * Y i ω) := by
  simp only [share, sumRatio]; field_simp [hSX, hSY]

/-- Symmetric algebraic difference identity $x_i - y_i = S_{yn}^{-1} ((S_{yn}/S_{xn}) X_i - Y_i)$
when $S_{xn}, S_{yn}$ are nonzero. -/
theorem share_sub_eq_y {X Y : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hSX : partialSum X n ω ≠ 0) (hSY : partialSum Y n ω ≠ 0) :
    share X n i ω - share Y n i ω =
      (partialSum Y n ω)⁻¹ * (sumRatio Y X n ω * X i ω - Y i ω) := by
  simp only [share, sumRatio]; field_simp [hSX, hSY]

/-- **Identity Linking Level and Share Differences**: for $p > 0$ and strictly positive partial
sums $S_{xn}, S_{yn} > 0$, $|x_i - y_i|^p = \frac{1}{S_{xn}^p} |X_i - c_n Y_i|^p$. -/
theorem share_sub_rpow_eq {X Y : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω} {p : ℝ}
    (hp : 0 < p) (hSX : 0 < partialSum X n ω) (hSY : 0 < partialSum Y n ω) :
    |share X n i ω - share Y n i ω| ^ p =
      (1 / (partialSum X n ω) ^ p) * |X i ω - sumRatio X Y n ω * Y i ω| ^ p := by
  rw [share_sub_eq hSX.ne' hSY.ne']
  by_cases h0 : X i ω - sumRatio X Y n ω * Y i ω = 0
  · simp [h0, Real.zero_rpow hp.ne']
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hSX),
      Real.mul_rpow (inv_nonneg.mpr hSX.le) (abs_nonneg _), Real.inv_rpow hSX.le, one_div]

/-- Symmetric $Y$-normalized level-to-share power identity for $p > 0$ and $S_{xn}, S_{yn} > 0$. -/
theorem share_sub_rpow_eq_y {X Y : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω} {p : ℝ}
    (hp : 0 < p) (hSX : 0 < partialSum X n ω) (hSY : 0 < partialSum Y n ω) :
    |share X n i ω - share Y n i ω| ^ p =
      (1 / (partialSum Y n ω) ^ p) * |sumRatio Y X n ω * X i ω - Y i ω| ^ p := by
  rw [abs_sub_comm, share_sub_rpow_eq hp hSY hSX, abs_sub_comm]

/-- Share-level `apeLoss` expressed in terms of the partial-sum ratio and unit level ratio when
$Y_i > 0$ and $S_{xn}, S_{yn} > 0$. -/
theorem apeLoss_share_eq {X Y : ℕ → Ω → ℝ} {n i : ℕ} {ω : Ω}
    (hyi : 0 < Y i ω) (hSX : 0 < partialSum X n ω) (hSY : 0 < partialSum Y n ω) :
    apeLoss (share X n i ω) (share Y n i ω) =
      |(partialSum Y n ω / partialSum X n ω) * (X i ω / Y i ω) - 1| := by
  have hshY : 0 < share Y n i ω := share_pos hyi hSY
  have hsub : share X n i ω - share Y n i ω =
      ((partialSum Y n ω / partialSum X n ω) * (X i ω / Y i ω) - 1) * share Y n i ω := by
    simp only [share]; field_simp [hSX.ne', hSY.ne', hyi.ne']
  rw [apeLoss, hsub, abs_mul, abs_of_pos hshY, mul_div_cancel_right₀ _ hshY.ne']

private def globalWitnessX : ℕ → ℝ | 0 => 3 | 1 => 1 | _ + 2 => 1
private def globalWitnessY : ℕ → ℝ | 0 => 1 | 1 => 3 | _ + 2 => 1

/-- Non-degenerate witness of `IsStronglyGloballyAsymptoticallyEquivalentWith` and
`IsStronglyGloballyAsymptoticallyEquivalent` under `apeLoss` ($K = 1$), with strictly positive
unit levels $X_0 = 3 \ne 1 = Y_0$ and $X_1 = 1 \ne 3 = Y_1$. -/
theorem isStronglyGloballyAsymptoticallyEquivalent_ape :
    ∃ X Y : ℕ → Ω → ℝ,
      (∀ i ω, 0 < X i ω ∧ 0 < Y i ω) ∧
      (∀ ω, 0 < apeLoss (X 0 ω) (Y 0 ω)) ∧
      IsStronglyGloballyAsymptoticallyEquivalentWith apeLoss X Y 1 ∧
      IsStronglyGloballyAsymptoticallyEquivalent apeLoss X Y := by
  let X : ℕ → Ω → ℝ := fun i _ ↦ globalWitnessX i
  let Y : ℕ → Ω → ℝ := fun i _ ↦ globalWitnessY i
  have hpos : ∀ i ω, 0 < X i ω ∧ 0 < Y i ω := fun i _ ↦ by
    match i with | 0 | 1 | _ + 2 => simp [X, Y, globalWitnessX, globalWitnessY]
  have hsum : ∀ m ω, partialSum X (m + 2) ω = (m : ℝ) + 4 ∧
      partialSum Y (m + 2) ω = (m : ℝ) + 4 := fun m _ ↦ by
    induction m with
    | zero => simp [partialSum_succ, X, Y, globalWitnessX, globalWitnessY]; norm_num
    | succ k ih =>
      rw [partialSum_succ X, partialSum_succ Y, ih.1, ih.2]
      simp [X, Y, globalWitnessX, globalWitnessY]; ring
  have hstrong : IsStronglyGloballyAsymptoticallyEquivalentWith apeLoss X Y 1 := by
    refine ⟨zero_lt_one, fun ω i ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2,
      fun n hn ↦ ?_⟩)⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hSX_pos : 0 < partialSum X (m + 2) ω := by rw [(hsum m ω).1]; positivity
    have hSY_pos : 0 < partialSum Y (m + 2) ω := by rw [(hsum m ω).2]; positivity
    dsimp only
    rw [one_mul, apeLoss_share_eq (hpos i ω).2 hSX_pos hSY_pos, (hsum m ω).1, (hsum m ω).2,
      div_self (by positivity : (m : ℝ) + 4 ≠ 0), one_mul, apeLoss_def]
    symm; rw [sub_eq_zero]
    have hy0 : Y i ω ≠ 0 := (hpos i ω).2.ne'
    rw [show X i ω / Y i ω - 1 = (X i ω - Y i ω) / Y i ω by field_simp [hy0],
      abs_div, abs_of_pos (hpos i ω).2]
  exact ⟨X, Y, hpos, fun _ ↦ by simp [apeLoss, X, Y, globalWitnessX, globalWitnessY]; norm_num,
    hstrong, ⟨1, hstrong⟩⟩

end LossFamilyAndIdentity

section Counterexamples

/-- For any real constants `c` and `a`, `c / (m + a)` converges to `0` as $m \to \infty$. -/
theorem tendsto_const_div_nat_add (c a : ℝ) :
    Tendsto (fun m : ℕ ↦ c / ((m : ℝ) + a)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := a))
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp h1)

private lemma tendsto_of_even_odd {u : ℕ → ℝ} {L : ℝ}
    (he : Tendsto (fun m ↦ u (2 * m)) atTop (𝓝 L))
    (ho : Tendsto (fun m ↦ u (2 * m + 1)) atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨Me, hMe⟩ := he ε hε
  obtain ⟨Mo, hMo⟩ := ho ε hε
  refine ⟨2 * max Me Mo + 1, fun n hn ↦ ?_⟩
  have hMe_le : Me ≤ max Me Mo := le_max_left Me Mo
  have hMo_le : Mo ≤ max Me Mo := le_max_right Me Mo
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hMe m (by omega)
  · exact hMo m (by omega)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strictly positive level sequences on any probability space for which differential loss
asymptotic equivalence holds under `absDiffLoss`, whereas ratio loss asymptotic equivalence fails
because $\bar{\ell}_n / \bar{L}_n \to 0$. -/
theorem exists_pos_levels_lossAsymptoticallyEquivalent_not_ratio
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ X Y : ℕ → Ω → ℝ, (∀ i ω, 0 < X i ω ∧ 0 < Y i ω) ∧
      IsLossAsymptoticallyEquivalent μ absDiffLoss X Y ∧
      ¬ IsLossRatioAsymptoticallyEquivalent μ absDiffLoss X Y := by
  let X : ℕ → Ω → ℝ := fun i _ ↦ if i = 0 then 2 else 1
  let Y : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hSX : ∀ m ω, partialSum X (m + 1) ω = (m : ℝ) + 2 := fun m ω ↦ by
    induction m with
    | zero => simp [X]
    | succ m ih => rw [partialSum_succ, ih]; simp [X]; ring
  have hSY : ∀ n ω, partialSum Y n ω = n := fun n _ ↦ by simp [partialSum, Y]
  have htotL : ∀ m ω, totalLevelLoss absDiffLoss X Y (m + 1) ω = 1 := fun m ω ↦ by
    induction m with
    | zero => simp [totalLevelLoss, absDiffLoss, X, Y]; norm_num
    | succ m ih => rw [totalLevelLoss_succ, ih]; simp [absDiffLoss, X, Y]
  refine ⟨X, Y, fun i _ ↦ by by_cases hi : i = 0 <;> simp [X, Y, hi], ?_, ?_⟩
  · have hmeanL : ∀ ω, Tendsto (fun n ↦ meanLevelLoss absDiffLoss X Y n ω) atTop (𝓝 0) := by
      intro ω; rw [← tendsto_add_atTop_iff_nat 1]
      refine (tendsto_const_div_nat_add 1 1).congr fun m ↦ ?_
      rw [meanLevelLoss_eq_div, htotL, Nat.cast_add, Nat.cast_one]
    have hmeanS : ∀ ω, Tendsto (fun n ↦ meanShareLoss absDiffLoss X Y n ω) atTop (𝓝 0) := by
      intro ω; rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (fun _ ↦ meanShareLoss_nonneg fun _ _ ↦ absDiffLoss_nonneg _ _)
        (fun m ↦ ?_) (tendsto_const_div_nat_add 2 1)
      rw [meanShareLoss_eq_div, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right
        (sum_abs_share_sub_share_le_two
          (fun j _ ↦ by by_cases hj : j = 0 <;> simp [X, hj]) (fun _ _ ↦ by simp [Y])
          (by rw [hSX]; positivity) (by rw [hSY]; positivity)) (by positivity)
    exact ⟨1, zero_lt_one, Eventually.of_forall fun ω ↦ by
      simpa using (hmeanL ω).sub ((hmeanS ω).const_mul 1)⟩
  · rintro ⟨K, hK, hae⟩
    have htotS_le : ∀ m ω, totalShareLoss absDiffLoss X Y (m + 1) ω ≤ 2 / ((m : ℝ) + 2) := by
      intro m ω
      have hSX_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hSY_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsum : totalShareLoss absDiffLoss X Y (m + 1) ω =
          |2 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 1)| +
            ∑ _ ∈ Finset.range m, |1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 1)| := by
        cases m with
        | zero =>
          rw [totalShareLoss, Finset.range_one, Finset.sum_singleton, absDiffLoss, share, share,
            hSX 0 ω, hSY 1 ω]; simp [X, Y]
        | succ k =>
          rw [totalShareLoss, Finset.sum_range_succ']
          simp only [absDiffLoss, share, hSX, hSY, X, Y, Nat.succ_ne_zero, ↓reduceIte,
            Nat.cast_add, Nat.cast_one]; ring
      rw [hsum, show 2 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 1) =
          (m : ℝ) / (((m : ℝ) + 2) * ((m : ℝ) + 1)) by field_simp [hSX_pos.ne', hSY_pos.ne']; ring,
        show 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 1) =
          -(1 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) by field_simp [hSX_pos.ne', hSY_pos.ne']; ring,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) (mul_pos hSX_pos hSY_pos).le),
        abs_neg, abs_of_pos (div_pos zero_lt_one (mul_pos hSX_pos hSY_pos)), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul,
        show (m : ℝ) / (((m : ℝ) + 2) * ((m : ℝ) + 1)) +
          (m : ℝ) * (1 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) =
            (2 * (m : ℝ)) / (((m : ℝ) + 2) * ((m : ℝ) + 1)) by ring,
        div_le_div_iff₀ (mul_pos hSX_pos hSY_pos) hSX_pos]
      nlinarith
    have hzero : ∀ ω, Tendsto (fun n ↦
        meanShareLoss absDiffLoss X Y n ω / meanLevelLoss absDiffLoss X Y n ω) atTop (𝓝 0) := by
      intro ω; rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (fun _ ↦ div_nonneg
          (meanShareLoss_nonneg fun _ _ ↦ absDiffLoss_nonneg _ _)
          (meanLevelLoss_nonneg fun _ _ ↦ absDiffLoss_nonneg _ _))
        (fun m ↦ ?_) (tendsto_const_div_nat_add 2 2)
      have hm1 : (((m + 1 : ℕ) : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      rw [meanShareLoss, meanLevelLoss, htotL, mul_one, mul_div_cancel_left₀ _ hm1]
      exact htotS_le m ω
    have hbot : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hae] with ω hω; exact hK.ne' (tendsto_nhds_unique hω (hzero ω))
    rw [ae_iff] at hbot; simp at hbot

private def apeCounterX (i : ℕ) : ℝ := if Even i then 2 else 1
private def apeCounterY (i : ℕ) : ℝ := if Even i then 2 else ((2 : ℝ) ^ (i / 2 + 1))⁻¹

private lemma apeCounterX_pos (i : ℕ) : 0 < apeCounterX i := by
  by_cases hi : Even i <;> simp [apeCounterX, hi]

private lemma apeCounterY_pos (i : ℕ) : 0 < apeCounterY i := by
  by_cases hi : Even i
  · simp [apeCounterY, hi]
  · simp only [apeCounterY, hi, ↓reduceIte]; positivity

private lemma apeCounter_even_odd (k : ℕ) :
    apeCounterX (2 * k) = 2 ∧ apeCounterX (2 * k + 1) = 1 ∧
      apeCounterY (2 * k) = 2 ∧ apeCounterY (2 * k + 1) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [apeCounterX, apeCounterY, hodd, hdiv]

private lemma sum_apeCounter_even (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m), apeCounterX j = 3 * (m : ℝ)) ∧
    (∑ j ∈ Finset.range (2 * m), apeCounterY j = 2 * (m : ℝ) + 1 - (1 / 2 : ℝ) ^ m) ∧
    (∑ j ∈ Finset.range (2 * m), apeLoss (apeCounterX j) (apeCounterY j) =
      (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ihX, ihY, ihL⟩
    rcases apeCounter_even_odd m with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihX, hx0, hx1,
        Nat.cast_add, Nat.cast_one]; ring
    · have hpow : ((2 : ℝ) ^ (m + 1))⁻¹ = (1 / 2 : ℝ) ^ (m + 1) := by rw [one_div, inv_pow]
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihY, hy0, hy1, hpow,
        Nat.cast_add, Nat.cast_one, pow_succ]; ring
    · have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have hterm : apeLoss 1 (((2 : ℝ) ^ (m + 1))⁻¹) = (2 : ℝ) ^ (m + 1) - 1 := by
        rw [apeLoss, div_inv_eq_mul, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)),
          sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne']
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihL, hx0, hy0, hx1, hy1,
        apeLoss_self, hterm, Nat.cast_add, Nat.cast_one, pow_succ]; ring

private lemma sum_apeCounter_weighted_even (m : ℕ) {d : ℝ} (hd0 : (2 / 3 : ℝ) ≤ d) (hd1 : d ≤ 1) :
    ∑ j ∈ Finset.range (2 * m), |d * (apeCounterX j / apeCounterY j) - 1| =
      d * ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases apeCounter_even_odd m with ⟨hx0, hx1, hy0, hy1⟩
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, hx0, hy0, hx1, hy1]
    have hev : |d * ((2 : ℝ) / 2) - 1| = 1 - d := by
      rw [show d * ((2 : ℝ) / 2) - 1 = -(1 - d) by ring, abs_neg, abs_of_nonneg (by linarith)]
    have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le m))
    have hod : |d * (1 / ((2 : ℝ) ^ (m + 1))⁻¹) - 1| = d * (2 : ℝ) ^ (m + 1) - 1 := by
      rw [one_div, inv_inv, abs_of_nonneg (by nlinarith)]
    rw [hev, hod, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Strictly positive level sequences on any probability space for which ratio loss asymptotic
equivalence holds under `apeLoss` (with ratio limit $2 / 3$), whereas differential loss asymptotic
equivalence fails for every $K > 0$. -/
theorem exists_pos_levels_lossRatioEquivalent_not_asymptoticallyEquivalent
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ X Y : ℕ → Ω → ℝ, (∀ i ω, 0 < X i ω ∧ 0 < Y i ω) ∧
      IsLossRatioAsymptoticallyEquivalent μ apeLoss X Y ∧
      ¬ IsLossAsymptoticallyEquivalent μ apeLoss X Y := by
  let X : ℕ → Ω → ℝ := fun i _ ↦ apeCounterX i
  let Y : ℕ → Ω → ℝ := fun i _ ↦ apeCounterY i
  have hd_ev_bds : ∀ m : ℕ, 1 ≤ m → ∀ ω,
      (2 / 3 : ℝ) ≤ partialSum Y (2 * m) ω / partialSum X (2 * m) ω ∧
        partialSum Y (2 * m) ω / partialSum X (2 * m) ω ≤ 1 := fun m hm ω ↦ by
    rw [partialSum_def, partialSum_def, (sum_apeCounter_even m).1, (sum_apeCounter_even m).2.1]
    have hm_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    exact ⟨(le_div_iff₀ hm_pos).mpr (by linarith), (div_le_one hm_pos).mpr (by linarith)⟩
  have hd_od_bds : ∀ m : ℕ, 1 ≤ m → ∀ ω,
      (2 / 3 : ℝ) ≤ partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω ∧
        partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω ≤ 1 := fun m hm ω ↦ by
    rcases apeCounter_even_odd m with ⟨hx0, _, hy0, _⟩
    rw [partialSum_succ, partialSum_succ, partialSum_def, partialSum_def,
      (sum_apeCounter_even m).1, (sum_apeCounter_even m).2.1]
    simp only [X, Y, hx0, hy0]
    have hm_pos : (0 : ℝ) < 3 * (m : ℝ) + 2 := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    exact ⟨(le_div_iff₀ hm_pos).mpr (by linarith), (div_le_one hm_pos).mpr (by linarith)⟩
  have htotS_even : ∀ m : ℕ, 1 ≤ m → ∀ ω, totalShareLoss apeLoss X Y (2 * m) ω =
      (partialSum Y (2 * m) ω / partialSum X (2 * m) ω) *
        ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ)) := fun m hm ω ↦ by
    have hSX : 0 < partialSum X (2 * m) ω := by
      rw [partialSum_def, (sum_apeCounter_even m).1]; positivity
    have hSY : 0 < partialSum Y (2 * m) ω :=
      div_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hd_ev_bds m hm ω).1) |>.resolve_right
        (fun h ↦ absurd h.2 (not_lt_of_gt hSX)) |>.1
    rw [totalShareLoss, Finset.sum_congr rfl fun i _ ↦
      apeLoss_share_eq (apeCounterY_pos i) hSX hSY]
    exact sum_apeCounter_weighted_even m (hd_ev_bds m hm ω).1 (hd_ev_bds m hm ω).2
  have hpow_zero : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hinv_m : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd_even_lim : ∀ ω,
      Tendsto (fun m : ℕ ↦ partialSum Y (2 * m) ω / partialSum X (2 * m) ω) atTop (𝓝 (2 / 3)) := by
    intro ω
    have h1 : Tendsto (fun m : ℕ ↦ 1 - (1 / 2 : ℝ) ^ m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow_zero
    have h2 : Tendsto (fun m : ℕ ↦ (3 : ℝ)⁻¹ * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_m.const_mul (3 : ℝ)⁻¹
    refine (by simpa using (h1.mul h2).const_add (2 / 3 : ℝ) :
        Tendsto (fun m : ℕ ↦ (2 / 3 : ℝ) + (1 - (1 / 2 : ℝ) ^ m) * (3⁻¹ * (m : ℝ)⁻¹)) atTop
          (𝓝 (2 / 3))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [partialSum_def, partialSum_def, (sum_apeCounter_even m).1, (sum_apeCounter_even m).2.1]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]; ring
  have h2m_exp : ∀ m : ℕ, 2 ≤ m → 2 * (m : ℝ) + 2 ≤ (2 : ℝ) ^ (m + 1) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
  refine ⟨X, Y, fun i _ ↦ ⟨apeCounterX_pos i, apeCounterY_pos i⟩, ?_, ?_⟩
  · refine ⟨2 / 3, by norm_num, Eventually.of_forall fun ω ↦ tendsto_of_even_odd ?_ ?_⟩
    · refine (hd_even_lim ω).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hn0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL_eq : totalLevelLoss apeLoss X Y (2 * m) ω = (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) :=
        (sum_apeCounter_even m).2.2
      have hL_pos : 0 < (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) := by
        have := h2m_exp m hm; have : (0 : ℝ) < (m : ℝ) := by positivity
        linarith
      rw [meanShareLoss, meanLevelLoss, mul_div_mul_left _ _ (inv_ne_zero hn0),
        htotS_even m (by omega) ω, hL_eq, mul_div_cancel_right₀ _ hL_pos.ne']
    · have hd_odd_lim :
          Tendsto (fun m : ℕ ↦ partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) atTop
            (𝓝 (2 / 3)) := by
        have hnum : Tendsto (fun m : ℕ ↦ 2 + (3 - (1 / 2 : ℝ) ^ m) * (m : ℝ)⁻¹) atTop (𝓝 2) := by
          have h1 : Tendsto (fun m : ℕ ↦ 3 - (1 / 2 : ℝ) ^ m) atTop (𝓝 3) := by
            simpa using tendsto_const_nhds.sub hpow_zero
          simpa using (h1.mul hinv_m).const_add 2
        have hden : Tendsto (fun m : ℕ ↦ 3 + 2 * (m : ℝ)⁻¹) atTop (𝓝 3) := by
          simpa using (hinv_m.const_mul 2).const_add 3
        refine (by simpa [Pi.div_def] using hnum.div hden (by norm_num) : Tendsto (fun m : ℕ ↦
            (2 + (3 - (1 / 2 : ℝ) ^ m) * (m : ℝ)⁻¹) / (3 + 2 * (m : ℝ)⁻¹)) atTop
              (𝓝 (2 / 3))).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        rcases apeCounter_even_odd m with ⟨hx0, _, hy0, _⟩
        rw [partialSum_succ, partialSum_succ, partialSum_def, partialSum_def,
          (sum_apeCounter_even m).1, (sum_apeCounter_even m).2.1]
        simp only [X, Y, hx0, hy0]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0]; ring
      have hexp_inv : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ))⁻¹) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using hinv_m)
        filter_upwards [eventually_ge_atTop 2] with m hm
        have hpos : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) := by have := h2m_exp m hm; linarith
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hm_pos hpos))]
        exact inv_anti₀ hm_pos hpos
      have hcomb : Tendsto (fun m : ℕ ↦
          partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω +
            (1 - partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) /
              ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ))) atTop (𝓝 (2 / 3)) := by
        have hrem : Tendsto (fun m : ℕ ↦
            (1 - partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) *
              ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ))⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.sub hd_odd_lim).mul hexp_inv
        simpa [div_eq_mul_inv] using hd_odd_lim.add hrem
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with m hm
      rcases apeCounter_even_odd m with ⟨hx0, _, hy0, _⟩
      have hn0 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hSX : 0 < partialSum X (2 * m + 1) ω := by
        rw [partialSum_succ, partialSum_def, (sum_apeCounter_even m).1]
        simp only [X, hx0]; positivity
      have hSY : 0 < partialSum Y (2 * m + 1) ω :=
        div_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hd_od_bds m (by omega) ω).1) |>.resolve_right
          (fun h ↦ absurd h.2 (not_lt_of_gt hSX)) |>.1
      have hL_odd : totalLevelLoss apeLoss X Y (2 * m + 1) ω =
          (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) := by
        rw [totalLevelLoss_succ, totalLevelLoss_def, (sum_apeCounter_even m).2.2]
        simp [X, Y, hx0, hy0]
      have hS_odd : totalShareLoss apeLoss X Y (2 * m + 1) ω =
          (partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) *
            ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ)) +
              (1 - partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) := by
        rw [totalShareLoss, Finset.sum_range_succ,
          Finset.sum_congr rfl fun i _ ↦ apeLoss_share_eq (apeCounterY_pos i) hSX hSY,
          sum_apeCounter_weighted_even m (hd_od_bds m (by omega) ω).1 (hd_od_bds m (by omega) ω).2,
          apeLoss_share_eq (apeCounterY_pos (2 * m)) hSX hSY]
        simp only [X, Y, hx0, hy0]
        have hd1 := (hd_od_bds m (by omega) ω).2
        rw [show (partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) * (2 / 2) - 1 =
          -(1 - partialSum Y (2 * m + 1) ω / partialSum X (2 * m + 1) ω) by ring,
          abs_neg, abs_of_nonneg (by linarith)]
      have hL_pos : 0 < (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) := by
        have := h2m_exp m hm; have : (0 : ℝ) < (m : ℝ) := by positivity
        linarith
      rw [meanShareLoss, meanLevelLoss, mul_div_mul_left _ _ (inv_ne_zero hn0), hS_odd, hL_odd,
        add_div, mul_div_cancel_right₀ _ hL_pos.ne']
  · rintro ⟨K, hK, hae⟩
    have hexp_ge : ∀ m : ℕ, 9 ≤ m → 8 * (m : ℝ) ^ 2 + 2 + (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc
          8 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 + ((k + 1 : ℕ) : ℝ)
            = 8 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + (k : ℝ) + 11 := by push_cast; ring
          _ ≤ 2 * (8 * (k : ℝ) ^ 2 + 2 + (k : ℝ)) := by nlinarith
          _ ≤ 2 * (2 : ℝ) ^ (k + 1) := by linarith
          _ = (2 : ℝ) ^ (k + 1 + 1) := by rw [pow_succ]; ring
    have hL_ge : ∀ m : ℕ, 9 ≤ m → ∀ ω, 4 * (m : ℝ) ≤ meanLevelLoss apeLoss X Y (2 * m) ω := by
      intro m hm ω
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hnum : 8 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) := by
        have := hexp_ge m hm; linarith
      rw [meanLevelLoss, totalLevelLoss, (sum_apeCounter_even m).2.2, Nat.cast_mul, Nat.cast_ofNat]
      calc
        4 * (m : ℝ) = (2 * (m : ℝ))⁻¹ * (8 * (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']; ring
        _ ≤ (2 * (m : ℝ))⁻¹ * ((2 : ℝ) ^ (m + 1) - 2 - (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
    have hfactor : ∀ m : ℕ, 1 ≤ m → ∀ ω,
        meanLevelLoss apeLoss X Y (2 * m) ω - K * meanShareLoss apeLoss X Y (2 * m) ω =
          (1 - K * (partialSum Y (2 * m) ω / partialSum X (2 * m) ω)) *
            meanLevelLoss apeLoss X Y (2 * m) ω := fun m hm ω ↦ by
      have htotL_ev : totalLevelLoss apeLoss X Y (2 * m) ω = (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) :=
        (sum_apeCounter_even m).2.2
      rw [meanLevelLoss, meanShareLoss, htotS_even m hm ω, htotL_ev]; ring
    have hbot : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hae] with ω hω
      have heven : Tendsto (fun m : ℕ ↦
          meanLevelLoss apeLoss X Y (2 * m) ω - K * meanShareLoss apeLoss X Y (2 * m) ω) atTop
            (𝓝 0) :=
        hω.comp (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m two_pos) tendsto_id)
      by_cases hK_eq : K = 3 / 2
      · have hge1 : ∀ m : ℕ, 9 ≤ m → 1 ≤
            |meanLevelLoss apeLoss X Y (2 * m) ω - K * meanShareLoss apeLoss X Y (2 * m) ω| := by
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hLm : 4 * (m : ℝ) ≤ meanLevelLoss apeLoss X Y (2 * m) ω := hL_ge m hm ω
          rw [hfactor m (by omega) ω, hK_eq, partialSum_def, partialSum_def,
            (sum_apeCounter_even m).1, (sum_apeCounter_even m).2.1, abs_mul,
            abs_of_nonneg (by linarith : 0 ≤ meanLevelLoss apeLoss X Y (2 * m) ω)]
          have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
            simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              (by omega : 1 ≤ m)
          rw [show 1 - (3 / 2 : ℝ) * ((2 * (m : ℝ) + 1 - (1 / 2 : ℝ) ^ m) / (3 * (m : ℝ))) =
              -((1 - (1 / 2 : ℝ) ^ m) / (2 * (m : ℝ))) by field_simp [hm_pos.ne']; ring,
            abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
          have hcf : 1 / (4 * (m : ℝ)) ≤ (1 - (1 / 2 : ℝ) ^ m) / (2 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          calc
            (1 : ℝ) = (1 / (4 * (m : ℝ))) * (4 * (m : ℝ)) := by field_simp [hm_pos.ne']
            _ ≤ ((1 - (1 / 2 : ℝ) ^ m) / (2 * (m : ℝ))) * meanLevelLoss apeLoss X Y (2 * m) ω :=
              mul_le_mul hcf hLm (by positivity) (div_nonneg (by linarith) (by positivity))
        have habs0 : Tendsto (fun m : ℕ ↦
            |meanLevelLoss apeLoss X Y (2 * m) ω - K * meanShareLoss apeLoss X Y (2 * m) ω|)
            atTop (𝓝 0) := by simpa using heven.abs
        obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp habs0).2 1 zero_lt_one)
        linarith [hge1 (max M 9) (le_max_right _ _), hM (max M 9) (le_max_left _ _)]
      · have hne : 1 - K * (2 / 3 : ℝ) ≠ 0 := fun h0 ↦ hK_eq (by linarith)
        have hcf_lim : Tendsto (fun m : ℕ ↦
            1 - K * (partialSum Y (2 * m) ω / partialSum X (2 * m) ω)) atTop
              (𝓝 (1 - K * (2 / 3 : ℝ))) :=
          tendsto_const_nhds.sub ((hd_even_lim ω).const_mul K)
        have hL_zero : Tendsto (fun m : ℕ ↦ meanLevelLoss apeLoss X Y (2 * m) ω) atTop (𝓝 0) := by
          have hdiv0 : Tendsto (fun m : ℕ ↦
              (meanLevelLoss apeLoss X Y (2 * m) ω - K * meanShareLoss apeLoss X Y (2 * m) ω) /
                (1 - K * (partialSum Y (2 * m) ω / partialSum X (2 * m) ω))) atTop (𝓝 0) := by
            simpa [Pi.div_def] using heven.div hcf_lim hne
          refine hdiv0.congr' ?_
          filter_upwards [eventually_ge_atTop 1, hcf_lim.eventually_ne hne] with m hm hcf_ne
          rw [hfactor m hm ω, mul_div_cancel_left₀ _ hcf_ne]
        obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hL_zero).2 1 zero_lt_one)
        have hm9 : (9 : ℝ) ≤ ((max M 9 : ℕ) : ℝ) := by exact_mod_cast le_max_right M 9
        linarith [hL_ge (max M 9) (le_max_right _ _) ω, hM (max M 9) (le_max_left _ _)]
    rw [ae_iff] at hbot; simp at hbot

end Counterexamples

/-! ### Weighted Cesàro Regularity Conditions -/

section CesaroRegularity
variable {Ω : Type*}

/-- Finite set $B_n(\omega) = \{i < n : |Y_i(\omega) - c_n(\omega) X_i(\omega)| > \varepsilon_n\}$
of unit indices below `n` whose deviation from proportional scaling exceeds `ε n`. -/
def sparseDevSet (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) : Finset ℕ :=
  (Finset.range n).filter (fun i ↦ ε n < |Y i ω - sumRatio X Y n ω * X i ω|)

theorem sparseDevSet_def (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    sparseDevSet X Y ε n ω =
      (Finset.range n).filter (fun i ↦ ε n < |Y i ω - sumRatio X Y n ω * X i ω|) := rfl

@[simp, grind =] theorem mem_sparseDevSet {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n i : ℕ} {ω : Ω} :
    i ∈ sparseDevSet X Y ε n ω ↔ i < n ∧ ε n < |Y i ω - sumRatio X Y n ω * X i ω| := by
  simp [sparseDevSet]

/-- `sparseDevSet` is a subset of `Finset.range n`. -/
theorem sparseDevSet_subset_range (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    sparseDevSet X Y ε n ω ⊆ Finset.range n := Finset.filter_subset _ _

/-- The cardinality of `sparseDevSet` is at most `n`. -/
theorem card_sparseDevSet_le (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    (sparseDevSet X Y ε n ω).card ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- Any unit `i < n` outside `sparseDevSet` satisfies $|Y_i - c_n X_i| \le \varepsilon_n$. -/
theorem le_eps_of_notMem_sparseDevSet {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n i : ℕ} {ω : Ω}
    (hi : i < n) (hnot : i ∉ sparseDevSet X Y ε n ω) :
    |Y i ω - sumRatio X Y n ω * X i ω| ≤ ε n := by
  rw [mem_sparseDevSet, not_and, not_lt] at hnot; exact hnot hi

variable [MeasurableSpace Ω]

/-- Regularity conditions for weighted Cesàro mean convergence of nonnegative random pairs
$(X_i, Y_i)$, bundling standing nonnegativity and conditions (A1)–(A5). -/
structure CesaroRegularityAssumptions (μ : Measure Ω) (X Y : ℕ → Ω → ℝ) (p : ℝ)
    (w : ℝ → ℝ) (μx μy wbarX wbarY : ℝ) (ε : ℕ → ℝ) : Prop where
  /-- Standing nonnegativity of $(X_i, Y_i)$ almost everywhere. -/
  nonneg : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 ≤ Y i ω
  /-- Positivity of the exponent $p > 0$ in (A1). -/
  pos_p : 0 < p
  /-- Integrability of $|X_i|^p$ and $|Y_i|^p$ for every unit `i` in (A1). -/
  finite_moments : ∀ i : ℕ,
    Integrable (fun ω ↦ |X i ω| ^ p) μ ∧ Integrable (fun ω ↦ |Y i ω| ^ p) μ
  /-- Strict positivity of the weight function $w$ on $(0, 1]$ in (A2). -/
  weight_pos_Ioc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < w u
  /-- Weighted Cesàro boundedness and uniform Cesàro integrability on non-negligible subsets in
  (A2). -/
  cesaro_bdd : ∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂μ,
    (∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (share X n i ω) ≤ M) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (share X n i ω) * (|X i ω| ^ p + |Y i ω| ^ p) ≤ M) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.range n → δ * (n : ℝ) ≤ (A.card : ℝ) →
        (A.card : ℝ)⁻¹ * ∑ i ∈ A, w (share X n i ω) * (|X i ω| ^ p + |Y i ω| ^ p) ≤ C)
  /-- Strictly positive asymptotic mean scales $\mu_x, \mu_y > 0$ in (A3). -/
  pos_means : 0 < μx ∧ 0 < μy
  /-- Almost sure convergence $S_{xn} / n \to \mu_x$ and $S_{yn} / n \to \mu_y$ in (A3). -/
  stable_means : ∀ᵐ ω ∂μ,
    Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
    Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy)
  /-- Borel measurability of the weight function $w$ in (A4). -/
  weight_measurable : Measurable w
  /-- Boundedness of $w$ on $(0, 1]$ in (A4). -/
  weight_bdd_Ioc : ∃ B : ℝ, 0 < B ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1, |w u| ≤ B
  /-- Strict positivity of the Cesàro share-weight limits $\bar{w}_x, \bar{w}_y > 0$ in (A4). -/
  pos_weight_limits : 0 < wbarX ∧ 0 < wbarY
  /-- Almost sure Cesàro convergence of the empirical share weights in (A4). -/
  weight_cesaro : ∀ᵐ ω ∂μ,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (share X n i ω)) atTop (𝓝 wbarX) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (share Y n i ω)) atTop (𝓝 wbarY)
  /-- Monotone nonincreasing deviation thresholds $\varepsilon_n$ in (A5). -/
  eps_antitone : Antitone ε
  /-- Strict positivity $\varepsilon_n > 0$ for all `n` in (A5). -/
  eps_pos : ∀ n : ℕ, 0 < ε n
  /-- Vanishing threshold limit $\varepsilon_n \to 0$ in (A5). -/
  eps_tendsto_zero : Tendsto ε atTop (𝓝 0)
  /-- Asymptotic negligibility $|B_n| / n \to 0$ almost everywhere in (A5). -/
  sparse_deviations : ∀ᵐ ω ∂μ,
    Tendsto (fun n : ℕ ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) atTop (𝓝 0)

/-- Under `CesaroRegularityAssumptions`, `sumRatio X Y n` converges almost everywhere to
$\mu_x / \mu_y$. -/
theorem CesaroRegularityAssumptions.ae_tendsto_sumRatio
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p : ℝ} {w : ℝ → ℝ} {μx μy wbarX wbarY : ℝ} {ε : ℕ → ℝ}
    (h : CesaroRegularityAssumptions μ X Y p w μx μy wbarX wbarY ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sumRatio X Y n ω) atTop (𝓝 (μx / μy)) := by
  filter_upwards [h.stable_means] with ω ⟨hx, hy⟩
  exact tendsto_sumRatio_of_tendsto_means hx hy h.pos_means.2.ne'

/-- Under `CesaroRegularityAssumptions`, both partial sums are almost surely eventually positive. -/
theorem CesaroRegularityAssumptions.ae_eventually_partialSum_pos
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p : ℝ} {w : ℝ → ℝ} {μx μy wbarX wbarY : ℝ} {ε : ℕ → ℝ}
    (h : CesaroRegularityAssumptions μ X Y p w μx μy wbarX wbarY ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, 0 < partialSum X n ω ∧ 0 < partialSum Y n ω := by
  filter_upwards [h.stable_means] with ω ⟨hx, hy⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hx).1 0 h.pos_means.1,
      (tendsto_order.mp hy).1 0 h.pos_means.2] with n hn hx_pos hy_pos
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact ⟨(div_pos_iff_of_pos_right hn').mp hx_pos, (div_pos_iff_of_pos_right hn').mp hy_pos⟩

end CesaroRegularity

end Papers.arxiv_2511_14812
