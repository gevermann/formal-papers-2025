module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian G. Soltes, "QUASAR: An Evolutionary
   Algorithm to Accelerate High-Dimensional Numerical Optimization", arXiv:2511.13843,
   https://arxiv.org/abs/2511.13843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GlobalOptimization.Biogeography.Basic
public import Papers.arxiv_2511_13843.Mutation
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUASAR Rank-Based Crossover and Greedy Selection

Formalization of Sections 2.3–2.4 of Julian G. Soltes, "QUASAR: An Evolutionary Algorithm to
Accelerate High-Dimensional Numerical Optimization" (`arXiv:2511.13843`,
`QUASAR.tex:190–212`), under standard Lean axioms.

## Main declarations

- **Individual fitness ranking (§2.3)**: `indivRank`, `indivRank_def`, `indivRank_apply`,
  `indivRank_bijective`, `rankPerm_indivRank`, `indivRank_rankPerm`, `obj_le_of_indivRank_le`,
  `indivRank_lt_of_obj_lt`, `indivRank_sortedPop_zero_index`, `indivRank_eq_zero_of_strict_min`.
- **Rank-based crossover rate (§2.3)**: `defaultMinCrossoverRate`, `rawCrossoverRate`,
  `crossoverRate`, `indivCrossoverRate`, unit-interval bounds (`rawCrossoverRate_mem_Icc`,
  `crossoverRate_mem_Icc`, `indivCrossoverRate_mem_Icc`), boundary values (`rawCrossoverRate_zero`,
  `rawCrossoverRate_pred`, `crossoverRate_zero`, `crossoverRate_pred`), monotonicity
  (`rawCrossoverRate_antitone`, `rawCrossoverRate_strictAnti`, `crossoverRate_antitone`,
  `indivCrossoverRate_le_of_obj_lt`), mean raw rate (`sum_rawCrossoverRate`,
  `avg_rawCrossoverRate`), and best-individual unit rate
  (`indivCrossoverRate_eq_one_of_strict_min`).
- **Binomial crossover and coordinate inheritance probability (§2.3)**: `binomialCrossover`,
  `binomialCrossover_apply`, `binomialCrossover_self`, `binomialCrossover_one`,
  `binomialCrossover_of_gt`, `binomialCrossover_mem_boxSet`, and `binomialCrossover_coord_prob`.
- **Greedy elitist selection (§2.4)**: `greedySelect`, `greedySelect_apply_lt`,
  `greedySelect_apply_le`, `greedySelect_self`, `obj_greedySelect_eq_min`,
  `obj_greedySelect_le_left`, `obj_greedySelect_le_right`, `obj_greedySelect_lt_iff`,
  `greedySelect_preserves`, and `greedySelect_mem_boxSet`.
- **Non-degenerate benchmark witness (`N = 4, D = 2`)**: concrete population, objective, and
  crossover/selection witness (`witnessObj`, `witnessPop`, `witnessTrial`, `witnessSelected`)
  verifying nontrivial rank assignment, rank-based crossover rates from `1` down to `33 / 100`,
  box-feasibility preservation, and strict objective improvement.

## Source correspondence

- `QUASAR.tex:190–206` (§2.3 Crossover): `indivRank`, `defaultMinCrossoverRate`,
  `rawCrossoverRate`, `crossoverRate`, `indivCrossoverRate`, `binomialCrossover`, and
  `binomialCrossover_coord_prob`.
- `QUASAR.tex:208–212` (§2.4 Selection): `greedySelect` and its elitist objective-improvement
  and invariance properties.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory PaperLib Set

namespace Papers.arxiv_2511_13843

/-! ### 1. Individual Fitness Ranking (§2.3) -/

section IndividualRank

variable {D N : ℕ}

/-- Zero-based fitness rank of individual `i` in population `pop` under objective `f`, defined as
the inverse of the stable sorting permutation `Optimization.Biogeography.rankPerm f pop` so that
rank `0` corresponds to the lowest objective value (`QUASAR.tex:193`). -/
noncomputable def indivRank (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) : Fin N :=
  (Optimization.Biogeography.rankPerm f pop).symm i

/-- Definitional equality for `indivRank`. -/
lemma indivRank_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    indivRank f pop = fun i ↦ (Optimization.Biogeography.rankPerm f pop).symm i := rfl

/-- Pointwise evaluation of `indivRank`. -/
@[simp, grind =]
lemma indivRank_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    indivRank f pop i = (Optimization.Biogeography.rankPerm f pop).symm i := rfl

/-- The fitness-ranking map `indivRank f pop` is a bijection on `Fin N`. -/
theorem indivRank_bijective (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) : Function.Bijective (indivRank f pop) :=
  (Optimization.Biogeography.rankPerm f pop).symm.bijective

/-- Applying `rankPerm f pop` to `indivRank f pop i` recovers the individual index `i`. -/
theorem rankPerm_indivRank (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    Optimization.Biogeography.rankPerm f pop (indivRank f pop i) = i :=
  (Optimization.Biogeography.rankPerm f pop).apply_symm_apply i

/-- Applying `indivRank f pop` to `rankPerm f pop r` recovers the rank `r`. -/
theorem indivRank_rankPerm (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) (r : Fin N) :
    indivRank f pop (Optimization.Biogeography.rankPerm f pop r) = r :=
  (Optimization.Biogeography.rankPerm f pop).symm_apply_apply r

/-- Smaller individual rank implies objective value less than or equal to larger rank. -/
theorem obj_le_of_indivRank_le {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {pop : Fin N → EuclideanSpace ℝ (Fin D)} {i j : Fin N}
    (hij : indivRank f pop i ≤ indivRank f pop j) : f (pop i) ≤ f (pop j) := by
  have hmono := Optimization.Biogeography.monotone_cost_rankPerm f pop hij
  simpa using hmono

/-- Strictly better objective value forces strictly smaller individual rank. -/
theorem indivRank_lt_of_obj_lt {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {pop : Fin N → EuclideanSpace ℝ (Fin D)} {i j : Fin N} (hij : f (pop i) < f (pop j)) :
    indivRank f pop i < indivRank f pop j := by
  by_contra hnot
  exact (not_le_of_gt hij) (obj_le_of_indivRank_le (not_lt.mp hnot))

/-- The index at sorted position `0` has individual rank `0`. -/
theorem indivRank_sortedPop_zero_index [NeZero N] (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    indivRank f pop (Optimization.Biogeography.rankPerm f pop 0) = 0 :=
  indivRank_rankPerm f pop 0

/-- A strict global minimizer in the population uniquely receives individual rank `0`. -/
theorem indivRank_eq_zero_of_strict_min [NeZero N] {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {pop : Fin N → EuclideanSpace ℝ (Fin D)} {i : Fin N}
    (hmin : ∀ j ≠ i, f (pop i) < f (pop j)) : indivRank f pop i = 0 := by
  let bestIdx : Fin N := Optimization.Biogeography.rankPerm f pop 0
  by_cases hbi : bestIdx = i
  · rw [← hbi]
    exact indivRank_sortedPop_zero_index f pop
  · have hlt : indivRank f pop i < indivRank f pop bestIdx :=
      indivRank_lt_of_obj_lt (hmin bestIdx hbi)
    rw [indivRank_sortedPop_zero_index] at hlt
    exact False.elim (Fin.not_lt_zero _ hlt)

end IndividualRank

/-! ### 2. Rank-Based Crossover Rate (§2.3) -/

section CrossoverRate

/-- Default lower cap `0.33` on the rank-based crossover rate (`QUASAR.tex:200`). -/
noncomputable def defaultMinCrossoverRate : ℝ := 33 / 100

/-- Definitional equality for `defaultMinCrossoverRate`. -/
theorem defaultMinCrossoverRate_def : defaultMinCrossoverRate = 33 / 100 := rfl

/-- Raw rank-based crossover rate `(N - 1 - r) / (N - 1)` for population size `N` and zero-based
rank `r` (`QUASAR.tex:196`). -/
noncomputable def rawCrossoverRate (N r : ℕ) : ℝ :=
  ((N : ℝ) - 1 - (r : ℝ)) / ((N : ℝ) - 1)

/-- Definitional equality for `rawCrossoverRate`. -/
theorem rawCrossoverRate_def (N r : ℕ) :
    rawCrossoverRate N r = ((N : ℝ) - 1 - (r : ℝ)) / ((N : ℝ) - 1) := rfl

/-- Capped dynamic crossover rate `max (rawCrossoverRate N r) defaultMinCrossoverRate`
(`QUASAR.tex:200`). -/
noncomputable def crossoverRate (N r : ℕ) : ℝ :=
  max (rawCrossoverRate N r) defaultMinCrossoverRate

/-- Definitional equality for `crossoverRate`. -/
theorem crossoverRate_def (N r : ℕ) :
    crossoverRate N r = max (rawCrossoverRate N r) defaultMinCrossoverRate := rfl

/-- Dynamic crossover rate assigned to individual `i` in population `pop` under objective `f`. -/
noncomputable def indivCrossoverRate {D N : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) : ℝ :=
  crossoverRate N (indivRank f pop i).val

/-- Definitional equality for `indivCrossoverRate`. -/
lemma indivCrossoverRate_def {D N : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    indivCrossoverRate f pop = fun i ↦ crossoverRate N (indivRank f pop i).val := rfl

/-- Pointwise evaluation of `indivCrossoverRate`. -/
@[simp, grind =]
lemma indivCrossoverRate_apply {D N : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    indivCrossoverRate f pop i = crossoverRate N (indivRank f pop i).val := rfl

private lemma denom_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma sum_range_nat_cast (N : ℕ) :
    (∑ r ∈ Finset.range N, (r : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- At rank `0`, the raw crossover rate equals `1` whenever `2 ≤ N`. -/
theorem rawCrossoverRate_zero {N : ℕ} (hN : 2 ≤ N) : rawCrossoverRate N 0 = 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := denom_pos_of_two_le hN
  rw [rawCrossoverRate_def]
  simp [hpos.ne']

/-- At the worst rank `N - 1`, the raw crossover rate equals `0` whenever `2 ≤ N`. -/
theorem rawCrossoverRate_pred {N : ℕ} (hN : 2 ≤ N) : rawCrossoverRate N (N - 1) = 0 := by
  rw [rawCrossoverRate_def, Nat.cast_sub (by omega), Nat.cast_one, sub_self, zero_div]

/-- For `2 ≤ N` and `r < N`, `rawCrossoverRate N r` lies in `[0, 1]`. -/
theorem rawCrossoverRate_mem_Icc {N r : ℕ} (hN : 2 ≤ N) (hr : r < N) :
    rawCrossoverRate N r ∈ Icc 0 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := denom_pos_of_two_le hN
  have hr_le : (r : ℝ) ≤ (N : ℝ) - 1 := by
    have : r ≤ N - 1 := Nat.le_pred_of_lt hr
    have := (Nat.cast_le (α := ℝ)).mpr this
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [rawCrossoverRate_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hr_le) hpos.le,
    (div_le_one hpos).mpr (sub_le_self _ hr_nn)⟩

/-- For `2 ≤ N`, `rawCrossoverRate N` is antitone in rank `r`. -/
theorem rawCrossoverRate_antitone {N : ℕ} (hN : 2 ≤ N) : Antitone (rawCrossoverRate N) := by
  intro r₁ r₂ hr
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := denom_pos_of_two_le hN
  have hr_cast : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
  rw [rawCrossoverRate_def, rawCrossoverRate_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hr_cast _) hpos.le

/-- For `2 ≤ N`, `rawCrossoverRate N` is strictly antitone in rank `r`. -/
theorem rawCrossoverRate_strictAnti {N : ℕ} (hN : 2 ≤ N) : StrictAnti (rawCrossoverRate N) := by
  intro r₁ r₂ hr
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := denom_pos_of_two_le hN
  have hr_cast : (r₁ : ℝ) < (r₂ : ℝ) := Nat.cast_lt.mpr hr
  rw [rawCrossoverRate_def, rawCrossoverRate_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_left hr_cast _) hpos

/-- Sum of `rawCrossoverRate N r` over all ranks `r : Fin N` equals `N / 2` for `2 ≤ N`. -/
theorem sum_rawCrossoverRate {N : ℕ} (hN : 2 ≤ N) :
    ∑ r : Fin N, rawCrossoverRate N r = (N : ℝ) / 2 := by
  have hne : (N : ℝ) - 1 ≠ 0 := (denom_pos_of_two_le hN).ne'
  simp only [rawCrossoverRate_def, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range,
    sum_range_nat_cast]
  field_simp
  ring

/-- Population mean of the raw crossover rate across all ranks equals `1 / 2` for `2 ≤ N`. -/
theorem avg_rawCrossoverRate {N : ℕ} (hN : 2 ≤ N) :
    (∑ r : Fin N, rawCrossoverRate N r) / (N : ℝ) = 1 / 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_rawCrossoverRate hN]
  field_simp

/-- At rank `0`, the capped crossover rate equals `1` whenever `2 ≤ N`. -/
theorem crossoverRate_zero {N : ℕ} (hN : 2 ≤ N) : crossoverRate N 0 = 1 := by
  rw [crossoverRate_def, rawCrossoverRate_zero hN, defaultMinCrossoverRate_def]
  norm_num

/-- At the worst rank `N - 1`, the capped crossover rate equals `33 / 100` whenever `2 ≤ N`. -/
theorem crossoverRate_pred {N : ℕ} (hN : 2 ≤ N) : crossoverRate N (N - 1) = 33 / 100 := by
  rw [crossoverRate_def, rawCrossoverRate_pred hN, defaultMinCrossoverRate_def]
  norm_num

/-- For `2 ≤ N` and `r < N`, `crossoverRate N r` lies in `[33 / 100, 1]`. -/
theorem crossoverRate_mem_Icc {N r : ℕ} (hN : 2 ≤ N) (hr : r < N) :
    crossoverRate N r ∈ Icc (33 / 100) 1 := by
  have hraw := rawCrossoverRate_mem_Icc hN hr
  rw [crossoverRate_def, defaultMinCrossoverRate_def]
  exact ⟨le_max_right _ _, max_le hraw.2 (by norm_num)⟩

/-- For `2 ≤ N`, every individual's crossover rate lies in `[33 / 100, 1]`. -/
theorem indivCrossoverRate_mem_Icc {D N : ℕ} (hN : 2 ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    indivCrossoverRate f pop i ∈ Icc (33 / 100) 1 :=
  crossoverRate_mem_Icc hN (indivRank f pop i).isLt

/-- For `2 ≤ N`, `crossoverRate N` is antitone in rank `r`. -/
theorem crossoverRate_antitone {N : ℕ} (hN : 2 ≤ N) : Antitone (crossoverRate N) :=
  fun _ _ hr ↦ max_le_max_right _ (rawCrossoverRate_antitone hN hr)

/-- Worse objective value yields crossover rate less than or equal to better objective value. -/
theorem indivCrossoverRate_le_of_obj_lt {D N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {pop : Fin N → EuclideanSpace ℝ (Fin D)} {i j : Fin N}
    (hij : f (pop i) < f (pop j)) :
    indivCrossoverRate f pop j ≤ indivCrossoverRate f pop i := by
  have hlt : indivRank f pop i < indivRank f pop j := indivRank_lt_of_obj_lt hij
  exact crossoverRate_antitone hN (Fin.val_le_of_le hlt.le)

/-- A strict global minimizer in a population of size `2 ≤ N` receives crossover rate `1`. -/
theorem indivCrossoverRate_eq_one_of_strict_min {D N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {pop : Fin N → EuclideanSpace ℝ (Fin D)} {i : Fin N}
    (hmin : ∀ j ≠ i, f (pop i) < f (pop j)) : indivCrossoverRate f pop i = 1 := by
  have : NeZero N := ⟨by omega⟩
  rw [indivCrossoverRate_apply, indivRank_eq_zero_of_strict_min hmin, Fin.val_zero]
  exact crossoverRate_zero hN

end CrossoverRate

/-! ### 3. Binomial Crossover and Coordinate Probability (§2.3) -/

section BinomialCrossover

variable {D : ℕ}

/-- Component-wise binomial crossover between target vector `x` and mutant vector `v` using
crossover rate `cr` and uniform draw vector `u : Fin D → ℝ` (`QUASAR.tex:205`). -/
noncomputable def binomialCrossover (x v : EuclideanSpace ℝ (Fin D)) (cr : ℝ)
    (u : Fin D → ℝ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun n ↦ if u n ≤ cr then v n else x n)

/-- Definitional equality for `binomialCrossover`. -/
theorem binomialCrossover_def (x v : EuclideanSpace ℝ (Fin D)) (cr : ℝ) (u : Fin D → ℝ) :
    binomialCrossover x v cr u = WithLp.toLp 2 (fun n ↦ if u n ≤ cr then v n else x n) := rfl

/-- Coordinatewise evaluation of `binomialCrossover`. -/
@[simp, grind =]
theorem binomialCrossover_apply (x v : EuclideanSpace ℝ (Fin D)) (cr : ℝ) (u : Fin D → ℝ)
    (n : Fin D) : binomialCrossover x v cr u n = if u n ≤ cr then v n else x n := rfl

/-- Binomial crossover of a vector `x` with itself returns `x`. -/
@[simp]
theorem binomialCrossover_self (x : EuclideanSpace ℝ (Fin D)) (cr : ℝ) (u : Fin D → ℝ) :
    binomialCrossover x x cr u = x := by
  ext n
  simp

/-- When `cr = 1` and all draws satisfy `u n ≤ 1`, binomial crossover yields the mutant `v`. -/
theorem binomialCrossover_one {x v : EuclideanSpace ℝ (Fin D)} {u : Fin D → ℝ}
    (hu : ∀ n, u n ≤ 1) : binomialCrossover x v 1 u = v := by
  ext n
  simp [hu n]

/-- When all draws exceed `cr`, binomial crossover leaves the target vector `x` unchanged. -/
theorem binomialCrossover_of_gt {x v : EuclideanSpace ℝ (Fin D)} {cr : ℝ} {u : Fin D → ℝ}
    (hu : ∀ n, cr < u n) : binomialCrossover x v cr u = x := by
  ext n
  simp [not_le.mpr (hu n)]

/-- Binomial crossover preserves membership in any coordinate search box `boxSet bLow bHigh`. -/
theorem binomialCrossover_mem_boxSet {bLow bHigh : Fin D → ℝ}
    {x v : EuclideanSpace ℝ (Fin D)} (hx : x ∈ boxSet bLow bHigh) (hv : v ∈ boxSet bLow bHigh)
    (cr : ℝ) (u : Fin D → ℝ) : binomialCrossover x v cr u ∈ boxSet bLow bHigh := by
  rw [mem_boxSet_iff] at hx hv ⊢
  intro n
  rw [binomialCrossover_apply]
  split_ifs
  · exact hv n
  · exact hx n

/-- Under the standard uniform distribution on `(0, 1]`, the probability that a coordinate draw
satisfies `r ≤ cr` equals `ENNReal.ofReal cr` for any `cr ∈ [0, 1]`. -/
theorem binomialCrossover_coord_prob {cr : ℝ} (hcr : cr ∈ Icc 0 1) :
    (TauCeti.Probability.uniformMeasure 0 1) {r : ℝ | r ≤ cr} = ENNReal.ofReal cr := by
  have hinter : {r : ℝ | r ≤ cr} ∩ Ioc 0 1 = Ioc 0 cr := by
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hrcr, hr0, _⟩
      exact ⟨hr0, hrcr⟩
    · rintro ⟨hr0, hrcr⟩
      exact ⟨hrcr, hr0, hrcr.trans hcr.2⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  simp

end BinomialCrossover

/-! ### 4. Greedy Elitist Selection (§2.4) -/

section GreedySelection

variable {D : ℕ}

/-- Greedy elitist selection between target vector `x` and trial vector `u` under objective `f`,
accepting `u` only on strict objective improvement `f u < f x` (`QUASAR.tex:211`). -/
noncomputable def greedySelect (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x u : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  if f u < f x then u else x

/-- Definitional equality for `greedySelect`. -/
theorem greedySelect_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x u : EuclideanSpace ℝ (Fin D)) :
    greedySelect f x u = if f u < f x then u else x := rfl

/-- When the trial vector strictly improves the objective, `greedySelect` returns `u`. -/
theorem greedySelect_apply_lt {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x u : EuclideanSpace ℝ (Fin D)} (h : f u < f x) : greedySelect f x u = u := by
  simp [greedySelect_def, h]

/-- When `f x ≤ f u`, `greedySelect` retains the current vector `x`. -/
theorem greedySelect_apply_le {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x u : EuclideanSpace ℝ (Fin D)} (h : f x ≤ f u) : greedySelect f x u = x := by
  simp [greedySelect_def, not_lt.mpr h]

/-- Greedy selection between a vector and itself returns that vector. -/
@[simp]
theorem greedySelect_self (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    greedySelect f x x = x := by
  simp [greedySelect_def]

/-- Objective value after greedy selection equals `min (f u) (f x)`. -/
theorem obj_greedySelect_eq_min (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x u : EuclideanSpace ℝ (Fin D)) : f (greedySelect f x u) = min (f u) (f x) := by
  rw [greedySelect_def]
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

/-- Greedy selection never increases the objective relative to the target vector `x`. -/
theorem obj_greedySelect_le_left (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x u : EuclideanSpace ℝ (Fin D)) : f (greedySelect f x u) ≤ f x := by
  rw [obj_greedySelect_eq_min f x u]
  exact min_le_right _ _

/-- Greedy selection achieves objective value at most that of the trial vector `u`. -/
theorem obj_greedySelect_le_right (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x u : EuclideanSpace ℝ (Fin D)) : f (greedySelect f x u) ≤ f u := by
  rw [obj_greedySelect_eq_min f x u]
  exact min_le_left _ _

/-- Greedy selection strictly improves upon `x` if and only if `u` strictly improves upon `x`. -/
theorem obj_greedySelect_lt_iff (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x u : EuclideanSpace ℝ (Fin D)) : f (greedySelect f x u) < f x ↔ f u < f x := by
  rw [obj_greedySelect_eq_min f x u, min_lt_iff]
  simp

/-- Greedy selection preserves any predicate `P` satisfied by both `x` and `u`. -/
theorem greedySelect_preserves {P : EuclideanSpace ℝ (Fin D) → Prop}
    (f : EuclideanSpace ℝ (Fin D) → ℝ) {x u : EuclideanSpace ℝ (Fin D)}
    (hx : P x) (hu : P u) : P (greedySelect f x u) := by
  rw [greedySelect_def]
  split_ifs
  · exact hu
  · exact hx

/-- Greedy selection preserves membership in any coordinate search box `boxSet bLow bHigh`. -/
theorem greedySelect_mem_boxSet {bLow bHigh : Fin D → ℝ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {x u : EuclideanSpace ℝ (Fin D)} (hx : x ∈ boxSet bLow bHigh) (hu : u ∈ boxSet bLow bHigh) :
    greedySelect f x u ∈ boxSet bLow bHigh :=
  greedySelect_preserves f hx hu

end GreedySelection

/-! ### 5. Concrete Non-Degenerate Witness (`N = 4, D = 2`) -/

section ConcreteWitness

/-- Quadratic benchmark objective `f(x) = x₀² + x₁²` on `ℝ²` for the `N = 4, D = 2` witness. -/
noncomputable def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2

/-- Symmetric coordinate lower bound `-5` on `Fin 2`. -/
noncomputable def witnessBLow : Fin 2 → ℝ := fun _ ↦ -5

/-- Symmetric coordinate upper bound `5` on `Fin 2`. -/
noncomputable def witnessBHigh : Fin 2 → ℝ := fun _ ↦ 5

/-- Four-individual population in `ℝ²` with scrambled objective values `25, 1, 4, 9`. -/
noncomputable def witnessPop : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[3, 4]
  | 1 => !₂[1, 0]
  | 2 => !₂[0, 2]
  | 3 => !₂[-3, 0]

/-- Mutant donor vector `!₂[0, 1]` inside `[-5, 5]²`. -/
noncomputable def witnessMutant : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Coordinatewise uniform draw vector `[1 / 5, 4 / 5]` crossing the threshold `33 / 100`. -/
noncomputable def witnessUniformDraw : Fin 2 → ℝ
  | 0 => 1 / 5
  | 1 => 4 / 5

/-- Trial vector generated from `witnessPop 0` and `witnessMutant` at `indivCrossoverRate 0`. -/
noncomputable def witnessTrial : EuclideanSpace ℝ (Fin 2) :=
  binomialCrossover (witnessPop 0) witnessMutant
    (indivCrossoverRate witnessObj witnessPop 0) witnessUniformDraw

/-- Selected vector obtained by greedy selection between `witnessPop 0` and `witnessTrial`. -/
noncomputable def witnessSelected : EuclideanSpace ℝ (Fin 2) :=
  greedySelect witnessObj (witnessPop 0) witnessTrial

private def witnessOrderPerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma witnessObj_pop_values :
    witnessObj (witnessPop 0) = 25 ∧
      witnessObj (witnessPop 1) = 1 ∧
      witnessObj (witnessPop 2) = 4 ∧
      witnessObj (witnessPop 3) = 9 := by
  simp only [witnessObj, witnessPop, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma witnessRankPerm_eq :
    Optimization.Biogeography.rankPerm witnessObj witnessPop = witnessOrderPerm := by
  refine Optimization.Biogeography.rankPerm_eq_of_strictMono ?_
  intro a b hab
  have hvals := witnessObj_pop_values
  fin_cases a <;> fin_cases b <;>
    simp_all [witnessOrderPerm, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num at *

/-- Exact individual ranks for the `N = 4, D = 2` witness population:
`rank 1 = 0`, `rank 2 = 1`, `rank 3 = 2`, `rank 0 = 3`. -/
theorem witness_indivRank_values :
    indivRank witnessObj witnessPop 1 = 0 ∧
      indivRank witnessObj witnessPop 2 = 1 ∧
      indivRank witnessObj witnessPop 3 = 2 ∧
      indivRank witnessObj witnessPop 0 = 3 := by
  simp only [indivRank_apply, witnessRankPerm_eq]
  decide

/-- Exact rank-based crossover rates for the `N = 4, D = 2` witness population, decreasing from
`1` at rank `0` through `2 / 3` and `1 / 3` down to the floor `33 / 100` at rank `3`. -/
theorem witness_indivCrossoverRate_values :
    indivCrossoverRate witnessObj witnessPop 1 = 1 ∧
      indivCrossoverRate witnessObj witnessPop 2 = 2 / 3 ∧
      indivCrossoverRate witnessObj witnessPop 3 = 1 / 3 ∧
      indivCrossoverRate witnessObj witnessPop 0 = 33 / 100 := by
  have hr := witness_indivRank_values
  simp only [indivCrossoverRate_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
    crossoverRate_def, rawCrossoverRate_def, defaultMinCrossoverRate_def]
  norm_num

/-- Every individual of `witnessPop` as well as `witnessMutant` lies in `boxSet witnessBLow
witnessBHigh`. -/
theorem witness_pop_and_mutant_mem_boxSet :
    (∀ i, witnessPop i ∈ boxSet witnessBLow witnessBHigh) ∧
      witnessMutant ∈ boxSet witnessBLow witnessBHigh := by
  constructor
  · intro i
    rw [mem_boxSet_iff]
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [witnessPop, witnessBLow, witnessBHigh] <;> norm_num
  · rw [mem_boxSet_iff]
    intro k
    fin_cases k
    · simp [witnessMutant, witnessBLow, witnessBHigh]
    · simp [witnessMutant, witnessBLow, witnessBHigh]
      norm_num

/-- Explicit evaluation of `witnessTrial = !₂[0, 4]` and its membership in the search box. -/
theorem witness_trial_eq_and_mem_boxSet :
    witnessTrial 0 = 0 ∧ witnessTrial 1 = 4 ∧
      witnessTrial ∈ boxSet witnessBLow witnessBHigh := by
  have hcr : indivCrossoverRate witnessObj witnessPop 0 = 33 / 100 :=
    witness_indivCrossoverRate_values.2.2.2
  have hbox := witness_pop_and_mutant_mem_boxSet
  refine ⟨?_, ?_, ?_⟩
  · rw [witnessTrial, binomialCrossover_apply, hcr]
    simp [witnessUniformDraw, witnessMutant]
    norm_num
  · rw [witnessTrial, binomialCrossover_apply, hcr]
    simp [witnessUniformDraw, witnessPop]
    norm_num
  · exact binomialCrossover_mem_boxSet (hbox.1 0) hbox.2 _ _

/-- Strict objective improvement and box-feasibility preservation for `greedySelect` on the
`N = 4, D = 2` witness: `f(witnessSelected) = 16 < 25 = f(witnessPop 0)`. -/
theorem witness_greedySelect_strict_improvement :
    witnessSelected = witnessTrial ∧
      witnessObj witnessSelected = 16 ∧
      witnessObj (witnessPop 0) = 25 ∧
      witnessObj witnessSelected < witnessObj (witnessPop 0) ∧
      witnessSelected ∈ boxSet witnessBLow witnessBHigh := by
  have ht := witness_trial_eq_and_mem_boxSet
  have hobjT : witnessObj witnessTrial = 16 := by
    rw [witnessObj, ht.1, ht.2.1]
    norm_num
  have hobj0 : witnessObj (witnessPop 0) = 25 := witnessObj_pop_values.1
  have hlt : witnessObj witnessTrial < witnessObj (witnessPop 0) := by linarith
  have hsel : witnessSelected = witnessTrial := greedySelect_apply_lt hlt
  refine ⟨hsel, ?_, hobj0, ?_, ?_⟩
  · rwa [hsel]
  · rwa [hsel]
  · rw [hsel]
    exact ht.2.2

end ConcreteWitness

end Papers.arxiv_2511_13843

end
