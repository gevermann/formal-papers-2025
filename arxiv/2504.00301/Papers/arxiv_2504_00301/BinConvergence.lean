module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2504_00301.StationaryEvolution

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stationary Uniqueness and Exponential Convergence for the Liquid Bin Model

This module proves Theorem 1.2 of `arXiv:2504.00301v2` under
standard Lean axioms, completing the liquid bin side of Section 3:
1. Period identification for any stationary bin configuration
   (`IsStationaryBinConfig.period_eq_stationaryPeriod`).
2. Classification of stationary bin configurations and evolutions up to time shift
   (`isStationaryBinConfig_iff_exists_shift`, `FirstLiquidEq.canonicalStationaryBinEvol_eq_of_eq`,
   `existsUnique_shift_of_isStationaryBinConfig`, `isStationaryBinEvolution_iff_exists_shift`,
   `existsUnique_shift_of_isStationaryBinEvolution`).
3. Exponential convergence of arbitrary liquid bin evolutions to the canonical stationary
   evolution up to a time shift $\tau$ (`exists_exp_decay_binDyn`).

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`):
  - `\label{theorem:mainstatio}` (lines 210–213), `\label{eq:convergenceOfDyn1}` &
    `\label{eq:exponentialconvergence}` (lines 821–855, 960–988).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    linarith [neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    linarith [le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_left hb]

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]
    exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]
    exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

section LiquidBinStationarityAndConvergence

private lemma firstLiquidEq_binDyn_mul_add {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} {T : ℝ} (hT : 0 < T)
    (hstat : FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀)) :
    ∀ (m : ℕ) {s : ℝ} (hs : 0 ≤ s),
      FirstLiquidEq w hN
        (binDyn w hN (m * T + s) (add_nonneg (mul_nonneg (Nat.cast_nonneg m) hT.le) hs) x₀)
        ((shiftBinRight^[m]) (binDyn w hN s hs x₀)) := by
  have hsc : ∀ m : ℕ, ∀ x : BinConfig, ∀ {s : ℝ} (hs : 0 ≤ s),
      binDyn w hN s hs (shiftBinRight^[m] x) = shiftBinRight^[m] (binDyn w hN s hs x) := by
    intro m; induction m with
    | zero => exact fun _ _ _ ↦ rfl
    | succ m ih =>
      intro x s hs
      rw [Function.iterate_succ_apply', binDyn_shiftBinRight, ih x hs,
        ← Function.iterate_succ_apply' shiftBinRight m]
  have hse : ∀ m : ℕ, ∀ {x₁ x₂ : BinConfig}, FirstLiquidEq w hN x₁ x₂ →
      FirstLiquidEq w hN (shiftBinRight^[m] x₁) (shiftBinRight^[m] x₂) := by
    intro m; induction m with
    | zero => exact fun h ↦ h
    | succ m ih =>
      intro x₁ x₂ h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        firstLiquidEq_shiftBinRight_iff]
      exact ih h
  intro m; induction m with
  | zero => exact fun hs ↦ by simpa using FirstLiquidEq.refl w hN _
  | succ m ih =>
    intro s hs
    have htm : 0 ≤ (m : ℝ) * T + s := add_nonneg (mul_nonneg (Nat.cast_nonneg m) hT.le) hs
    rw [show binDyn w hN (((m + 1 : ℕ) : ℝ) * T + s) _ x₀ =
        binDyn w hN T hT.le (binDyn w hN ((m : ℝ) * T + s) htm x₀) by
      rw [binDyn_binDyn]; congr 1; push_cast; ring]
    have h1 := (ih hs).binDyn T hT.le
    rw [hsc m _ hT.le, show binDyn w hN T hT.le (binDyn w hN s hs x₀) =
        binDyn w hN s hs (binDyn w hN T hT.le x₀) by
      rw [binDyn_binDyn, binDyn_binDyn]; congr 1; ring] at h1
    have h2 := hse m (hstat.binDyn s hs)
    rw [binDyn_shiftBinRight, ← Function.iterate_succ_apply shiftBinRight m] at h2
    exact h1.trans h2

private lemma min_carTraj_mul_add_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} {T : ℝ} (hT : 0 < T)
    (hstat : FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀))
    (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    min (carTraj w hN (binToCarEquiv x₀) k (m * T + s)) (w.loc ⟨N - 1, by omega⟩) =
      min (carTraj w hN (binToCarEquiv x₀) (k - m) s) (w.loc ⟨N - 1, by omega⟩) := by
  have heq_iter : ∀ r : ℕ, ∀ x : BinConfig, ∀ j : ℤ,
      (binToCarEquiv (shiftBinRight^[r] x)).pos j = (binToCarEquiv x).pos (j - r) := by
    intro r; induction r with
    | zero => exact fun _ _ ↦ by simp
    | succ r ih =>
      intro x j
      rw [Function.iterate_succ_apply', binToCarEquiv_shiftBinRight, shiftCarRight_pos_apply,
        ih x (j - 1)]; congr 1; push_cast; ring
  have hfl := (firstLiquidEq_iff_min_pos_eq w hN).mp (firstLiquidEq_binDyn_mul_add hT hstat m hs) k
  have htm : 0 ≤ (m : ℝ) * T + s := add_nonneg (mul_nonneg (Nat.cast_nonneg m) hT.le) hs
  rw [← carDyn_binToCarEquiv, ← carTraj_of_nonneg w hN _ k htm, heq_iter,
    ← carDyn_binToCarEquiv, ← carTraj_of_nonneg w hN _ (k - m) hs] at hfl
  exact hfl

private lemma carDepartTime_add_nat_of_firstLiquidEq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} {T : ℝ} (hT : 0 < T)
    (hstat : FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀))
    {k₀ : ℤ} (hk₀ : (binToCarEquiv x₀).pos k₀ = 0) (m : ℕ) :
    carDepartTime w hN (binToCarEquiv x₀) (k₀ + m) =
      m * T + carDepartTime w hN (binToCarEquiv x₀) k₀ := by
  let y₀ := binToCarEquiv x₀; let aN := w.loc ⟨N - 1, by omega⟩
  have haN := w.loc_pos ⟨N - 1, by omega⟩
  have hkm0 : y₀.pos (k₀ + m) = 0 :=
    le_antisymm ((y₀.pos_antitone (by omega : k₀ ≤ k₀ + m)).trans hk₀.le) (y₀.pos_nonneg _)
  have hge : m * T + carDepartTime w hN y₀ k₀ ≤ carDepartTime w hN y₀ (k₀ + m) := by
    have hmin := min_carTraj_mul_add_eq hT hstat m (carDepartTime_nonneg w hN y₀ k₀) (k₀ + m)
    rw [show k₀ + (m : ℤ) - (m : ℤ) = k₀ by ring, carTraj_carDepartTime, hk₀,
      min_eq_left haN.le] at hmin
    have hy0 : carTraj w hN y₀ (k₀ + m) (m * T + carDepartTime w hN y₀ k₀) = 0 := by
      rcases le_or_gt (carTraj w hN y₀ (k₀ + m) (m * T + carDepartTime w hN y₀ k₀)) aN with h | h
      · rwa [min_eq_left h] at hmin
      · rw [min_eq_right h.le] at hmin; linarith
    by_contra! hlt
    have hpos := carTraj_sub_ge_of_carDepartTime_le w hN y₀ (k₀ + m) le_rfl hlt.le
    rw [carTraj_carDepartTime, hkm0, sub_zero] at hpos
    linarith [mul_pos (w.cum_pos ⟨0, hN⟩) (sub_pos.mpr hlt)]
  have hle : carDepartTime w hN y₀ (k₀ + m) ≤ m * T + carDepartTime w hN y₀ k₀ := by
    by_contra! hgt; let T₀ := carDepartTime w hN y₀ k₀
    have hlt_aN : carTraj w hN y₀ k₀ T₀ < aN := by rw [carTraj_carDepartTime]; rwa [hk₀]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (continuous_carTraj w hN y₀ k₀).continuousAt _ (sub_pos.mpr hlt_aN)
    let ε := min (δ / 2) ((carDepartTime w hN y₀ (k₀ + m) - (m * T + T₀)) / 2)
    have hε : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hgt))
    have hT₀ε : 0 ≤ T₀ + ε := add_nonneg (carDepartTime_nonneg w hN y₀ k₀) hε.le
    have hk₀_pos : 0 < carTraj w hN y₀ k₀ (T₀ + ε) := by
      have := strictMonoOn_carTraj_Ici w hN y₀ k₀ le_rfl (le_add_of_nonneg_right hε.le)
        (lt_add_of_pos_right T₀ hε)
      rwa [carTraj_carDepartTime, hk₀] at this
    have hk₀_lt : carTraj w hN y₀ k₀ (T₀ + ε) < aN := by
      have hdist := hδ (x := T₀ + ε) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
    have hmin := min_carTraj_mul_add_eq hT hstat m hT₀ε (k₀ + m)
    rw [show k₀ + (m : ℤ) - (m : ℤ) = k₀ by ring,
      carTraj_eq_pos_of_le_carDepartTime w hN y₀ (k₀ + m)
        (by linarith [min_le_right (δ / 2) ((carDepartTime w hN y₀ (k₀ + m) - (m * T + T₀)) / 2)]),
      hkm0, min_eq_left haN.le, min_eq_left hk₀_lt.le] at hmin; linarith
  exact le_antisymm hle hge

/-- Every positive shift period $T > 0$ of a stationary bin configuration $x_0 \in \mathcal{A}$
equals the canonical stationary period `stationaryPeriod w hN` ($\widetilde{t}_\infty(a_1)$). -/
theorem IsStationaryBinConfig.period_eq_stationaryPeriod {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} {T : ℝ} (hT : 0 < T)
    (hstat : FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀)) :
    T = stationaryPeriod w hN := by
  let y₀ := binToCarEquiv x₀; let k₀ : ℤ := y₀.front + 1
  have hk₀ : y₀.pos k₀ = 0 := y₀.pos_eq_zero_of_front_lt (lt_add_one _)
  have hk₀_le : ∀ m : ℕ, y₀.pos (k₀ + m) = 0 := fun m ↦
    le_antisymm ((y₀.pos_antitone (by omega : k₀ ≤ k₀ + m)).trans hk₀.le) (y₀.pos_nonneg _)
  have hT_eq : ∀ m : ℕ,
      trajInv (shiftedCarTraj w hN y₀ (k₀ + m)) (w.loc ⟨0, hN⟩) = T := fun m ↦ by
    have heq_sub : carDepartTime w hN y₀ (k₀ + m + 1) - carDepartTime w hN y₀ (k₀ + m) = T := by
      rw [show carDepartTime w hN y₀ (k₀ + m + 1) = carDepartTime w hN y₀ (k₀ + ((m + 1 : ℕ) : ℤ))
        from by push_cast; ring_nf, carDepartTime_add_nat_of_firstLiquidEq hT hstat hk₀ (m + 1),
        carDepartTime_add_nat_of_firstLiquidEq hT hstat hk₀ m]; push_cast; ring
    rw [← heq_sub, carDepartTime_eq_carPassTime w hN y₀ (k₀ + m + 1),
      show k₀ + (m : ℤ) + 1 - 1 = k₀ + m by ring,
      ← shiftedCarPassTime_of_le w hN y₀ (k₀ + m) (by rw [hk₀_le m]; exact (w.loc_pos _).le),
      shiftedCarPassTime_eq_trajInv w hN y₀ (hk₀_le m)]
  have hconv := tendsto_trajInv_shiftedCarTraj w hN y₀ hk₀ (w.loc_pos ⟨0, hN⟩).le
  rw [← stationaryPeriod_def w hN] at hconv
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hT_eq m).symm) hconv

/-- Characterization of `IsStationaryBinConfig w hN x₀`: $x_0$ is stationary if and only if it
agrees on its first $a_N$ units of liquid with a time shift `canonicalStationaryBinEvol w hN τ`.
-/
theorem isStationaryBinConfig_iff_exists_shift {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x₀ : BinConfig) :
    IsStationaryBinConfig w hN x₀ ↔
      ∃ τ : ℝ, FirstLiquidEq w hN x₀ (canonicalStationaryBinEvol w hN τ) := by
  refine ⟨?_, fun ⟨τ, h⟩ ↦ (isStationaryBinConfig_canonicalStationaryBinEvol w hN τ).congr h.symm⟩
  rw [isStationaryBinConfig_iff]; rintro ⟨T, hT, hstat⟩
  have hT_eq := IsStationaryBinConfig.period_eq_stationaryPeriod hT hstat; subst hT_eq
  let y₀ := binToCarEquiv x₀; let k₀ : ℤ := y₀.front + 1
  have hk₀ : y₀.pos k₀ = 0 := y₀.pos_eq_zero_of_front_lt (lt_add_one _)
  let T₀ := carDepartTime w hN y₀ k₀; let τ : ℝ := k₀ * stationaryPeriod w hN - T₀
  have hshifted_min : ∀ u : ℝ, 0 ≤ u →
      min (shiftedCarTraj w hN y₀ k₀ u) (w.loc ⟨N - 1, by omega⟩) =
        min (stationaryTraj w hN u) (w.loc ⟨N - 1, by omega⟩) := fun u hu ↦ by
    have hconst : ∀ m : ℕ,
        min (shiftedCarTraj w hN y₀ (k₀ + m) u) (w.loc ⟨N - 1, by omega⟩) =
          min (shiftedCarTraj w hN y₀ k₀ u) (w.loc ⟨N - 1, by omega⟩) := fun m ↦ by
      rw [shiftedCarTraj_of_nonneg w hN y₀ (k₀ + m) hu,
        carDepartTime_add_nat_of_firstLiquidEq hT hstat hk₀ m,
        show u + (m * stationaryPeriod w hN + T₀) = m * stationaryPeriod w hN + (u + T₀) by ring]
      have hmin := min_carTraj_mul_add_eq hT hstat m
        (add_nonneg hu (carDepartTime_nonneg w hN y₀ k₀)) (k₀ + m)
      rwa [show k₀ + (m : ℤ) - (m : ℤ) = k₀ by ring,
        ← shiftedCarTraj_of_nonneg w hN y₀ k₀ hu] at hmin
    have htend : Tendsto (fun m : ℕ ↦ shiftedCarTraj w hN y₀ (k₀ + m) u) atTop
        (𝓝 (stationaryTraj w hN u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun m : ℕ ↦ contractionConst w hN *
          (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ m) (fun _ ↦ norm_nonneg _)
        (fun m ↦ by
          rw [Real.norm_eq_abs]; exact abs_shiftedCarTraj_sub_stationaryTraj_le w hN y₀ hk₀ m hu)
        (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (w.contractionFactor_nonneg hN) (w.contractionFactor_lt_one hN)).const_mul _)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hconst m).symm)
      (htend.min tendsto_const_nhds)
  refine ⟨τ, (firstLiquidEq_iff_min_pos_eq w hN).mpr fun k ↦ ?_⟩
  rw [binToCarEquiv_canonicalStationaryBinEvol, canonicalStationaryCarEvol_pos_apply]
  change min (y₀.pos k) (w.loc ⟨N - 1, by omega⟩) =
    min (stationaryTraj w hN (τ - k * stationaryPeriod w hN)) (w.loc ⟨N - 1, by omega⟩)
  rcases le_or_gt k₀ k with hle | hlt
  · have harg_np : τ - k * stationaryPeriod w hN ≤ 0 := by
      have : (k₀ : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hle
      dsimp [τ, T₀]; nlinarith [(stationaryPeriod_pos w hN).le, carDepartTime_nonneg w hN y₀ k₀]
    rw [le_antisymm ((y₀.pos_antitone hle).trans hk₀.le) (y₀.pos_nonneg k),
      stationaryTraj_of_nonpos w hN harg_np]
  · obtain ⟨m, _⟩ := Int.le.dest hlt.le; have hkm : k₀ - m = k := by omega
    have harg_eq : τ - (k : ℝ) * stationaryPeriod w hN = m * stationaryPeriod w hN - T₀ := by
      have : ((k₀ - (m : ℤ) : ℤ) : ℝ) = (k : ℝ) := congrArg Int.cast hkm
      dsimp [τ]; push_cast at this; rw [← this]; ring
    have hmin := min_carTraj_mul_add_eq hT hstat m le_rfl k₀
    rw [add_zero, hkm, carTraj_zero] at hmin; rw [← hmin, harg_eq]
    rcases le_total (m * stationaryPeriod w hN) T₀ with hle | hlt_T₀
    · rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ k₀ hle, hk₀,
        stationaryTraj_of_nonpos w hN (by linarith)]
    · conv_lhs => rw [show (m : ℝ) * stationaryPeriod w hN =
        (m * stationaryPeriod w hN - T₀) + T₀ by ring,
        ← shiftedCarTraj_of_nonneg w hN y₀ k₀ (sub_nonneg.mpr hlt_T₀)]
      exact hshifted_min _ (sub_nonneg.mpr hlt_T₀)

/-- Uniqueness of the time shift parameter $\tau$ in `canonicalStationaryBinEvol w hN τ` up to
`FirstLiquidEq`. -/
theorem FirstLiquidEq.canonicalStationaryBinEvol_eq_of_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {τ₁ τ₂ : ℝ}
    (h : FirstLiquidEq w hN (canonicalStationaryBinEvol w hN τ₁)
      (canonicalStationaryBinEvol w hN τ₂)) :
    τ₁ = τ₂ := by
  have hle : ∀ a b : ℝ, FirstLiquidEq w hN (canonicalStationaryBinEvol w hN a)
      (canonicalStationaryBinEvol w hN b) → b ≤ a := fun a b hab ↦ by
    let T := stationaryPeriod w hN; have hT := stationaryPeriod_pos w hN
    let f : ℤ := Int.ceil (b / T) - 1
    have harg_pos : 0 < b - (f : ℝ) * T := by
      have := (lt_div_iff₀ hT).mp (show (f : ℝ) < b / T by
        dsimp [f]; push_cast; linarith [Int.ceil_lt_add_one (b / T)])
      linarith
    have harg_le_T : b - (f : ℝ) * T ≤ T := by
      have := (div_le_iff₀ hT).mp (show b / T ≤ (f : ℝ) + 1 by
        dsimp [f]; push_cast; linarith [Int.le_ceil (b / T)])
      linarith
    have hyb_le : stationaryTraj w hN (b - (f : ℝ) * T) ≤ w.loc ⟨N - 1, by omega⟩ := by
      have h1 := (strictMonoOn_stationaryTraj w hN).monotoneOn harg_pos.le hT.le harg_le_T
      have h2 : stationaryTraj w hN T = w.loc ⟨0, hN⟩ := by
        dsimp [T]; rw [stationaryPeriod_def, stationaryTraj_stationaryInv w hN (w.loc_pos _).le]
      exact h1.trans (h2 ▸ w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hmin := (firstLiquidEq_iff_min_pos_eq w hN).mp hab f
    rw [binToCarEquiv_canonicalStationaryBinEvol, binToCarEquiv_canonicalStationaryBinEvol,
      canonicalStationaryCarEvol_pos_apply, canonicalStationaryCarEvol_pos_apply,
      min_eq_left hyb_le] at hmin
    have hle_traj := hmin.symm.trans_le (min_le_left _ _)
    have ha_pos : 0 < a - (f : ℝ) * T := by
      by_contra! hnp; rw [stationaryTraj_of_nonpos w hN hnp] at hle_traj
      linarith [stationaryTraj_pos w hN harg_pos]
    linarith [((strictMonoOn_stationaryTraj w hN).le_iff_le harg_pos.le ha_pos.le).mp hle_traj]
  exact le_antisymm (hle τ₂ τ₁ h.symm) (hle τ₁ τ₂ h)

/-- Unique time shift representation for any stationary bin configuration $x_0 \in \mathcal{A}$. -/
theorem existsUnique_shift_of_isStationaryBinConfig {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} (hx₀ : IsStationaryBinConfig w hN x₀) :
    ∃! τ : ℝ, FirstLiquidEq w hN x₀ (canonicalStationaryBinEvol w hN τ) := by
  obtain ⟨τ, hτ⟩ := (isStationaryBinConfig_iff_exists_shift w hN x₀).mp hx₀
  exact ⟨τ, hτ, fun τ' hτ' ↦ (hτ'.symm.trans hτ).canonicalStationaryBinEvol_eq_of_eq⟩

/-- Characterization of stationary bin evolutions: $x : \mathbb{R} \to \mathcal{A}$ satisfies
`IsStationaryBinEvolution w hN x` if and only if $x$ evolves by `binDyn` on $[0, \infty)$ and
there exists a time shift $\tau \in \mathbb{R}$ such that
`FirstLiquidEq w hN (x t) (canonicalStationaryBinEvol w hN (t + τ))` for all $t \ge 0$. -/
theorem isStationaryBinEvolution_iff_exists_shift {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : ℝ → BinConfig) :
    IsStationaryBinEvolution w hN x ↔
      (∀ t : ℝ, ∀ ht : 0 ≤ t, x t = binDyn w hN t ht (x 0)) ∧
        ∃ τ : ℝ, ∀ t : ℝ, 0 ≤ t →
          FirstLiquidEq w hN (x t) (canonicalStationaryBinEvol w hN (t + τ)) := by
  rw [isStationaryBinEvolution_iff_zero]
  refine ⟨fun ⟨hev, hst0⟩ ↦ ⟨hev, ?_⟩, fun ⟨hev, τ, hfl⟩ ↦ ⟨hev, ?_⟩⟩
  · obtain ⟨τ, hτ⟩ := (isStationaryBinConfig_iff_exists_shift w hN (x 0)).mp hst0
    exact ⟨τ, fun t ht ↦ by
      rw [hev t ht, add_comm t τ, ← binDyn_canonicalStationaryBinEvol w hN τ ht]
      exact hτ.binDyn t ht⟩
  · exact (isStationaryBinConfig_iff_exists_shift w hN (x 0)).mpr
      ⟨τ, by simpa [zero_add] using hfl 0 le_rfl⟩

/-- Uniqueness up to time shift of every stationary evolution for the liquid bin model: for every
`IsStationaryBinEvolution w hN x`, there exists a unique $\tau \in \mathbb{R}$ such that
`FirstLiquidEq w hN (x t) (canonicalStationaryBinEvol w hN (t + τ))` for all $t \ge 0$. -/
theorem existsUnique_shift_of_isStationaryBinEvolution {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x : ℝ → BinConfig} (hx : IsStationaryBinEvolution w hN x) :
    ∃! τ : ℝ, ∀ t : ℝ, 0 ≤ t →
      FirstLiquidEq w hN (x t) (canonicalStationaryBinEvol w hN (t + τ)) := by
  obtain ⟨_, τ, hτ⟩ := (isStationaryBinEvolution_iff_exists_shift w hN x).mp hx
  refine ⟨τ, hτ, fun τ' hτ' ↦ ?_⟩
  have h0 := (hτ' 0 le_rfl).symm.trans (hτ 0 le_rfl)
  rw [zero_add, zero_add] at h0; exact h0.canonicalStationaryBinEvol_eq_of_eq

private lemma sum_add_tsum_nat_add_real {f : ℕ → ℝ} (hf : Summable f) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, f j) + ∑' j : ℕ, f (j + m) = ∑' j : ℕ, f j
  | 0 => by simp
  | m + 1 => by
    have h0 := (hf.comp_injective (add_left_injective m)).tsum_eq_zero_add
    dsimp only [Function.comp_def] at h0; rw [zero_add] at h0
    rw [show (fun j : ℕ ↦ f (j + 1 + m)) = fun j : ℕ ↦ f (j + (m + 1)) from
      funext fun j ↦ by congr 1; ring] at h0
    rw [Finset.sum_range_succ, add_assoc, ← h0, sum_add_tsum_nat_add_real hf m]

private lemma exp_decay_car_tail_bound {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) :
    let y₀ := binToCarEquiv x₀; let k₀ : ℤ := y₀.front + 1
    let r := 1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩
    ∃ (τ K₀ : ℝ), 0 < K₀ ∧ ∀ (m : ℕ) (t : ℝ),
      |carTraj w hN y₀ (k₀ + m) t -
          stationaryTraj w hN (t + τ - ((k₀ + m : ℤ) : ℝ) * stationaryPeriod w hN)| ≤
        K₀ * r ^ m := by
  intro y₀ k₀ r; let q1 := w.cum ⟨0, hN⟩; let qN := w.cum ⟨N - 1, by omega⟩
  let T := stationaryPeriod w hN; let κ := contractionConst w hN
  have hk₀ : y₀.pos k₀ = 0 := y₀.pos_eq_zero_of_front_lt (lt_add_one _)
  have hk₀_le : ∀ m : ℕ, y₀.pos (k₀ + m) = 0 := fun m ↦
    le_antisymm ((y₀.pos_antitone (by omega : k₀ ≤ k₀ + m)).trans hk₀.le) (y₀.pos_nonneg _)
  have hq1_pos := w.cum_pos ⟨0, hN⟩; have hqN_pos := w.cum_pos ⟨N - 1, by omega⟩
  have ha1_pos := w.loc_pos ⟨0, hN⟩
  have hr_nn := w.contractionFactor_nonneg hN; have hr_lt := w.contractionFactor_lt_one hN
  let Δ : ℕ → ℝ := fun j ↦
    (carDepartTime w hN y₀ (k₀ + j + 1) - carDepartTime w hN y₀ (k₀ + j)) - T
  have hΔ_bound : ∀ j : ℕ, ‖Δ j‖ ≤ (κ / q1) * r ^ j := fun j ↦ by
    rw [Real.norm_eq_abs, show Δ j = trajInv (shiftedCarTraj w hN y₀ (k₀ + j)) (w.loc ⟨0, hN⟩) - T
      by dsimp [Δ]; rw [carDepartTime_eq_carPassTime w hN y₀ (k₀ + j + 1),
        show k₀ + (j : ℤ) + 1 - 1 = k₀ + j by ring, ← shiftedCarPassTime_of_le w hN y₀ (k₀ + j)
          (by rw [hk₀_le j]; exact ha1_pos.le), shiftedCarPassTime_eq_trajInv w hN y₀ (hk₀_le j)]]
    dsimp only [T, κ, q1, r]; rw [stationaryPeriod_def]
    exact trajInv_shiftedCarTraj_sub_stationaryInv_le w hN y₀ hk₀ j ha1_pos.le
  have hΔ_sum : Summable Δ := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (κ / q1)) hΔ_bound
  let τ : ℝ := k₀ * T - (carDepartTime w hN y₀ k₀ + ∑' j : ℕ, Δ j); let K₁ : ℝ := κ * qN / q1 ^ 2
  have htime_diff : ∀ m : ℕ,
      |((k₀ + m : ℤ) : ℝ) * T - τ - carDepartTime w hN y₀ (k₀ + m)| ≤ K₁ * r ^ m := fun m ↦ by
    have htel : ∑ j ∈ Finset.range m, Δ j =
        carDepartTime w hN y₀ (k₀ + m) - carDepartTime w hN y₀ k₀ - m * T := by
      have htel0 := Finset.sum_range_sub (fun j : ℕ ↦ carDepartTime w hN y₀ (k₀ + j)) m
      dsimp [Δ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcongr : ∑ j ∈ Finset.range m,
          (carDepartTime w hN y₀ (k₀ + j + 1) - carDepartTime w hN y₀ (k₀ + j)) =
          ∑ j ∈ Finset.range m,
            (carDepartTime w hN y₀ (k₀ + (j + 1 : ℕ)) - carDepartTime w hN y₀ (k₀ + j)) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
      rw [hcongr]; simpa using congrArg (· - (m : ℝ) * T) htel0
    have herr_eq : ((k₀ + m : ℤ) : ℝ) * T - τ - carDepartTime w hN y₀ (k₀ + m) =
        ∑' j : ℕ, Δ (j + m) := by
      have := sum_add_tsum_nat_add_real hΔ_sum m; rw [htel] at this; dsimp [τ]; push_cast; linarith
    rw [herr_eq]
    have hnorm := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left
      ((κ / q1) * r ^ m)) fun j ↦ (hΔ_bound (j + m)).trans_eq (by rw [pow_add]; ring)
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans_eq (by
      rw [show (1 - r : ℝ) = q1 / qN by dsimp [r]; ring]; dsimp [K₁]; field_simp)
  have hκ_pos : 0 < κ := contractionConst_pos w hN
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  refine ⟨τ, κ + qN * K₁, by linarith [mul_nonneg hqN_pos.le hK₁_nn], fun m t ↦ ?_⟩
  let Tm := carDepartTime w hN y₀ (k₀ + m); let Tm' := ((k₀ + m : ℤ) : ℝ) * T - τ
  have hcar_eq : carTraj w hN y₀ (k₀ + m) t = shiftedCarTraj w hN y₀ (k₀ + m) (t - Tm) := by
    rcases le_total t Tm with ht | ht
    · rw [carTraj_eq_pos_of_le_carDepartTime w hN y₀ (k₀ + m) ht,
        shiftedCarTraj_of_nonpos w hN y₀ (k₀ + m) (sub_nonpos.mpr ht)]
    · rw [shiftedCarTraj_of_nonneg w hN y₀ (k₀ + m) (sub_nonneg.mpr ht), sub_add_cancel]
  rw [hcar_eq, show t + τ - ((k₀ + m : ℤ) : ℝ) * T = t - Tm' by dsimp [Tm']; ring]
  have h1 : |shiftedCarTraj w hN y₀ (k₀ + m) (t - Tm) - stationaryTraj w hN (t - Tm)| ≤
      κ * r ^ m := by
    rcases le_total (t - Tm) 0 with ht | ht
    · rw [shiftedCarTraj_of_nonpos w hN y₀ (k₀ + m) ht, hk₀_le m,
        stationaryTraj_of_nonpos w hN ht, sub_self, abs_zero]
      exact mul_nonneg (contractionConst_pos w hN).le (pow_nonneg hr_nn m)
    · exact abs_shiftedCarTraj_sub_stationaryTraj_le w hN y₀ hk₀ m ht
  have h2 : |stationaryTraj w hN (t - Tm) - stationaryTraj w hN (t - Tm')| ≤ qN * (K₁ * r ^ m) := by
    rw [← stationaryTraj_max_zero w hN (t - Tm), ← stationaryTraj_max_zero w hN (t - Tm')]
    have hrec := (isStationaryTrajectory_stationaryTraj w hN).isRecurrenceR_const.abs_sub_le 0
      (le_max_right (t - Tm') 0) (le_max_right (t - Tm) 0)
    have hmax : |max (t - Tm) 0 - max (t - Tm') 0| ≤ K₁ * r ^ m := (abs_max_zero_sub_le _ _).trans
      (by rw [show (t - Tm) - (t - Tm') = Tm' - Tm by ring]; exact htime_diff m)
    exact hrec.trans (mul_le_mul_of_nonneg_left hmax hqN_pos.le)
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma exp_decay_carTraj_min_bound {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) :
    ∃ (τ : ℝ) (C₀ : ℝ) (c : ℝ), 0 < C₀ ∧ 0 < c ∧
      ∀ (t : ℝ) (_ : 0 ≤ t) (k : ℤ),
        |min (carTraj w hN (binToCarEquiv x₀) k t) (w.loc ⟨N - 1, by omega⟩) -
            min (stationaryTraj w hN (t + τ - k * stationaryPeriod w hN))
              (w.loc ⟨N - 1, by omega⟩)| ≤
          C₀ * Real.exp (-c * t) := by
  let y₀ := binToCarEquiv x₀; let k₀ : ℤ := y₀.front + 1
  have hk₀ : y₀.pos k₀ = 0 := y₀.pos_eq_zero_of_front_lt (lt_add_one _)
  have hk₀_le : ∀ m : ℕ, y₀.pos (k₀ + m) = 0 := fun m ↦
    le_antisymm ((y₀.pos_antitone (by omega : k₀ ≤ k₀ + m)).trans hk₀.le) (y₀.pos_nonneg _)
  let q1 := w.cum ⟨0, hN⟩; let a1 := w.loc ⟨0, hN⟩; let aN := w.loc ⟨N - 1, by omega⟩
  have hq1_pos := w.cum_pos ⟨0, hN⟩; have ha1_pos := w.loc_pos ⟨0, hN⟩
  have haN_pos := w.loc_pos ⟨N - 1, by omega⟩
  let T := stationaryPeriod w hN; let r := 1 - q1 / w.cum ⟨N - 1, by omega⟩
  have hr_nn := w.contractionFactor_nonneg hN; have hr_lt := w.contractionFactor_lt_one hN
  obtain ⟨τ, K₀, hK₀_pos, hcar_tail_bound⟩ := exp_decay_car_tail_bound w hN x₀
  let α := a1 / q1; have hα_pos : 0 < α := div_pos ha1_pos hq1_pos
  have hT_le_α : T ≤ α := by
    have hterm : w.rate ⟨0, hN⟩ * T ≤ w.loc ⟨0, hN⟩ := by
      rw [loc_eq_sum_stationaryInv w hN ⟨0, hN⟩]
      simpa [← stationaryPeriod_def w hN, max_eq_left (stationaryPeriod_pos w hN).le] using
        Finset.single_le_sum (f := fun j : Fin N ↦ w.rate j * max (stationaryInv w hN
          (w.loc ⟨0, hN⟩) - stationaryInv w hN (w.loc j) + stationaryInv w hN (w.loc ⟨0, hN⟩)) 0)
          (fun j _ ↦ mul_nonneg (w.rate_pos j).le (le_max_right _ _)) (Finset.mem_univ ⟨0, hN⟩)
    dsimp [α, a1]; rw [le_div_iff₀ hq1_pos, mul_comm]; simpa [q1, w.cum_mk_zero hN] using hterm
  have hTm_le : ∀ m : ℕ,
      carDepartTime w hN y₀ (k₀ + m) ≤ carDepartTime w hN y₀ k₀ + m * α := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : carDepartTime w hN y₀ (k₀ + m + 1) ≤ carDepartTime w hN y₀ (k₀ + m) + α := by
        rw [carDepartTime_eq_carPassTime, show k₀ + (m : ℤ) + 1 - 1 = k₀ + m by ring,
          carPassTime_loc_le_iff w hN y₀ (k₀ + m) ⟨0, hN⟩
            (add_nonneg (carDepartTime_nonneg w hN y₀ _) hα_pos.le)]
        have hge := carTraj_sub_ge_of_carDepartTime_le w hN y₀ (k₀ + m) le_rfl
          (le_add_of_nonneg_right hα_pos.le)
        rw [add_sub_cancel_left, carTraj_carDepartTime, hk₀_le m, sub_zero] at hge
        have hq1α : q1 * α = a1 := mul_div_cancel₀ a1 hq1_pos.ne'
        dsimp [q1, a1] at hq1α hge ⊢; linarith
      rw [show k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + m + 1 by push_cast; ring]; push_cast; linarith
  let B : ℝ := max (carDepartTime w hN y₀ k₀) ((k₀ : ℝ) * T - τ) + aN / q1
  let B₁ : ℝ := max B 0 + α; let M₀ : ℝ := max aN K₀
  have hM₀_pos : 0 < M₀ := haN_pos.trans_le (le_max_left aN K₀)
  let c : ℝ := if r = 0 then 1 else -Real.log r / α
  have hc_pos : 0 < c := by
    dsimp [c]; split_ifs with hr0
    · exact zero_lt_one
    · exact div_pos (neg_pos.mpr (Real.log_neg (lt_of_le_of_ne hr_nn (Ne.symm hr0)) hr_lt)) hα_pos
  let C₀ : ℝ := M₀ * Real.exp (c * B₁)
  have hC₀_pos : 0 < C₀ := mul_pos hM₀_pos (Real.exp_pos _)
  refine ⟨τ, C₀, c, hC₀_pos, hc_pos, fun t ht k ↦ ?_⟩
  rcases lt_or_ge t B₁ with ht_lt | ht_ge
  · have hle_M₀ : |min (carTraj w hN y₀ k t) aN - min (stationaryTraj w hN (t + τ - k * T)) aN| ≤
        M₀ := by
      rcases lt_or_ge k k₀ with _ | hge
      · have h1 := And.intro (le_min (carTraj_nonneg w hN y₀ k t) haN_pos.le)
          (min_le_right (carTraj w hN y₀ k t) aN)
        have h2 := And.intro (le_min (stationaryTraj_nonneg w hN (t + τ - k * T)) haN_pos.le)
          (min_le_right (stationaryTraj w hN (t + τ - k * T)) aN)
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left aN K₀)
      · obtain ⟨m, hm⟩ := Int.le.dest hge
        have hbound := (abs_min_sub_min_le _ _ aN).trans (hcar_tail_bound m t)
        rw [hm] at hbound; exact hbound.trans ((mul_le_of_le_one_right hK₀_pos.le
          (pow_le_one₀ hr_nn hr_lt.le)).trans (le_max_right _ _))
    have hexp : 1 ≤ Real.exp (c * B₁) * Real.exp (-c * t) := by
      rw [← Real.exp_add, show c * B₁ + -c * t = c * (B₁ - t) by ring]
      exact Real.one_le_exp (mul_nonneg hc_pos.le (by linarith))
    exact hle_M₀.trans ((le_mul_of_one_le_right hM₀_pos.le hexp).trans_eq (by dsimp [C₀]; ring))
  · have ht_B : B ≤ t := (le_max_left B 0).trans (by dsimp [B₁] at ht_ge; linarith)
    let m := Nat.floor ((t - B) / α)
    have hm_pos : 1 ≤ m := Nat.le_floor (by
      norm_num; rw [one_le_div hα_pos]; dsimp [B₁] at ht_ge; linarith [le_max_left B 0])
    have hm_mul_le : (m : ℝ) * α ≤ t - B :=
      (le_div_iff₀ hα_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_B) hα_pos.le))
    have ht_sub_lt : t - B₁ ≤ (m : ℝ) * α := by
      have := (div_lt_iff₀ hα_pos).mp (Nat.lt_floor_add_one ((t - B) / α))
      dsimp [B₁]; linarith [le_max_left B 0]
    rcases le_or_gt k (k₀ + m) with hle | hgt
    · have hcar_ge : aN ≤ carTraj w hN y₀ k t := by
        have hslope := carTraj_sub_ge_of_carDepartTime_le w hN y₀ (k₀ + m) le_rfl
          (show carDepartTime w hN y₀ (k₀ + m) ≤ t by
            have := le_max_left (carDepartTime w hN y₀ k₀) ((k₀ : ℝ) * T - τ)
            dsimp [B] at hm_mul_le; linarith [hTm_le m, div_pos haN_pos hq1_pos])
        rw [carTraj_carDepartTime, hk₀_le m, sub_zero] at hslope
        have htm_le : aN ≤ q1 * (t - carDepartTime w hN y₀ (k₀ + m)) := by
          have := le_max_left (carDepartTime w hN y₀ k₀) ((k₀ : ℝ) * T - τ)
          have h1 : aN / q1 ≤ t - carDepartTime w hN y₀ (k₀ + m) := by
            dsimp [B] at hm_mul_le; linarith [hTm_le m]
          exact (mul_div_cancel₀ aN hq1_pos.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left h1 hq1_pos.le)
        exact (by dsimp [q1] at htm_le hslope; linarith :
          aN ≤ carTraj w hN y₀ (k₀ + m) t).trans (carTraj_antitone_car w hN y₀ t hle)
      have hstat_ge : aN ≤ stationaryTraj w hN (t + τ - k * T) := by
        have hu_ge : aN / q1 ≤ t + τ - ((k₀ + m : ℤ) : ℝ) * T := by
          have := le_max_right (carDepartTime w hN y₀ k₀) ((k₀ : ℝ) * T - τ)
          have := mul_le_mul_of_nonneg_left hT_le_α (Nat.cast_nonneg m)
          dsimp [B] at hm_mul_le; push_cast; linarith
        have hge_m := (isStationaryTrajectory_stationaryTraj w hN).isRecurrenceR_const.sub_ge 0
          le_rfl ((div_nonneg haN_pos.le hq1_pos.le).trans hu_ge)
        rw [stationaryTraj_zero, sub_zero, sub_zero] at hge_m
        have haN_stat : aN ≤ stationaryTraj w hN (t + τ - ((k₀ + m : ℤ) : ℝ) * T) :=
          (mul_div_cancel₀ aN hq1_pos.ne').symm.trans_le
            ((mul_le_mul_of_nonneg_left hu_ge hq1_pos.le).trans hge_m)
        have harg_le : t + τ - ((k₀ + m : ℤ) : ℝ) * T ≤ t + τ - k * T := by
          have : (k : ℝ) ≤ ((k₀ + m : ℤ) : ℝ) := Int.cast_le.mpr hle
          nlinarith [(stationaryPeriod_pos w hN).le]
        exact haN_stat.trans ((strictMonoOn_stationaryTraj w hN).monotoneOn
          ((div_nonneg haN_pos.le hq1_pos.le).trans hu_ge)
          (((div_nonneg haN_pos.le hq1_pos.le).trans hu_ge).trans harg_le) harg_le)
      rw [min_eq_right hcar_ge, min_eq_right hstat_ge, sub_self, abs_zero]
      exact mul_nonneg hC₀_pos.le (Real.exp_pos _).le
    · obtain ⟨d, _⟩ := Int.le.dest hgt.le; let m' := m + d
      have hbound := (abs_min_sub_min_le _ _ aN).trans (hcar_tail_bound m' t)
      rw [show k₀ + (m' : ℤ) = k by dsimp [m']; omega] at hbound
      have hm'_le : K₀ * r ^ m' ≤ M₀ * r ^ m :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_nn hr_lt.le (by omega))
          hK₀_pos.le).trans (mul_le_mul_of_nonneg_right (le_max_right aN K₀) (pow_nonneg hr_nn m))
      refine hbound.trans (hm'_le.trans ?_)
      by_cases hr0 : r = 0
      · rw [hr0, zero_pow (by omega : m ≠ 0), mul_zero]
        exact mul_nonneg hC₀_pos.le (Real.exp_pos _).le
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        have hr_pow : r ^ m = Real.exp (-c * ((m : ℝ) * α)) := by
          conv_lhs => rw [← Real.exp_log hr_pos, ← Real.exp_nat_mul]
          congr 1; dsimp [c]; simp [hr0]; field_simp
        have hexp_le : Real.exp (-c * ((m : ℝ) * α)) ≤ Real.exp (c * B₁) * Real.exp (-c * t) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hc_pos])
        rw [hr_pow]
        exact (mul_le_mul_of_nonneg_left hexp_le hM₀_pos.le).trans_eq (by dsimp [C₀]; ring)

/-- Exponential convergence in time $t$ for the liquid bin model: for every initial bin
configuration $x_0 \in \mathcal{A}$, there exist a time shift $\tau \in \mathbb{R}$, a prefactor
$C > 0$, and a rate $c > 0$ such that for all $t \ge 0$ and all bins $k \in \mathbb{Z}$, both the
first-$a_N$ bin liquid contents and the $a_N$-truncated tail liquid sums of $\Phi(t, x_0)$ and
$\widetilde{x}_\infty^{\mathrm{can}}(t + \tau)$ differ by at most $C e^{-c t}$. -/
theorem exists_exp_decay_binDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) :
    ∃ (τ : ℝ) (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (t : ℝ) (ht : 0 ≤ t) (k : ℤ),
        |firstLiquidInBin w hN (binDyn w hN t ht x₀) k -
            firstLiquidInBin w hN (canonicalStationaryBinEvol w hN (t + τ)) k| ≤
          C * Real.exp (-c * t) ∧
        |min (tailSum (binDyn w hN t ht x₀).val k) (w.loc ⟨N - 1, by omega⟩) -
            min (tailSum (canonicalStationaryBinEvol w hN (t + τ)).val k)
              (w.loc ⟨N - 1, by omega⟩)| ≤
          C * Real.exp (-c * t) := by
  obtain ⟨τ, C₀, c, hC₀_pos, hc_pos, hmin⟩ := exp_decay_carTraj_min_bound w hN x₀
  refine ⟨τ, 2 * C₀, c, by linarith, hc_pos, fun t ht k ↦ ?_⟩
  have hconv : ∀ m : ℤ,
      tailSum (binDyn w hN t ht x₀).val m = carTraj w hN (binToCarEquiv x₀) m t ∧
        tailSum (canonicalStationaryBinEvol w hN (t + τ)).val m =
          stationaryTraj w hN (t + τ - m * stationaryPeriod w hN) := fun m ↦
    ⟨by rw [← binToCarEquiv_pos_apply, ← carDyn_binToCarEquiv, ← carTraj_of_nonneg w hN _ m ht],
      tailSum_canonicalStationaryBinEvol w hN (t + τ) m⟩
  have h1 := hmin t ht k; have h2 := hmin t ht (k + 1); push_cast at h2
  refine ⟨?_, ?_⟩
  · rw [firstLiquidInBin_eq_min_sub_min, firstLiquidInBin_eq_min_sub_min,
      (hconv k).1, (hconv (k + 1)).1, (hconv k).2, (hconv (k + 1)).2]
    push_cast
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).2],
      by linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]⟩
  · rw [(hconv k).1, (hconv k).2]
    exact h1.trans (by linarith [mul_pos hC₀_pos (Real.exp_pos (-c * t))])

end LiquidBinStationarityAndConvergence

end Papers.arxiv_2504_00301

end
