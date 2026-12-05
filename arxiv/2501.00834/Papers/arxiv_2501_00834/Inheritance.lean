module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.PiecewiseLinearClassification
public import Mathlib.Data.ZMod.Basic

/-!
# Inheritance of Shadowing Between Generators, Semigroups, and Non-Autonomous Systems

Formalization of Section 6.3 (`Proposition \ref{p:p-gshad+Gnon}`, `Proposition \ref{p:+-}`,
and `Remark \ref{r:non-auto}`) of Michael Blank, *Inheritance of shadowing for dynamical
semigroups* (`arXiv:2501.00834v1`).

## Main declarations

- `doubleMap`, `halfMap`, `doubleMap_shadowing`, `halfMap_shadowing`, and
  `not_shadowing_double_half`: Proposition `\ref{p:p-gshad+Gnon}`, showing that `g₁(x) = 2x` and
  `g₂(x) = x/2` both satisfy `(U, U)`- and `(A, A)`-shadowing, whereas `{g₁, g₂}` satisfies
  neither.
- `zmod3_three_step_reachability` and `proposition_plus_minus`: Proposition `\ref{p:+-}`, showing
  that on `ZMod 3` with the `0`-`1` discrete metric, every pair of points is connected in any
  number `n ≥ 3` of steps by `{g₁, g₂}` (`g₁(x) = x + 1`, `g₂ = g₁⁻¹`), neither `{g₁}` nor `{g₂}`
  has `(A, A)`-shadowing, and `{g₁, g₂}` has `(A, A)`-shadowing.
- `zmod3AltSystem` and `remark_non_autonomous_zmod3`: Remark `\ref{r:non-auto}`, showing that the
  alternating non-autonomous system composed of `{g₁, g₂}` fails `(A, A)`- and `(S, L)`-shadowing.

## Source correspondence

- Section 6.3 (lines 935–995): Proposition `\ref{p:p-gshad+Gnon}`, Proposition `\ref{p:+-}`,
  and Remark `\ref{r:non-auto}`.
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

/-! ### 1. Shadowable generators generating a non-shadowable semigroup
(`Proposition \ref{p:p-gshad+Gnon}`) -/

section DoubleAndHalf

/-- Doubling map `g₁(x) = 2 * x` on `ℝ`. -/
def doubleMap (x : ℝ) : ℝ := 2 * x

lemma doubleMap_def (x : ℝ) : doubleMap x = 2 * x := by rfl
@[simp] lemma doubleMap_apply (x : ℝ) : doubleMap x = 2 * x := by rfl

/-- Halving map `g₂(x) = x / 2` on `ℝ`. -/
noncomputable def halfMap (x : ℝ) : ℝ := x / 2

lemma halfMap_def (x : ℝ) : halfMap x = x / 2 := by rfl
@[simp] lemma halfMap_apply (x : ℝ) : halfMap x = x / 2 := by rfl

lemma doubleMap_eq_piecewiseLinear : doubleMap = piecewiseLinear 2 2 0 := by
  ext x; simp only [doubleMap_apply, piecewiseLinear_def]; split_ifs <;> ring

lemma halfMap_eq_piecewiseLinear : halfMap = piecewiseLinear (1 / 2) (1 / 2) 0 := by
  ext x; simp only [halfMap_apply, piecewiseLinear_def]; split_ifs <;> ring

/-- `doubleMap` satisfies both `(U, U)`- and `(A, A)`-shadowing. -/
theorem doubleMap_shadowing :
    HasShadowingProp ({doubleMap} : Set (ℝ → ℝ)) .uniform .uniform ∧
      HasShadowingProp ({doubleMap} : Set (ℝ → ℝ)) .average .average := by
  rw [doubleMap_eq_piecewiseLinear]
  exact piecewiseLinear_shadowing_of_gt_one one_lt_two one_lt_two 0

/-- `halfMap` satisfies both `(U, U)`- and `(A, A)`-shadowing. -/
theorem halfMap_shadowing :
    HasShadowingProp ({halfMap} : Set (ℝ → ℝ)) .uniform .uniform ∧
      HasShadowingProp ({halfMap} : Set (ℝ → ℝ)) .average .average := by
  rw [halfMap_eq_piecewiseLinear]
  exact piecewiseLinear_shadowing_of_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0

private lemma exists_dyadic_window_of_pos {w : ℝ} (hw : 0 < w) :
    ∃ r₀ : ℤ, 1 ≤ w * (2 : ℝ) ^ r₀ ∧ w * (2 : ℝ) ^ r₀ < 2 := by
  by_cases hw1 : 1 ≤ w
  · obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt w one_lt_two
    let S : Finset ℕ := (Finset.range (K + 1)).filter (fun j ↦ (2 : ℝ) ^ j ≤ w)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K),
      by simpa using hw1⟩⟩
    set j := S.max' hSne
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hj_le : (2 : ℝ) ^ j ≤ w := hj_mem.2
    have hj_lt_K : j < K := by
      by_contra hge; push Not at hge
      have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hge
      linarith
    have hj1_gt : w < (2 : ℝ) ^ (j + 1) := by
      by_contra hle; push Not at hle
      have hmax := Finset.le_max' S (j + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hle⟩)
      omega
    refine ⟨-(j : ℤ), ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hj_le
    · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      rw [pow_succ'] at hj1_gt; linarith
  · push Not at hw1
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt w⁻¹ one_lt_two
    have hK_mul : 1 < w * (2 : ℝ) ^ K := by
      rw [inv_lt_iff_one_lt_mul₀' hw] at hK; exact hK
    let S : Finset ℕ := (Finset.range (K + 1)).filter (fun j ↦ 1 ≤ w * (2 : ℝ) ^ j)
    have hSne : S.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self K),
      hK_mul.le⟩⟩
    set j := S.min' hSne
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hj_ge : 1 ≤ w * (2 : ℝ) ^ j := hj_mem.2
    have hj_pos : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hj_ge; linarith
    have hj1_lt : w * (2 : ℝ) ^ (j - 1) < 1 := by
      by_contra hge; push Not at hge
      have hj_le_K : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
      have hmin := Finset.min'_le S (j - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hge⟩)
      omega
    refine ⟨(j : ℤ), ?_, ?_⟩
    · rw [zpow_natCast]; exact hj_ge
    · rw [zpow_natCast]
      have hsplit : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ']
      rw [hsplit]; linarith

private lemma not_double_half_shadows_of_div {x y : ℤ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ dist (x n) (y n)) atTop atTop ∨
      Tendsto (fun n : ℕ ↦ dist (x (-(n : ℤ))) (y (-(n : ℤ)))) atTop atTop) :
    ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
  refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
  · rw [shadows_uniform_iff] at hu
    rcases hdiv with hpos | hneg
    · rcases eventually_atTop.mp (tendsto_atTop.mp hpos 2) with ⟨N, hN⟩
      linarith [hN N le_rfl, hu N]
    · rcases eventually_atTop.mp (tendsto_atTop.mp hneg 2) with ⟨N, hN⟩
      linarith [hN N le_rfl, hu (-(N : ℤ))]
  · have htwo : ∀ᶠ N : ℕ in atTop, 2 ≤ twoSidedWindowAvg (fun k ↦ dist (x k) (y k)) N := by
      rw [eventually_atTop]
      rcases hdiv with hpos | hneg
      · rcases eventually_atTop.mp (tendsto_atTop.mp hpos 10) with ⟨M, hM⟩
        refine ⟨2 * M + 2, fun N hN ↦ ?_⟩
        let S : Finset ℤ := Finset.Icc (M : ℤ) (N : ℤ)
        have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
          have hc : S.card = N - M + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
          rw [hc]; push_cast [show M ≤ N by omega]; ring
        have hsum : (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1) ≤
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
          calc (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1)
              = ∑ _ ∈ S, (10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
            _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
                simp only [S, Finset.mem_Icc] at hk
                have hk_eq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
                rw [← hk_eq]; exact hM k.toNat (by omega)
            _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                  (fun _ _ _ ↦ dist_nonneg)
        rw [twoSidedWindowAvg_def, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
        have hMN : (M : ℝ) ≤ ((N : ℝ) - 2) / 2 := by
          have : 2 * (M : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        linarith
      · rcases eventually_atTop.mp (tendsto_atTop.mp hneg 10) with ⟨M, hM⟩
        refine ⟨2 * M + 2, fun N hN ↦ ?_⟩
        let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-(M : ℤ))
        have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
          have hc : S.card = N - M + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
          rw [hc]; push_cast [show M ≤ N by omega]; ring
        have hsum : (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1) ≤
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
          calc (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1)
              = ∑ _ ∈ S, (10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
            _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
                simp only [S, Finset.mem_Icc] at hk
                have hk_eq : -(((-k).toNat : ℕ) : ℤ) = k := by
                  rw [Int.toNat_of_nonneg (by omega), neg_neg]
                rw [← hk_eq]; exact hM (-k).toNat (by omega)
            _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                  (fun _ _ _ ↦ dist_nonneg)
        rw [twoSidedWindowAvg_def, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
        have hMN : (M : ℝ) ≤ ((N : ℝ) - 2) / 2 := by
          have : 2 * (M : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        linarith
    rcases ((shadows_average_iff.mp ha).eventually_le_of_gt (by norm_num : (1 : ℝ) < 3 / 2)
      |>.and htwo).exists with ⟨N, hle, hge⟩
    linarith

/-- Proposition `\ref{p:p-gshad+Gnon}` (second part): the semigroup generated by
`{doubleMap, halfMap}` satisfies neither `(U, U)`- nor `(A, A)`-shadowing on `ℝ`. -/
theorem not_shadowing_double_half :
    ¬ HasShadowingProp ({doubleMap, halfMap} : Set (ℝ → ℝ)) .uniform .uniform ∧
      ¬ HasShadowingProp ({doubleMap, halfMap} : Set (ℝ → ℝ)) .average .average := by
  let G : Set (ℝ → ℝ) := {doubleMap, halfMap}
  have hex : ∀ ε > 0, ∃ y : ℤ → ℝ,
      IsPseudoTrajectory G .uniform ε y ∧
      IsPseudoTrajectory G .average ε y ∧
      ∀ x : ℤ → ℝ, IsTrajectory G x → ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
    intro ε hε
    let ε₀ : ℝ := min ε (1 / 2)
    have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
    have hε₀_le : ε₀ ≤ ε := min_le_left _ _
    have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
    let y : ℤ → ℝ := fun k ↦
      if k < 0 then (2 : ℝ) ^ (-k).toNat else (1 + ε₀) * (2 : ℝ) ^ k.toNat
    have hpert : perturbationSet G y = {-1} := by
      ext k; simp only [mem_perturbationSet_iff, mem_singleton_iff]
      rcases lt_trichotomy k (-1) with hk | rfl | hk
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 2 : ℕ) : ℤ) := ⟨(-k - 2).toNat, by omega⟩
        subst hm
        have hk1 : -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hk1]
        have hyk : y (-((m + 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (m + 2) := by
          dsimp [y]; rw [ite_eq_left (by omega)]; congr 1
        have hyk1 : y (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (m + 1) := by
          dsimp [y]; rw [ite_eq_left (by omega)]; congr 1
        have hmem : y (-((m + 1 : ℕ) : ℤ)) ∈ stepSet G (y (-((m + 2 : ℕ) : ℤ))) :=
          mem_stepSet_iff.mpr ⟨halfMap, mem_insert_of_mem _ (mem_singleton _), by
            rw [hyk, hyk1, halfMap_apply, pow_succ']; ring⟩
        rw [stepGap_eq_zero_of_mem_stepSet hmem]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
      · have h0 : (-1 : ℤ) + 1 = 0 := rfl
        rw [h0]
        have hym1 : y (-1) = 2 := by
          dsimp [y]; norm_num
        have hy0 : y 0 = 1 + ε₀ := by simp [y]
        rw [hym1, hy0]
        have hgap_pos : 0 < stepGap G 2 (1 + ε₀) := by
          by_contra hle; push Not at hle
          have h0gap : stepGap G 2 (1 + ε₀) = 0 :=
            le_antisymm hle (stepGap_nonneg G 2 (1 + ε₀))
          rcases mem_stepSet_iff.mp (mem_stepSet_of_stepGap_eq_zero_of_finite
            (insert_nonempty _ _) (by simp) h0gap) with ⟨g, hg, hgx⟩
          rcases hg with rfl | rfl
          · simp only [doubleMap_apply] at hgx; linarith
          · simp only [halfMap_apply] at hgx; linarith
        exact ⟨fun _ ↦ rfl, fun _ ↦ hgap_pos⟩
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
        have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]
        have hyk : y (n : ℤ) = (1 + ε₀) * (2 : ℝ) ^ n := by
          dsimp [y]; rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
        have hyk1 : y ((n + 1 : ℕ) : ℤ) = (1 + ε₀) * (2 : ℝ) ^ (n + 1) := by
          dsimp [y]; rw [ite_eq_right (by omega)]
        have hmem : y ((n + 1 : ℕ) : ℤ) ∈ stepSet G (y (n : ℤ)) :=
          mem_stepSet_iff.mpr ⟨doubleMap, mem_insert _ _, by
            rw [hyk, hyk1, doubleMap_apply, pow_succ']; ring⟩
        rw [stepGap_eq_zero_of_mem_stepSet hmem]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
    have hgap_le : stepGap G (y (-1)) (y ((-1 : ℤ) + 1)) ≤ ε := by
      have h0 : (-1 : ℤ) + 1 = 0 := rfl
      rw [h0]
      have hym1 : y (-1) = 2 := by
        dsimp [y]; norm_num
      have hy0 : y 0 = 1 + ε₀ := by simp [y]
      rw [hym1, hy0]
      refine (stepGap_le_dist (mem_insert_of_mem doubleMap (mem_singleton halfMap)) 2
        (1 + ε₀)).trans ?_
      rw [halfMap_apply, Real.dist_eq]
      have hdiff : (2 : ℝ) / 2 - (1 + ε₀) = -ε₀ := by ring
      rw [hdiff, abs_neg, abs_of_pos hε₀]; exact hε₀_le
    have hS : IsPseudoTrajectory G .single ε y := isPseudoTrajectory_single_iff.mpr ⟨-1, hpert⟩
    have hy_u : IsPseudoTrajectory G .uniform ε y := by
      rw [isPseudoTrajectory_uniform_iff]; intro k
      by_cases hk : k = -1
      · subst hk; exact hgap_le
      · have hnot : k ∉ perturbationSet G y := by simp [hpert, hk]
        rw [notMem_perturbationSet_iff] at hnot
        linarith [stepGap_nonneg G (y k) (y (k + 1))]
    refine ⟨y, hy_u, hS.average_of_single hε.le, fun x hx ↦ ?_⟩
    rw [isTrajectory_iff] at hx
    refine not_double_half_shadows_of_div ?_
    by_cases hx0 : x 0 ≤ 0
    · left
      have hx_le : ∀ n : ℕ, x n ≤ 0 := fun n ↦ by
        induction n with
        | zero => exact hx0
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
          rcases mem_stepSet_iff.mp (hx n) with ⟨g, hg, hgx⟩
          rw [← hgx]
          rcases hg with rfl | rfl
          · simp only [doubleMap_apply]; linarith
          · simp only [halfMap_apply]; linarith
      refine tendsto_atTop_mono (fun n ↦ ?_)
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
          (by linarith : 0 < 1 + ε₀))
      have hyn : y (n : ℤ) = (1 + ε₀) * (2 : ℝ) ^ n := by
        dsimp [y]; rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
      have hsub_le : x (n : ℤ) - y (n : ℤ) ≤ 0 := by
        have : 0 ≤ (1 + ε₀) * (2 : ℝ) ^ n := by positivity
        linarith [hx_le n, hyn]
      rw [Real.dist_eq, abs_of_nonpos hsub_le, hyn]
      linarith [hx_le n]
    · push Not at hx0
      have hx_pos_all : ∀ k : ℤ, 0 < x k := by
        intro k
        induction k using Int.induction_on with
        | zero => exact hx0
        | succ n ih =>
          rcases mem_stepSet_iff.mp (hx n) with ⟨g, hg, hgx⟩
          rw [← hgx]
          rcases hg with rfl | rfl
          · simp only [doubleMap_apply]; linarith
          · simp only [halfMap_apply]; linarith
        | pred n ih =>
          rcases mem_stepSet_iff.mp (hx (-(n : ℤ) - 1)) with ⟨g, hg, hgx⟩
          rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hgx
          rcases hg with rfl | rfl
          · simp only [doubleMap_apply] at hgx; linarith
          · simp only [halfMap_apply] at hgx; linarith
      let stepExp : ℤ → ℤ := fun k ↦ if x (k + 1) = 2 * x k then 1 else -1
      have hstep_pow : ∀ k : ℤ, x (k + 1) = x k * (2 : ℝ) ^ (stepExp k) := fun k ↦ by
        rcases mem_stepSet_iff.mp (hx k) with ⟨g, hg, hgx⟩
        rcases hg with rfl | rfl
        · have heq : x (k + 1) = 2 * x k := by simpa [doubleMap_apply] using hgx.symm
          dsimp [stepExp]; rw [ite_eq_left heq, zpow_one]; linarith
        · have hhalf : x (k + 1) = x k / 2 := by simpa [halfMap_apply] using hgx.symm
          have hne : x (k + 1) ≠ 2 * x k := by linarith [hx_pos_all k]
          dsimp [stepExp]; rw [ite_eq_right hne, zpow_neg_one]; linarith
      let expPos : ℕ → ℤ := fun n ↦ ∑ i ∈ Finset.range n, stepExp (i : ℤ)
      let expNeg : ℕ → ℤ := fun m ↦ -(∑ i ∈ Finset.range m, stepExp (-((i + 1 : ℕ) : ℤ)))
      have hx_pos_pow : ∀ n : ℕ, x n = x 0 * (2 : ℝ) ^ (expPos n) := fun n ↦ by
        induction n with
        | zero => simp [expPos]
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, hstep_pow, ih]
          dsimp [expPos]
          rw [Finset.sum_range_succ, zpow_add₀ two_ne_zero, mul_assoc]
      have hx_neg_pow : ∀ m : ℕ, x (-(m : ℤ)) = x 0 * (2 : ℝ) ^ (expNeg m) := fun m ↦ by
        induction m with
        | zero => simp [expNeg]
        | succ m ih =>
          have hstep := hstep_pow (-((m + 1 : ℕ) : ℤ))
          rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, ih] at hstep
          dsimp [expNeg] at hstep ⊢
          rw [Finset.sum_range_succ]
          have hexp : -(∑ i ∈ Finset.range m, stepExp (-((i : ℤ) + 1)) +
              stepExp (-((m : ℤ) + 1))) =
              -(∑ i ∈ Finset.range m, stepExp (-((i + 1 : ℕ) : ℤ))) -
                stepExp (-((m + 1 : ℕ) : ℤ)) := by
            push_cast; ring
          rw [hexp, zpow_sub₀ two_ne_zero, ← mul_div_assoc]
          push_cast at hstep ⊢
          exact eq_div_of_mul_eq (zpow_ne_zero _ two_ne_zero) hstep.symm
      by_cases hpow2 : ∃ r₀ : ℤ, x 0 * (2 : ℝ) ^ r₀ = 1
      · left
        rcases hpow2 with ⟨r₀, hr₀⟩
        have hx0_eq : x 0 = (2 : ℝ) ^ (-r₀) := by
          rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hr₀
        have hc : 0 < min ε₀ (1 - ε₀) := lt_min hε₀ (by linarith)
        refine tendsto_atTop_mono (fun n ↦ ?_)
          ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc)
        have hyn : y (n : ℤ) = (1 + ε₀) * (2 : ℝ) ^ n := by
          dsimp [y]; rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
        rw [Real.dist_eq, hx_pos_pow n, hx0_eq, hyn, ← zpow_add₀ two_ne_zero]
        set q : ℤ := -r₀ + expPos n - (n : ℤ)
        have hsplit : (2 : ℝ) ^ (-r₀ + expPos n) = (2 : ℝ) ^ q * (2 : ℝ) ^ n := by
          rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ two_ne_zero]; congr 1; dsimp [q]; omega
        have hpow_abs : |(2 : ℝ) ^ n| = (2 : ℝ) ^ n := abs_of_pos (pow_pos zero_lt_two n)
        rw [hsplit, ← sub_mul, abs_mul, hpow_abs]
        have hq_bound : min ε₀ (1 - ε₀) ≤ |(2 : ℝ) ^ q - (1 + ε₀)| := by
          by_cases hq : q ≤ 0
          · have hle1 : (2 : ℝ) ^ q ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hq
            rw [abs_of_neg (by linarith)]
            exact (min_le_left _ _).trans (by linarith)
          · push Not at hq
            have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
              simpa using zpow_le_zpow_right₀ one_le_two (show (1 : ℤ) ≤ q by omega)
            rw [abs_of_pos (by linarith)]
            exact (min_le_right _ _).trans (by linarith)
        exact mul_le_mul_of_nonneg_right hq_bound (pow_nonneg zero_le_two n)
      · right
        push Not at hpow2
        obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_dyadic_window_of_pos hx0
        set u₀ : ℝ := x 0 * (2 : ℝ) ^ r₀
        have hu₀_gt : 1 < u₀ := lt_of_le_of_ne hr₀_lo (Ne.symm (hpow2 r₀))
        let η : ℝ := min (u₀ - 1) ((2 - u₀) / 2)
        have hη : 0 < η := lt_min (by linarith) (by linarith)
        rw [← tendsto_add_atTop_iff_nat 1]
        refine tendsto_atTop_mono (fun m ↦ ?_)
          ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
            (by positivity : 0 < 2 * η))
        have hym : y (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (m + 1) := by
          dsimp [y]; rw [ite_eq_left (by omega)]; congr 1
        rw [Real.dist_eq, hx_neg_pow (m + 1), hym]
        set q : ℤ := expNeg (m + 1) - r₀ - ((m + 1 : ℕ) : ℤ)
        have hsplit : x 0 * (2 : ℝ) ^ (expNeg (m + 1)) =
            (u₀ * (2 : ℝ) ^ q) * (2 : ℝ) ^ (m + 1) := by
          dsimp [u₀, q]
          calc x 0 * (2 : ℝ) ^ (expNeg (m + 1))
              = x 0 * (2 : ℝ) ^ (r₀ + (expNeg (m + 1) - r₀ - ↑(m + 1)) + ↑(m + 1)) := by
                congr 2; omega
            _ = (x 0 * (2 : ℝ) ^ r₀ * (2 : ℝ) ^ (expNeg (m + 1) - r₀ - ↑(m + 1))) *
                  (2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) := by
                rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]; ring
            _ = (u₀ * (2 : ℝ) ^ (expNeg (m + 1) - r₀ - ↑(m + 1))) * (2 : ℝ) ^ (m + 1) := by
                rw [zpow_natCast]
        have hsub_eq : (u₀ * (2 : ℝ) ^ q) * (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (m + 1) =
            (u₀ * (2 : ℝ) ^ q - 1) * (2 : ℝ) ^ (m + 1) := by ring
        have hpow_abs : |(2 : ℝ) ^ (m + 1)| = (2 : ℝ) ^ (m + 1) :=
          abs_of_pos (pow_pos zero_lt_two (m + 1))
        rw [hsplit, hsub_eq, abs_mul, hpow_abs]
        have hq_bound : η ≤ |u₀ * (2 : ℝ) ^ q - 1| := by
          by_cases hq : 0 ≤ q
          · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_zpow₀ one_le_two hq
            have hu_ge : u₀ ≤ u₀ * (2 : ℝ) ^ q := le_mul_of_one_le_right (by linarith) hge1
            rw [abs_of_pos (by linarith)]
            exact (min_le_left _ _).trans (by linarith)
          · push Not at hq
            have hle_half : (2 : ℝ) ^ q ≤ (2 : ℝ)⁻¹ := by
              simpa using zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show q ≤ -1 by omega)
            have hu_le : u₀ * (2 : ℝ) ^ q ≤ u₀ / 2 := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hle_half (by linarith)
            rw [abs_of_neg (by linarith)]
            exact (min_le_right _ _).trans (by linarith)
        have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
        rw [hpow_succ]; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
  refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
  · rcases hasShadowingProp_iff.mp hu 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hex ε hε with ⟨y, hy_u, _, hcontra⟩
    rcases H y hy_u with ⟨x, hx, hshad⟩
    exact (hcontra x hx).1 hshad
  · rcases hasShadowingProp_iff.mp ha 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hex ε hε with ⟨y, _, hy_a, hcontra⟩
    rcases H y hy_a with ⟨x, hx, hshad⟩
    exact (hcontra x hx).2 hshad

end DoubleAndHalf

/-! ### 2. Non-shadowable generators generating a shadowable semigroup (`Proposition \ref{p:+-}`) -/

section ZMod3Inheritance

/-- Discrete `0`-`1` metric on `ZMod 3` used in Proposition `\ref{p:+-}` and
Remark `\ref{r:non-auto}`. -/
@[instance_reducible]
def zmod3DiscreteMetric : MetricSpace (ZMod 3) where
  dist x y := if x = y then 0 else 1
  dist_self x := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  dist_comm x y := by split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  dist_triangle x y z := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    split_ifs at h with hxy
    · exact hxy
    · norm_num at h

attribute [local instance] zmod3DiscreteMetric

private lemma zmod3_dist_eq (x y : ZMod 3) : dist x y = if x = y then 0 else 1 := rfl

/-- Forward shift `g₁(x) = x + 1` on `ZMod 3`. -/
def zmod3Gen1 (x : ZMod 3) : ZMod 3 := x + 1

lemma zmod3Gen1_def (x : ZMod 3) : zmod3Gen1 x = x + 1 := by rfl
@[simp] lemma zmod3Gen1_apply (x : ZMod 3) : zmod3Gen1 x = x + 1 := by rfl

/-- Backward shift `g₂(x) = x - 1` (`g₁⁻¹`) on `ZMod 3`. -/
def zmod3Gen2 (x : ZMod 3) : ZMod 3 := x - 1

lemma zmod3Gen2_def (x : ZMod 3) : zmod3Gen2 x = x - 1 := by rfl
@[simp] lemma zmod3Gen2_apply (x : ZMod 3) : zmod3Gen2 x = x - 1 := by rfl

/-- Bijection `ZMod 3 ≃ ZMod 3` given by `zmod3Gen1` with inverse `zmod3Gen2`. -/
def zmod3CycleEquiv : ZMod 3 ≃ ZMod 3 where
  toFun := zmod3Gen1
  invFun := zmod3Gen2
  left_inv x := by simp [zmod3Gen1, zmod3Gen2]
  right_inv x := by simp [zmod3Gen1, zmod3Gen2]

private lemma zmod3_mem_pair_iff (x y : ZMod 3) :
    y ∈ stepSet ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3)) x ↔ y = x + 1 ∨ y = x - 1 := by
  simp [mem_stepSet_iff, zmod3Gen1, zmod3Gen2, eq_comm]

private lemma zmod3_stepGap_pair_eq (x y : ZMod 3) :
    stepGap ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3)) x y =
      if y = x + 1 ∨ y = x - 1 then 0 else 1 := by
  split_ifs with h
  · exact stepGap_eq_zero_of_mem_stepSet ((zmod3_mem_pair_iff x y).mpr h)
  · refine le_antisymm ((stepGap_le_dist (mem_insert zmod3Gen1 _) x y).trans ?_) ?_
    · rw [zmod3_dist_eq]; split_ifs <;> norm_num
    · rw [le_stepGap_iff (insert_nonempty _ _)]
      rintro g (rfl | rfl) <;> rw [zmod3_dist_eq] <;> split_ifs with heq
      · exact absurd (Or.inl (by simpa [zmod3Gen1, eq_comm] using heq)) h
      · exact le_rfl
      · exact absurd (Or.inr (by simpa [zmod3Gen2, eq_comm] using heq)) h
      · exact le_rfl

/-- Three-step reachability claim in the proof of Proposition `\ref{p:+-}`: for every `n ≥ 3` and
every `u, v : ZMod 3`, there exists a word `l` of length `n` in `{zmod3Gen1, zmod3Gen2}` whose
composition sends `u` to `v`. -/
theorem zmod3_three_step_reachability {n : ℕ} (hn : 3 ≤ n) (u v : ZMod 3) :
    ∃ l : List (ZMod 3 → ZMod 3),
      l.length = n ∧
      (∀ h ∈ l, h ∈ ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3))) ∧
      (l.foldr (· ∘ ·) id) u = v := by
  induction n, hn using Nat.le_induction generalizing v with
  | base =>
    have hcase : ∀ a b : ZMod 3,
        ∃ l : List (ZMod 3 → ZMod 3),
          l.length = 3 ∧
          (∀ h ∈ l, h ∈ ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3))) ∧
          (l.foldr (· ∘ ·) id) a = b := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact ⟨[zmod3Gen1, zmod3Gen1, zmod3Gen1], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen1, zmod3Gen2], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen2, zmod3Gen2], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen2, zmod3Gen2], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen1, zmod3Gen1], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen1, zmod3Gen2], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen1, zmod3Gen2], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen2, zmod3Gen2], rfl, by simp, rfl⟩
      · exact ⟨[zmod3Gen1, zmod3Gen1, zmod3Gen1], rfl, by simp, rfl⟩
    exact hcase u v
  | succ k _ ih =>
    rcases ih (v - 1) with ⟨l, hlen, hl, heval⟩
    refine ⟨zmod3Gen1 :: l, by simp [hlen], ?_, ?_⟩
    · intro h hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact mem_insert _ _
      · exact hl h hmem'
    · simp only [List.foldr_cons, Function.comp_apply, heval, zmod3Gen1_apply, sub_add_cancel]

private def zmod3GluePoint (u v : ZMod 3) : ZMod 3 :=
  if v = u then u + 1 else if v = u + 1 then u - 1 else u + 1

private lemma zmod3GluePoint_left (u v : ZMod 3) :
    zmod3GluePoint u v ∈ stepSet ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3)) u := by
  rw [zmod3_mem_pair_iff]; revert u v; decide

private lemma zmod3GluePoint_right (u v : ZMod 3) :
    v ∈ stepSet ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3)) (zmod3GluePoint u v) := by
  rw [zmod3_mem_pair_iff]; revert u v; decide

private lemma zmod3_gen1_traj_formula {x : ℤ → ZMod 3} (hx : IsTrajectory {zmod3Gen1} x) (k : ℤ) :
    x k = x 0 + (k : ZMod 3) := by
  have hstep : ∀ i : ℤ, x (i + 1) = x i + 1 := fun i ↦ by
    rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx i) with ⟨g, hg, hgx⟩
    rw [mem_singleton_iff] at hg; subst hg; simpa [zmod3Gen1] using hgx.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hstep, ih]; push_cast; ring
  | pred n ih =>
    have h1 := hstep (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at h1
    calc x (-(n : ℤ) - 1) = x (-(n : ℤ) - 1) + 1 - 1 := by ring
      _ = x 0 + ((-(n : ℤ) : ℤ) : ZMod 3) - 1 := by rw [← h1]
      _ = x 0 + ((-(n : ℤ) - 1 : ℤ) : ZMod 3) := by push_cast; ring

private lemma not_hasShadowingProp_zmod3Gen1_average :
    ¬ HasShadowingProp ({zmod3Gen1} : Set (ZMod 3 → ZMod 3)) .average .average := by
  rw [hasShadowingProp_iff]; push Not
  let y : ℤ → ZMod 3 := fun k ↦ if k ≤ 0 then (k : ZMod 3) else (k : ZMod 3) + 1
  have hy_pert : perturbationSet {zmod3Gen1} y = {0} := by
    ext k; simp only [mem_perturbationSet_iff, stepGap_singleton, zmod3Gen1, zmod3_dist_eq,
      mem_singleton_iff]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [y, hk.le, show k + 1 ≤ 0 by omega, hk.ne]
    · simp [y]
    · simp [y, show ¬ k ≤ 0 by omega, show ¬ k + 1 ≤ 0 by omega, add_assoc, hk.ne']
  refine ⟨1 / 4, by norm_num, fun ε hε ↦ ⟨y,
    IsPseudoTrajectory.average_of_single hε.le
      (isPseudoTrajectory_single_iff.mpr ⟨0, hy_pert⟩), fun x hx hshad ↦ ?_⟩⟩
  rcases eventually_atTop.mp ((shadows_average_iff.mp hshad).eventually_le_of_gt
    (by norm_num : (1 / 4 : ℝ) < 1 / 3)) with ⟨N₀, hN₀⟩
  set N := max N₀ 2
  have havg : twoSidedWindowAvg (fun k ↦ dist (x k) (y k)) N ≤ 1 / 3 := hN₀ N (le_max_left N₀ 2)
  have hsum_ge : (N : ℝ) ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
    by_cases hx0 : x 0 = 0
    · let S : Finset ℤ := Finset.Icc 1 (N : ℤ)
      have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) := by
        have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
        exact_mod_cast hc
      calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
            simp only [S, Finset.mem_Icc] at hk
            have hne : x k ≠ y k := by
              rw [zmod3_gen1_traj_formula hx, hx0, zero_add]; dsimp [y]
              rw [ite_eq_right_iff.mpr (fun h : k ≤ 0 ↦ by omega)]
              intro heq
              have h01 : (0 : ZMod 3) = 1 := by simpa using congrArg (· - (k : ZMod 3)) heq
              revert h01; decide
            rw [zmod3_dist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ _ ↦ dist_nonneg)
    · let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
      have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) := by
        have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
        exact_mod_cast hc
      calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
            simp only [S, Finset.mem_Icc] at hk
            have hne : x k ≠ y k := by
              rw [zmod3_gen1_traj_formula hx]; dsimp [y]
              rw [ite_eq_left_iff.mpr fun h ↦ by omega]
              intro heq; apply hx0; simpa using congrArg (· - (k : ZMod 3)) heq
            rw [zmod3_dist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ _ ↦ dist_nonneg)
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 2
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [twoSidedWindowAvg_def, div_le_iff₀ hpos] at havg
  linarith

/-- Proposition `\ref{p:+-}`: on `ZMod 3` with the `0`-`1` discrete metric, neither `g₁(x) = x + 1`
nor `g₂ = g₁⁻¹` satisfies `(A, A)`-shadowing, whereas the semigroup generated by `{g₁, g₂}`
satisfies `(A, A)`-shadowing. -/
theorem proposition_plus_minus :
    ¬ HasShadowingProp ({zmod3Gen1} : Set (ZMod 3 → ZMod 3)) .average .average ∧
      ¬ HasShadowingProp ({zmod3Gen2} : Set (ZMod 3 → ZMod 3)) .average .average ∧
      HasShadowingProp ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3)) .average .average := by
  have hnot1 : ¬ HasShadowingProp ({zmod3Gen1} : Set (ZMod 3 → ZMod 3)) .average .average :=
    not_hasShadowingProp_zmod3Gen1_average
  have hnot2 : ¬ HasShadowingProp ({zmod3Gen2} : Set (ZMod 3 → ZMod 3)) .average .average := by
    have hinv := hasShadowingProp_inv_iff_of_biLipschitz (e := zmod3CycleEquiv) (C := 1) one_pos
      (fun x y ↦ by
        simp only [inv_one, one_mul, zmod3_dist_eq, zmod3CycleEquiv]
        split_ifs with h1 h2 h2 <;> simp_all)
      .average .average
    exact fun h ↦ hnot1 (hinv.mpr h)
  refine ⟨hnot1, hnot2, ?_⟩
  classical
  rw [hasShadowingProp_iff]; intro δ hδ
  refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
  let G : Set (ZMod 3 → ZMod 3) := {zmod3Gen1, zmod3Gen2}
  let x : ℤ → ZMod 3 := fun k ↦
    if k % 2 = 0 then y k
    else if y k ∈ stepSet G (y (k - 1)) ∧ y (k + 1) ∈ stepSet G (y k) then y k
    else zmod3GluePoint (y (k - 1)) (y (k + 1))
  refine ⟨x, isTrajectory_iff.mpr fun k ↦ ?_, shadows_average_iff.mpr ?_⟩
  · by_cases hk : k % 2 = 0
    · have hxk : x k = y k := ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [hxk]; dsimp [x]; rw [ite_eq_right_iff.mpr (fun h : (k + 1) % 2 = 0 ↦ by omega)]
      split_ifs with hok
      · simpa [G, zmod3_mem_pair_iff] using hok.1
      · rw [show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring]
        exact zmod3GluePoint_left (y k) (y (k + 2))
    · have hxk1 : x (k + 1) = y (k + 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (show (k + 1) % 2 = 0 by omega) h
      rw [hxk1]; dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      split_ifs with hok
      · exact hok.2
      · exact zmod3GluePoint_right (y (k - 1)) (y (k + 1))
  · rcases isPseudoTrajectory_average_iff.mp hy with ⟨_, hces⟩
    have hle_sum : ∀ k : ℤ, dist (x k) (y k) ≤
        stepGap G (y (k - 1)) (y k) + stepGap G (y k) (y (k + 1)) := by
      intro k; dsimp [x]; split_ifs with hk hok
      · rw [zmod3_dist_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact add_nonneg (stepGap_nonneg _ _ _) (stepGap_nonneg _ _ _)
      · rw [zmod3_dist_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact add_nonneg (stepGap_nonneg _ _ _) (stepGap_nonneg _ _ _)
      · have hdist1 : dist (zmod3GluePoint (y (k - 1)) (y (k + 1))) (y k) ≤ 1 := by
          rw [zmod3_dist_eq]; split_ifs <;> norm_num
        rw [not_and_or] at hok
        rcases hok with hnot1 | hnot2
        · have hg1 : stepGap G (y (k - 1)) (y k) = 1 := by
            rw [zmod3_stepGap_pair_eq]
            exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod3_mem_pair_iff _ _).mpr h) hnot1
          linarith [stepGap_nonneg G (y k) (y (k + 1))]
        · have hg2 : stepGap G (y k) (y (k + 1)) = 1 := by
            rw [zmod3_stepGap_pair_eq]
            exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod3_mem_pair_iff _ _).mpr h) hnot2
          linarith [stepGap_nonneg G (y (k - 1)) (y k)]
    have hbdd : ∃ B, ∀ k, |stepGap G (y k) (y (k + 1))| ≤ B := ⟨1, fun k ↦ by
      rw [abs_of_nonneg (stepGap_nonneg _ _ _), zmod3_stepGap_pair_eq]; split_ifs <;> norm_num⟩
    have hshift : HasCesaroLimsupLe (fun k ↦ stepGap G (y (k - 1)) (y k)) (δ / 2) := by
      have hs := hasCesaroLimsupLe_shift hbdd (-1) hces
      have hfn : (fun k : ℤ ↦ stepGap G (y (k + -1)) (y (k + -1 + 1))) =
          fun k : ℤ ↦ stepGap G (y (k - 1)) (y k) := funext fun k ↦ by
        rw [show k + -1 = k - 1 by ring, show k - 1 + 1 = k by ring]
      rwa [hfn] at hs
    exact ((hshift.add (fun _ ↦ stepGap_nonneg _ _ _) (fun _ ↦ stepGap_nonneg _ _ _)
      hces).mono_left (fun _ ↦ dist_nonneg) hle_sum).mono_right (by linarith)

/-- Alternating non-autonomous system on `ZMod 3` built from `{zmod3Gen1, zmod3Gen2}`
(`Remark \ref{r:non-auto}`). -/
def zmod3AltSystem : NonAutonomousSystem (ZMod 3) :=
  fun k ↦ if k % 2 = 0 then zmod3Gen1 else zmod3Gen2

lemma zmod3AltSystem_mem (k : ℤ) :
    zmod3AltSystem k ∈ ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3)) := by
  dsimp [zmod3AltSystem]; split_ifs
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

private lemma zmod3AltSystem_traj_formula {x : ℤ → ZMod 3} (hx : IsNATrajectory zmod3AltSystem x)
    (k : ℤ) : x k = if k % 2 = 0 then x 0 else x 0 + 1 := by
  have h1 : x 1 = x 0 + 1 := by
    have := isNATrajectory_iff.mp hx 0
    simpa [zmod3AltSystem, zmod3Gen1] using this
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    by_cases hn : (n : ℤ) % 2 = 0
    · rw [ite_eq_right (by omega), isNATrajectory_iff.mp hx n, ih, ite_eq_left hn]
      simp [zmod3AltSystem, hn, zmod3Gen1]
    · rw [ite_eq_left (by omega), isNATrajectory_iff.mp hx n, ih, ite_eq_right hn]
      simp [zmod3AltSystem, hn, zmod3Gen2]
  | pred n ih =>
    have hstep := isNATrajectory_iff.mp hx (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
    by_cases hn : (-(n : ℤ) - 1) % 2 = 0
    · rw [ite_eq_left hn]
      have hih := ih
      rw [ite_eq_right (by omega)] at hih
      rw [hih] at hstep
      have hgen : zmod3AltSystem (-(n : ℤ) - 1) (x (-(n : ℤ) - 1)) = x (-(n : ℤ) - 1) + 1 := by
        simp [zmod3AltSystem, hn, zmod3Gen1]
      rw [hgen] at hstep
      exact add_right_cancel hstep.symm
    · rw [ite_eq_right hn]
      have hih := ih
      rw [ite_eq_left (by omega)] at hih
      rw [hih] at hstep
      have hgen : zmod3AltSystem (-(n : ℤ) - 1) (x (-(n : ℤ) - 1)) = x (-(n : ℤ) - 1) - 1 := by
        simp [zmod3AltSystem, hn, zmod3Gen2]
      rw [hgen] at hstep
      exact eq_add_of_sub_eq hstep.symm

/-- Remark `\ref{r:non-auto}`: although every map `zmod3AltSystem k` belongs to
`{zmod3Gen1, zmod3Gen2}` (which generates a shadowable semigroup), the non-autonomous system
`zmod3AltSystem` satisfies neither `(A, A)`-shadowing nor `(S, L)`-shadowing. -/
theorem remark_non_autonomous_zmod3 :
    (∀ k : ℤ, zmod3AltSystem k ∈ ({zmod3Gen1, zmod3Gen2} : Set (ZMod 3 → ZMod 3))) ∧
      ¬ HasNAShadowingProp zmod3AltSystem .average .average ∧
      ¬ HasNAShadowingProp zmod3AltSystem .single .limit := by
  let y : ℤ → ZMod 3 := fun k ↦
    if k ≤ 0 then (if k % 2 = 0 then 0 else 1) else (if k % 2 = 0 then 1 else 2)
  have hy_pert : naPerturbationSet zmod3AltSystem y = {0} := by
    ext k; simp only [mem_naPerturbationSet_iff, zmod3_dist_eq, mem_singleton_iff]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk1 : k + 1 ≤ 0 := by omega
      dsimp [y, zmod3AltSystem]; simp only [hk.le, hk1, ↓reduceIte]
      by_cases hmod : k % 2 = 0
      · have hmod1 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [hmod, hmod1, ↓reduceIte, zmod3Gen1_apply, zero_add]
        simp [hk.ne]
      · have hmod1 : (k + 1) % 2 = 0 := by omega
        simp only [hmod, hmod1, ↓reduceIte, zmod3Gen2_apply, sub_self]
        simp [hk.ne]
    · have h1 : zmod3AltSystem 0 (y 0) = 1 := by simp [y, zmod3AltSystem, zmod3Gen1]
      have h2 : y (0 + 1) = 2 := by simp [y]
      rw [h1, h2, ite_eq_right (by decide : (1 : ZMod 3) ≠ 2)]
      simp [zero_lt_one]
    · have hk0 : ¬ k ≤ 0 := by omega
      have hk1 : ¬ k + 1 ≤ 0 := by omega
      dsimp [y, zmod3AltSystem]; simp only [hk0, hk1, ↓reduceIte]
      by_cases hmod : k % 2 = 0
      · have hmod1 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [hmod, hmod1, ↓reduceIte, zmod3Gen1_apply]
        norm_num [hk.ne']
      · have hmod1 : (k + 1) % 2 = 0 := by omega
        simp only [hmod, hmod1, ↓reduceIte, zmod3Gen2_apply]
        norm_num [hk.ne']
  have hsep : ∀ x : ℤ → ZMod 3, IsNATrajectory zmod3AltSystem x →
      (∀ k : ℤ, 1 ≤ k → dist (x k) (y k) = 1) ∨ (∀ k : ℤ, k ≤ 0 → dist (x k) (y k) = 1) := by
    intro x hx
    by_cases hx0 : x 0 = 0
    · left; intro k hk
      have hne : x k ≠ y k := by
        rw [zmod3AltSystem_traj_formula hx, hx0]; dsimp [y]
        rw [ite_eq_right (show ¬ k ≤ 0 by omega)]
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte]; decide
        · simp only [hmod, ↓reduceIte]; decide
      rw [zmod3_dist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    · right; intro k hk
      have hne : x k ≠ y k := by
        rw [zmod3AltSystem_traj_formula hx]; dsimp [y]
        rw [ite_eq_left (show k ≤ 0 by omega)]
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte]; exact hx0
        · simp only [hmod, ↓reduceIte]; intro heq
          have h01 : x 0 + 1 = 0 + 1 := by simpa using heq
          exact hx0 (add_right_cancel h01)
      rw [zmod3_dist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  refine ⟨zmod3AltSystem_mem, ?_, ?_⟩
  · rw [hasNAShadowingProp_iff]; push Not
    refine ⟨1 / 4, by norm_num, fun ε hε ↦ ⟨y,
      isNAPseudoTrajectory_average_iff.mpr ⟨hasNABoundedGaps_iff.mpr ⟨1, zero_le_one, fun k ↦ by
          rw [zmod3_dist_eq]; split_ifs <;> norm_num⟩, ?_⟩,
      fun x hx hshad ↦ ?_⟩⟩
    · have hzero : ∀ i ≠ (0 : ℤ), dist (zmod3AltSystem i (y i)) (y (i + 1)) = 0 := fun i hi ↦ by
        have hnot : i ∉ naPerturbationSet zmod3AltSystem y := by simp [hy_pert, hi]
        have hnot_lt : ¬ 0 < dist (zmod3AltSystem i (y i)) (y (i + 1)) := by
          simpa [mem_naPerturbationSet_iff] using hnot
        exact le_antisymm (not_lt.mp hnot_lt) dist_nonneg
      have htend0 : Tendsto
          (fun n : ℕ ↦ dist (zmod3AltSystem 0 (y 0)) (y 1) / (2 * (n : ℝ) + 1))
          atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      refine hasCesaroLimsupLe_of_tendsto_zero (fun _ ↦ dist_nonneg) ?_ hε.le
      refine squeeze_zero (twoSidedWindowAvg_nonneg fun _ ↦ dist_nonneg) (fun n ↦ ?_) htend0
      rw [twoSidedWindowAvg_def]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.add_sum_erase _ _ h0mem]
      have herase : ∑ i ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0,
          dist (zmod3AltSystem i (y i)) (y (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.ne_of_mem_erase hi)
      rw [herase, add_zero, zero_add]
    rcases eventually_atTop.mp ((shadows_average_iff.mp hshad).eventually_le_of_gt
      (by norm_num : (1 / 4 : ℝ) < 1 / 3)) with ⟨N₀, hN₀⟩
    set N := max N₀ 2
    have havg : twoSidedWindowAvg (fun k ↦ dist (x k) (y k)) N ≤ 1 / 3 := hN₀ N (le_max_left N₀ 2)
    have hsum_ge : (N : ℝ) ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
      rcases hsep x hx with hpos_ne | hneg_ne
      · let S : Finset ℤ := Finset.Icc 1 (N : ℤ)
        have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) := by
          have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
          exact_mod_cast hc
        calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
          _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
              simp only [S, Finset.mem_Icc] at hk; rw [hpos_ne k hk.1]
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                (fun _ _ _ ↦ dist_nonneg)
      · let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
        have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) := by
          have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
          exact_mod_cast hc
        calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
          _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
              simp only [S, Finset.mem_Icc] at hk; rw [hneg_ne k (by omega)]
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                (fun _ _ _ ↦ dist_nonneg)
    have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 2
    have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    rw [twoSidedWindowAvg_def, div_le_iff₀ hpos] at havg
    linarith
  · rw [hasNAShadowingProp_iff]; push Not
    refine ⟨1, zero_lt_one, fun ε _ ↦ ⟨y,
      isNAPseudoTrajectory_single_iff.mpr ⟨0, hy_pert⟩, fun x hx hshad ↦ ?_⟩⟩
    rcases shadows_limit_iff.mp hshad with ⟨htend1, htend2⟩
    rcases hsep x hx with hpos_ne | hneg_ne
    · rcases eventually_atTop.mp (Metric.tendsto_nhds.mp htend1 (1 / 2) (by norm_num)) with ⟨N, hN⟩
      have h1 := hN (N + 1) (Nat.le_succ N)
      rw [Real.dist_eq, sub_zero, hpos_ne _ (by omega), abs_one] at h1; norm_num at h1
    · rcases eventually_atTop.mp (Metric.tendsto_nhds.mp htend2 (1 / 2) (by norm_num)) with ⟨N, hN⟩
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, hneg_ne _ (by omega), abs_one] at h1; norm_num at h1

end ZMod3Inheritance

end Papers.arxiv_2501_00834
