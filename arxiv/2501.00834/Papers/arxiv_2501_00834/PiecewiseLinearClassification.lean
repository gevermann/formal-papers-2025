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

public import Papers.arxiv_2501_00834.PiecewiseLinear

/-!
# Opposite-Slope Regimes and Full Shadowing Classification for `ψ_{a,b,c,c}`

Completion of Section 6.2 (`Proposition \ref{p:p-lin}`) of Michael Blank, *Inheritance of shadowing
for dynamical semigroups* (`arXiv:2501.00834v1`), analyzing the opposite-slope regimes
(`0 < a < 1 < b` and `0 < b < 1 < a`) and establishing the exact `(A, A)`, `(U, U)`, and
`(U, U) ∩ (A, A)` shadowing classifications for `piecewiseLinear a b c` (`a, b > 0`).

## Main declarations

- `not_piecewiseLinear_shadowing_of_lt_one_lt_zero`,
  `not_piecewiseLinear_shadowing_of_lt_one_lt_pos`, and
  `not_piecewiseLinear_average_of_lt_one_lt`: failure of `(A, A)`-shadowing for all `c` and
  failure of `(U, U)`-shadowing for `c ≥ 0` when `0 < a < 1 < b`.
- `piecewiseLinear_uniform_shadowing_of_lt_one_lt_neg` and
  `piecewiseLinear_uniform_shadowing_of_gt_one_lt_pos`: `(U, U)`-shadowing when `0 < a < 1 < b`
  and `c < 0` (or `0 < b < 1 < a` and `0 < c`).
- `piecewiseLinear_average_shadowing_iff`: Proposition `\ref{p:p-lin}` for `(A, A)`-shadowing.
- `piecewiseLinear_uniform_shadowing_iff` and `exists_counterexample_piecewiseLinear_uniform`:
  exact `(U, U)`-shadowing classification and explicit counterexample `piecewiseLinear (1/2) 2 (-1)`
  refuting the forward `(U, U)` direction of Proposition `\ref{p:p-lin}` as stated in the paper.
- `piecewiseLinear_shadowing_iff`: combined `(U, U) ∩ (A, A)` classification (`a, b < 1` or
  `a, b > 1`).

## Source correspondence

- Section 6.2 (lines 875–913): Proposition `\ref{p:p-lin}` (opposite-slope cases and full
  classification).

## Formalization Notes

- Proposition `\ref{p:p-lin}` (`main.tex`, lines 875–877) states that `ψ_{a,b,c,c}` with `a, b > 0`
  belongs to `𝒮(U, U) ∪ 𝒮(A, A)` if and only if `a, b < 1` or `a, b > 1`. While this holds for
  `(A, A)` (`piecewiseLinear_average_shadowing_iff`) and `(U, U) ∩ (A, A)`
  (`piecewiseLinear_shadowing_iff`), it fails for `(U, U)`: when `0 < a < 1 < b` and `c < 0`
  (or `0 < b < 1 < a` and `0 < c`), `(U, U)`-shadowing holds
  (`exists_counterexample_piecewiseLinear_uniform`).
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

section PiecewiseLinearOpposite

private lemma tendsto_eventually_ge_average_contra {x y : ℤ → ℝ} {d : ℝ} (hd : 0 < d)
    (hside : (∀ᶠ n : ℕ in atTop, 4 * d ≤ dist (x (n : ℤ)) (y (n : ℤ))) ∨
      (∀ᶠ m : ℕ in atTop, 4 * d ≤ dist (x (-(m : ℤ))) (y (-(m : ℤ))))) :
    ¬ Shadows .average d x y := by
  intro ha
  have htwo : ∀ᶠ N : ℕ in atTop, 3 / 2 * d ≤ twoSidedWindowAvg (fun k ↦ dist (x k) (y k)) N := by
    rw [eventually_atTop]
    rcases hside with hpos | hneg
    · rcases eventually_atTop.mp hpos with ⟨M, hM⟩
      refine ⟨4 * M + 4, fun N hN ↦ ?_⟩
      let S : Finset ℤ := Finset.Icc (M : ℤ) (N : ℤ)
      have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
        have hc : S.card = N - M + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
        rw [hc]; push_cast [show M ≤ N by omega]; ring
      have hsum : (4 * d) * ((N : ℝ) - (M : ℝ) + 1) ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
        calc (4 * d) * ((N : ℝ) - (M : ℝ) + 1)
            = ∑ _ ∈ S, (4 * d) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
          _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
              simp only [S, Finset.mem_Icc] at hk
              have hk_eq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
              rw [← hk_eq]; exact hM k.toNat (by omega)
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                (fun _ _ _ ↦ dist_nonneg)
      rw [twoSidedWindowAvg_def, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
      have hMN : 4 * (M : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast hN
      have hlen : (3 / 4 : ℝ) * (N : ℝ) + 2 ≤ (N : ℝ) - (M : ℝ) + 1 := by linarith
      have h4d : 3 / 2 * d * (2 * (N : ℝ) + 1) ≤ 4 * d * ((3 / 4 : ℝ) * (N : ℝ) + 2) := by
        nlinarith [hd]
      exact h4d.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans hsum)
    · rcases eventually_atTop.mp hneg with ⟨M, hM⟩
      refine ⟨4 * M + 4, fun N hN ↦ ?_⟩
      let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-(M : ℤ))
      have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
        have hc : S.card = N - M + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
        rw [hc]; push_cast [show M ≤ N by omega]; ring
      have hsum : (4 * d) * ((N : ℝ) - (M : ℝ) + 1) ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
        calc (4 * d) * ((N : ℝ) - (M : ℝ) + 1)
            = ∑ _ ∈ S, (4 * d) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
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
      have hMN : 4 * (M : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast hN
      have hlen : (3 / 4 : ℝ) * (N : ℝ) + 2 ≤ (N : ℝ) - (M : ℝ) + 1 := by linarith
      have h4d : 3 / 2 * d * (2 * (N : ℝ) + 1) ≤ 4 * d * ((3 / 4 : ℝ) * (N : ℝ) + 2) := by
        nlinarith [hd]
      exact h4d.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans hsum)
  rcases ((shadows_average_iff.mp ha).eventually_le_of_gt (by linarith : d < 5 / 4 * d)
    |>.and htwo).exists with ⟨N, hle, hge⟩
  linarith

/-- Non-shadowable opposite-slope case `0 < a < 1 < b` with `c = 0`: neither `(U, U)`- nor
`(A, A)`-shadowing holds. -/
theorem not_piecewiseLinear_shadowing_of_lt_one_lt_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) :
    ¬ HasShadowingProp ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) .uniform .uniform ∧
      ¬ HasShadowingProp ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) .average .average := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hex : ∀ ε > 0, ∃ y : ℤ → ℝ,
      IsPseudoTrajectory ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) .uniform ε y ∧
      IsPseudoTrajectory ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) .average ε y ∧
      ∀ x : ℤ → ℝ, IsTrajectory ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) x →
        ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
    intro ε hε
    let y : ℤ → ℝ := fun k ↦
      if k < 0 then -(ε / 2) * (a⁻¹) ^ ((-k - 1).toNat)
      else (ε / 2) * b ^ k.toNat
    have hy_neg_val : ∀ m : ℕ, y (-((m + 1 : ℕ) : ℤ)) = -(ε / 2) * (a⁻¹) ^ m := fun m ↦ by
      dsimp [y]
      rw [ite_eq_left (by omega), show (-(-((m : ℤ) + 1)) - 1).toNat = m by omega]
    have hy_pos_val : ∀ n : ℕ, y (n : ℤ) = (ε / 2) * b ^ n := fun n ↦ by
      dsimp [y]; rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
    have hy_neg_lt : ∀ m : ℕ, y (-((m + 1 : ℕ) : ℤ)) < 0 := fun m ↦ by
      rw [hy_neg_val]
      have : 0 < (ε / 2) * (a⁻¹) ^ m := by positivity
      linarith
    have hy_pos_gt : ∀ n : ℕ, 0 < y (n : ℤ) := fun n ↦ by rw [hy_pos_val]; positivity
    have hpert : perturbationSet ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) y = {-1} := by
      ext k; simp only [mem_perturbationSet_iff, stepGap_singleton, mem_singleton_iff]
      rcases lt_trichotomy k (-1) with hk | rfl | hk
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 2 : ℕ) : ℤ) := ⟨(-k - 2).toNat, by omega⟩
        subst hm
        have hk1 : -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hk1, piecewiseLinear_of_nonpos (hy_neg_lt (m + 1)).le, hy_neg_val (m + 1),
          hy_neg_val m, Real.dist_eq]
        have hstep : a * (-(ε / 2) * (a⁻¹) ^ (m + 1)) + 0 - (-(ε / 2) * (a⁻¹) ^ m) = 0 := by
          rw [pow_succ]
          have h1 : a * (-(ε / 2) * ((a⁻¹) ^ m * a⁻¹)) = -(ε / 2) * (a⁻¹) ^ m * (a * a⁻¹) := by
            ring
          rw [h1, mul_inv_cancel₀ ha0.ne']; ring
        rw [hstep, abs_zero]; exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
      · have h0 : (-1 : ℤ) + 1 = 0 := rfl
        have hm1 : (-1 : ℤ) = -((0 + 1 : ℕ) : ℤ) := rfl
        have hy0 : y 0 = ε / 2 := by simpa using hy_pos_val 0
        rw [h0, hm1, piecewiseLinear_of_nonpos (hy_neg_lt 0).le, hy_neg_val 0,
          hy0, Real.dist_eq, pow_zero, mul_one, add_zero]
        have hdiff : a * -(ε / 2) - ε / 2 = -((a + 1) * (ε / 2)) := by ring
        rw [hdiff, abs_neg, abs_of_pos (by positivity)]
        exact ⟨fun _ ↦ rfl, fun _ ↦ by positivity⟩
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
        have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, piecewiseLinear_of_pos (hy_pos_gt n), hy_pos_val n, hy_pos_val (n + 1),
          Real.dist_eq]
        have hstep : b * ((ε / 2) * b ^ n) + 0 - (ε / 2) * b ^ (n + 1) = 0 := by
          rw [pow_succ']; ring
        rw [hstep, abs_zero]; exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
    have hgap_le :
        stepGap ({piecewiseLinear a b 0} : Set (ℝ → ℝ)) (y (-1)) (y ((-1 : ℤ) + 1)) ≤ ε := by
      have h0 : (-1 : ℤ) + 1 = 0 := rfl
      have hm1 : (-1 : ℤ) = -((0 + 1 : ℕ) : ℤ) := rfl
      have hy0 : y 0 = ε / 2 := by simpa using hy_pos_val 0
      rw [h0, stepGap_singleton, hm1, piecewiseLinear_of_nonpos (hy_neg_lt 0).le, hy_neg_val 0,
        hy0, Real.dist_eq, pow_zero, mul_one, add_zero]
      have hdiff : a * -(ε / 2) - ε / 2 = -((a + 1) * (ε / 2)) := by ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]; nlinarith
    obtain ⟨hy_u, hy_a⟩ := pseudo_uniform_and_average_of_single_le hε hpert hgap_le
    refine ⟨y, hy_u, hy_a, fun x hx ↦ ?_⟩
    rw [isTrajectory_singleton_iff] at hx
    refine not_shadows_of_tendsto_atTop ?_
    by_cases hx0 : x 0 ≤ 0
    · left
      have hx_le : ∀ n : ℕ, x n ≤ 0 := fun n ↦ by
        induction n with
        | zero => exact hx0
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, hx,
            piecewiseLinear_of_nonpos ih]
          nlinarith
      refine tendsto_atTop_mono (fun n ↦ ?_)
        (tendsto_const_add_mul_pow_atTop hb1 (half_pos hε) 0)
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hx_le n, hy_pos_gt n]), hy_pos_val n]
      linarith [hx_le n]
    · right; push Not at hx0
      have hx_pos : ∀ m : ℕ, 0 < x (-(m : ℤ)) := fun m ↦ by
        induction m with
        | zero => simpa using hx0
        | succ m ih =>
          by_contra hle; push Not at hle
          have hstep := hx (-((m + 1 : ℕ) : ℤ))
          rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring,
            piecewiseLinear_of_nonpos hle] at hstep
          nlinarith
      have hainv1 : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
      rw [← tendsto_add_atTop_iff_nat 1]
      refine tendsto_atTop_mono (fun m ↦ ?_)
        (tendsto_const_add_mul_pow_atTop hainv1 (half_pos hε) 0)
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx_pos (m + 1), hy_neg_lt m]), hy_neg_val m]
      linarith [hx_pos (m + 1)]
  refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
  · rcases hasShadowingProp_iff.mp hu 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hex ε hε with ⟨y, hy_u, _, hcontra⟩
    rcases H y hy_u with ⟨x, hx, hshad⟩
    exact (hcontra x hx).1 hshad
  · rcases hasShadowingProp_iff.mp ha 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hex ε hε with ⟨y, _, hy_a, hcontra⟩
    rcases H y hy_a with ⟨x, hx, hshad⟩
    exact (hcontra x hx).2 hshad

/-- Non-shadowable opposite-slope case `0 < a < 1 < b` with `0 < c`: neither `(U, U)`- nor
`(A, A)`-shadowing holds. -/
theorem not_piecewiseLinear_shadowing_of_lt_one_lt_pos {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) (hc : 0 < c) :
    ¬ HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      ¬ HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  let e := piecewiseLinearEquiv ha0 hb0 c
  have hex : ∀ ε > 0, ∃ y : ℤ → ℝ,
      IsPseudoTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform ε y ∧
      IsPseudoTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average ε y ∧
      ∀ x : ℤ → ℝ, IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) x →
        ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
    intro ε hε
    let η : ℝ := ε / 2
    let iterZ : ℝ → ℤ → ℝ := fun u k ↦
      if 0 ≤ k then e^[k.toNat] u else (e.symm)^[(-k).toNat] u
    have hiterZ_traj : ∀ u : ℝ,
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) (iterZ u) := fun u ↦ by
      rw [isTrajectory_singleton_iff]; intro k
      by_cases hk : 0 ≤ k
      · dsimp [iterZ]; rw [ite_eq_left (show 0 ≤ k + 1 by omega), ite_eq_left hk,
          show (k + 1).toNat = k.toNat + 1 by omega, Function.iterate_succ_apply']
        rfl
      · push Not at hk
        by_cases hk1 : k + 1 = 0
        · have heq : k = -1 := by omega
          subst heq
          have h0 : (-1 : ℤ) + 1 = 0 := rfl
          rw [h0]; simp only [iterZ, le_refl, ↓reduceIte, Int.toNat_zero, Function.iterate_zero,
            id_eq, show ¬ (0 : ℤ) ≤ -1 by omega, show (-(-1 : ℤ)).toNat = 1 by decide,
            Function.iterate_one]
          exact (e.apply_symm_apply u).symm
        · dsimp [iterZ]; rw [ite_eq_right (show ¬ 0 ≤ k + 1 by omega), ite_eq_right (not_le.mpr hk),
            show (-k).toNat = (-(k + 1)).toNat + 1 by omega, Function.iterate_succ_apply']
          exact (e.apply_symm_apply _).symm
    let y : ℤ → ℝ := fun k ↦ if k < 0 then iterZ (-η) k else iterZ η k
    have hy_neg_of : ∀ k : ℤ, k < 0 → y k = iterZ (-η) k := fun k hk ↦ by
      dsimp [y]; exact ite_eq_left hk
    have hy_nonneg_of : ∀ k : ℤ, 0 ≤ k → y k = iterZ η k := fun k hk ↦ by
      dsimp [y]; exact ite_eq_right (not_lt.mpr hk)
    have hpert : perturbationSet ({piecewiseLinear a b c} : Set (ℝ → ℝ)) y = {-1} := by
      ext k; simp only [mem_perturbationSet_iff, stepGap_singleton, mem_singleton_iff]
      rcases lt_trichotomy k (-1) with hk | rfl | hk
      · rw [hy_neg_of k (by omega), hy_neg_of (k + 1) (by omega),
          isTrajectory_singleton_iff.mp (hiterZ_traj (-η)) k, dist_self]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
      · have h0 : (-1 : ℤ) + 1 = 0 := rfl
        have hstep := isTrajectory_singleton_iff.mp (hiterZ_traj (-η)) (-1)
        rw [h0] at hstep
        rw [hy_neg_of (-1) (by omega), h0, hy_nonneg_of 0 le_rfl, ← hstep]
        have hleft : iterZ (-η) 0 = -η := by simp [iterZ]
        have hright : iterZ η 0 = η := by simp [iterZ]
        rw [hleft, hright, Real.dist_eq]
        have hdiff : -η - η = -ε := by dsimp [η]; ring
        rw [hdiff, abs_neg, abs_of_pos hε]
        exact ⟨fun _ ↦ rfl, fun _ ↦ hε⟩
      · rw [hy_nonneg_of k (by omega), hy_nonneg_of (k + 1) (by omega),
          isTrajectory_singleton_iff.mp (hiterZ_traj η) k, dist_self]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
    have hgap_le :
        stepGap ({piecewiseLinear a b c} : Set (ℝ → ℝ)) (y (-1)) (y ((-1 : ℤ) + 1)) ≤ ε := by
      have h0 : (-1 : ℤ) + 1 = 0 := rfl
      have hstep := isTrajectory_singleton_iff.mp (hiterZ_traj (-η)) (-1)
      rw [h0] at hstep
      rw [stepGap_singleton, hy_neg_of (-1) (by omega), h0, hy_nonneg_of 0 le_rfl, ← hstep]
      have hleft : iterZ (-η) 0 = -η := by simp [iterZ]
      have hright : iterZ η 0 = η := by simp [iterZ]
      rw [hleft, hright, Real.dist_eq]
      have hdiff : -η - η = -ε := by dsimp [η]; ring
      rw [hdiff, abs_neg, abs_of_pos hε]
    obtain ⟨hy_u, hy_a⟩ := pseudo_uniform_and_average_of_single_le hε hpert hgap_le
    have hf_drift : ∀ z : ℝ, z + c ≤ piecewiseLinear a b c z := fun z ↦ by
      by_cases hz : z ≤ 0
      · rw [piecewiseLinear_of_nonpos hz]; nlinarith
      · push Not at hz; rw [piecewiseLinear_of_pos hz]; nlinarith
    have htraj_drift_pos : ∀ (w : ℤ → ℝ),
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w →
        ∀ n : ℕ, w 0 + (n : ℝ) * c ≤ w n := fun w hw n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
          isTrajectory_singleton_iff.mp hw]
        have h1 := hf_drift (w n); push_cast; linarith
    have htraj_drift_neg : ∀ (w : ℤ → ℝ),
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w →
        ∀ m : ℕ, w (-(m : ℤ)) ≤ w 0 - (m : ℝ) * c := fun w hw m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := isTrajectory_singleton_iff.mp hw (-((m + 1 : ℕ) : ℤ))
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at hstep
        have h1 := hf_drift (w (-((m + 1 : ℕ) : ℤ)))
        push_cast at hstep h1 ⊢; linarith
    have hdiv_fwd : ∀ (w₁ w₂ : ℤ → ℝ),
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w₁ →
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w₂ → w₁ 0 < w₂ 0 →
        Tendsto (fun n : ℕ ↦ dist (w₁ n) (w₂ n)) atTop atTop := by
      intro w₁ w₂ hw₁ hw₂ hlt0
      have hlt_all : ∀ n : ℕ, w₁ n < w₂ n := fun n ↦ by
        induction n with
        | zero => simpa using hlt0
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
            isTrajectory_singleton_iff.mp hw₁, isTrajectory_singleton_iff.mp hw₂]
          exact piecewiseLinear_strictMono ha0 hb0 c ih
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((-w₁ 0) / c)
      have hN₀_pos : ∀ n ≥ N₀, 0 < w₁ n := fun n hn ↦ by
        have h1 : (-w₁ 0) / c < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hn)
        rw [div_lt_iff₀ hc] at h1; linarith [htraj_drift_pos w₁ hw₁ n]
      have hgeom : ∀ k : ℕ,
          (w₂ N₀ - w₁ N₀) * b ^ k ≤ w₂ ((k + N₀ : ℕ) : ℤ) - w₁ ((k + N₀ : ℕ) : ℤ) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hidx : ((k + 1 + N₀ : ℕ) : ℤ) = ((k + N₀ : ℕ) : ℤ) + 1 := by push_cast; ring
          rw [hidx, isTrajectory_singleton_iff.mp hw₁, isTrajectory_singleton_iff.mp hw₂]
          have hw1_pos : 0 < w₁ ((k + N₀ : ℕ) : ℤ) := hN₀_pos (k + N₀) (Nat.le_add_left N₀ k)
          have hw2_pos : 0 < w₂ ((k + N₀ : ℕ) : ℤ) := hw1_pos.trans (hlt_all (k + N₀))
          rw [piecewiseLinear_of_pos hw1_pos, piecewiseLinear_of_pos hw2_pos, pow_succ']
          nlinarith
      rw [← tendsto_add_atTop_iff_nat N₀]
      refine tendsto_atTop_mono (fun k ↦ ?_)
        (tendsto_const_add_mul_pow_atTop hb1 (sub_pos.mpr (hlt_all N₀)) 0)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hlt_all (k + N₀)).le)]
      linarith [hgeom k]
    have hdiv_bwd : ∀ (w₁ w₂ : ℤ → ℝ),
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w₁ →
        IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w₂ → w₁ 0 < w₂ 0 →
        Tendsto (fun m : ℕ ↦ dist (w₁ (-(m : ℤ))) (w₂ (-(m : ℤ)))) atTop atTop := by
      intro w₁ w₂ hw₁ hw₂ hlt0
      have hlt_all : ∀ m : ℕ, w₁ (-(m : ℤ)) < w₂ (-(m : ℤ)) := fun m ↦ by
        induction m with
        | zero => simpa using hlt0
        | succ m ih =>
          by_contra hle; push Not at hle
          have hstep1 := isTrajectory_singleton_iff.mp hw₁ (-((m + 1 : ℕ) : ℤ))
          have hstep2 := isTrajectory_singleton_iff.mp hw₂ (-((m + 1 : ℕ) : ℤ))
          rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at hstep1 hstep2
          have hmono := (piecewiseLinear_strictMono ha0 hb0 c).monotone hle
          rw [← hstep1, ← hstep2] at hmono; linarith
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (w₂ 0 / c)
      have hM₀_nonpos : ∀ m ≥ M₀, w₂ (-(m : ℤ)) ≤ 0 := fun m hm ↦ by
        have h1 : w₂ 0 / c < (m : ℝ) := hM₀.trans_le (by exact_mod_cast hm)
        rw [div_lt_iff₀ hc] at h1; linarith [htraj_drift_neg w₂ hw₂ m]
      have hainv1 : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
      have hgeom : ∀ k : ℕ,
          (w₂ (-(M₀ : ℤ)) - w₁ (-(M₀ : ℤ))) * (a⁻¹) ^ k ≤
            w₂ (-((k + M₀ : ℕ) : ℤ)) - w₁ (-((k + M₀ : ℕ) : ℤ)) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hstep1 := isTrajectory_singleton_iff.mp hw₁ (-((k + 1 + M₀ : ℕ) : ℤ))
          have hstep2 := isTrajectory_singleton_iff.mp hw₂ (-((k + 1 + M₀ : ℕ) : ℤ))
          rw [show -((k + 1 + M₀ : ℕ) : ℤ) + 1 = -((k + M₀ : ℕ) : ℤ) by push_cast; ring]
            at hstep1 hstep2
          have hw2_le : w₂ (-((k + 1 + M₀ : ℕ) : ℤ)) ≤ 0 :=
            hM₀_nonpos (k + 1 + M₀) (Nat.le_add_left M₀ (k + 1))
          have hw1_le : w₁ (-((k + 1 + M₀ : ℕ) : ℤ)) ≤ 0 :=
            (hlt_all (k + 1 + M₀)).le.trans hw2_le
          rw [piecewiseLinear_of_nonpos hw1_le] at hstep1
          rw [piecewiseLinear_of_nonpos hw2_le] at hstep2
          have hlin : w₂ (-((k + M₀ : ℕ) : ℤ)) - w₁ (-((k + M₀ : ℕ) : ℤ)) =
              a * (w₂ (-((k + 1 + M₀ : ℕ) : ℤ)) - w₁ (-((k + 1 + M₀ : ℕ) : ℤ))) := by linarith
          have hmul : a⁻¹ * (w₂ (-((k + M₀ : ℕ) : ℤ)) - w₁ (-((k + M₀ : ℕ) : ℤ))) =
              w₂ (-((k + 1 + M₀ : ℕ) : ℤ)) - w₁ (-((k + 1 + M₀ : ℕ) : ℤ)) := by
            rw [hlin, inv_mul_cancel_left₀ ha0.ne']
          rw [pow_succ', ← mul_assoc, mul_comm _ a⁻¹]
          nlinarith [mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr ha0.le)]
      rw [← tendsto_add_atTop_iff_nat M₀]
      refine tendsto_atTop_mono (fun k ↦ ?_)
        (tendsto_const_add_mul_pow_atTop hainv1 (sub_pos.mpr (hlt_all M₀)) 0)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hlt_all (k + M₀)).le)]
      linarith [hgeom k]
    refine ⟨y, hy_u, hy_a, fun x hx ↦ ?_⟩
    refine not_shadows_of_tendsto_atTop ?_
    by_cases hxeq : x 0 = η
    · right
      have hy_neg : ∀ m : ℕ, y (-((m + 1 : ℕ) : ℤ)) = iterZ (-η) (-((m + 1 : ℕ) : ℤ)) := fun m ↦ by
        dsimp [y]; rw [ite_eq_left (by omega)]
      have hlt0 : iterZ (-η) 0 < x 0 := by
        dsimp [iterZ, η]; rw [hxeq]; dsimp [η]; linarith
      rw [← tendsto_add_atTop_iff_nat 1]
      refine (hdiv_bwd (iterZ (-η)) x (hiterZ_traj (-η)) hx hlt0).comp
        (tendsto_add_atTop_nat 1) |>.congr fun m ↦ ?_
      rw [Function.comp_def, hy_neg m, dist_comm]
    · left
      have hy_pos : ∀ n : ℕ, y (n : ℤ) = iterZ η (n : ℤ) := fun n ↦ by
        dsimp [y]; rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
      have hne : x 0 ≠ iterZ η 0 := by simpa [iterZ] using hxeq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hdiv_fwd x (iterZ η) hx (hiterZ_traj η) hlt).congr fun n ↦ by rw [hy_pos n]
      · exact (hdiv_fwd (iterZ η) x (hiterZ_traj η) hx hgt).congr fun n ↦ by
          rw [hy_pos n, dist_comm]
  refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
  · rcases hasShadowingProp_iff.mp hu 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hex ε hε with ⟨y, hy_u, _, hcontra⟩
    rcases H y hy_u with ⟨x, hx, hshad⟩
    exact (hcontra x hx).1 hshad
  · rcases hasShadowingProp_iff.mp ha 1 zero_lt_one with ⟨ε, hε, H⟩
    rcases hex ε hε with ⟨y, _, hy_a, hcontra⟩
    rcases H y hy_a with ⟨x, hx, hshad⟩
    exact (hcontra x hx).2 hshad

/-- Non-average-shadowable opposite-slope case `0 < a < 1 < b` (`c < 0`, `c = 0`, `c > 0`). -/
theorem not_piecewiseLinear_average_of_lt_one_lt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) (c : ℝ) :
    ¬ HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · let pm : ℝ := c / (1 - a)
    let pp : ℝ := (-c) / (b - 1)
    have hpm_neg : pm < 0 := div_neg_of_neg_of_pos hc (sub_pos.mpr ha1)
    have hpp_pos : 0 < pp := div_pos (neg_pos.mpr hc) (sub_pos.mpr hb1)
    have hpm_fix : piecewiseLinear a b c pm = pm := by
      rw [piecewiseLinear_of_nonpos hpm_neg.le]
      dsimp [pm]; field_simp [show 1 - a ≠ 0 by linarith]; ring
    have hpp_fix : piecewiseLinear a b c pp = pp := by
      rw [piecewiseLinear_of_pos hpp_pos]
      dsimp [pp]; field_simp [show b - 1 ≠ 0 by linarith]; ring
    let y : ℤ → ℝ := fun k ↦ if k < 0 then pm else pp
    have hy_pert : perturbationSet ({piecewiseLinear a b c} : Set (ℝ → ℝ)) y = {-1} := by
      ext k; simp only [mem_perturbationSet_iff, stepGap_singleton, mem_singleton_iff]
      dsimp [y]
      rcases lt_trichotomy k (-1) with hk | rfl | hk
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), hpm_fix, dist_self]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
      · have h0 : (-1 : ℤ) + 1 = 0 := rfl
        rw [h0, ite_eq_left (by omega), ite_eq_right (not_lt.mpr le_rfl), hpm_fix, Real.dist_eq,
          abs_of_neg (by linarith)]
        exact ⟨fun _ ↦ rfl, fun _ ↦ by linarith⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hpp_fix, dist_self]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩
    let d : ℝ := (pp - pm) / 8
    have hd_pos : 0 < d := div_pos (by linarith) (by norm_num)
    rw [hasShadowingProp_iff]; push Not
    refine ⟨d, hd_pos, fun ε hε ↦ ⟨y,
      (isPseudoTrajectory_single_iff.mpr ⟨-1, hy_pert⟩).average_of_single hε.le,
      fun x hx hshad ↦ ?_⟩⟩
    rw [isTrajectory_singleton_iff] at hx
    refine tendsto_eventually_ge_average_contra hd_pos ?_ hshad
    have h4d : 4 * d = (pp - pm) / 2 := by dsimp [d]; ring
    rw [h4d]
    by_cases hx0 : x 0 ≤ (pm + pp) / 2
    · left
      have hx_le : ∀ n : ℕ, x (n : ℤ) ≤ pp - (pp - pm) / 2 := fun n ↦ by
        have hx_mono : ∀ k : ℕ, x (k : ℤ) ≤ (pm + pp) / 2 := fun k ↦ by
          induction k with
          | zero => exact hx0
          | succ k ih =>
            have hstep_le : piecewiseLinear a b c ((pm + pp) / 2) ≤ (pm + pp) / 2 := by
              by_cases hmid : (pm + pp) / 2 ≤ 0
              · rw [piecewiseLinear_of_nonpos hmid]
                have hpm_eq : a * pm + c = pm := by
                  simpa [piecewiseLinear_of_nonpos hpm_neg.le] using hpm_fix
                have hdiff : a * ((pm + pp) / 2) + c - (pm + pp) / 2 =
                    (a - 1) * ((pp - pm) / 2) := by linarith
                nlinarith [ha1]
              · push Not at hmid; rw [piecewiseLinear_of_pos hmid]
                have hpp_eq : b * pp + c = pp := by
                  simpa [piecewiseLinear_of_pos hpp_pos] using hpp_fix
                have hdiff : b * ((pm + pp) / 2) + c - (pm + pp) / 2 =
                    -(b - 1) * ((pp - pm) / 2) := by linarith
                nlinarith [hb1]
            rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hx]
            exact ((piecewiseLinear_strictMono ha0 hb0 c).monotone ih).trans hstep_le
        linarith [hx_mono n]
      exact eventually_atTop.mpr ⟨0, fun n _ ↦ by
        have hyn : y (n : ℤ) = pp := by
          dsimp [y]; exact ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))
        rw [hyn, Real.dist_eq, abs_of_nonpos (by linarith [hx_le n])]; linarith [hx_le n]⟩
    · right; push Not at hx0
      have hx_ge : ∀ m : ℕ, pm + (pp - pm) / 2 ≤ x (-(m : ℤ)) := fun m ↦ by
        have hx_mono : ∀ k : ℕ, (pm + pp) / 2 ≤ x (-(k : ℤ)) := fun k ↦ by
          induction k with
          | zero => simpa using hx0.le
          | succ k ih =>
            by_contra hlt; push Not at hlt
            have hstep_le : piecewiseLinear a b c ((pm + pp) / 2) ≤ (pm + pp) / 2 := by
              by_cases hmid : (pm + pp) / 2 ≤ 0
              · rw [piecewiseLinear_of_nonpos hmid]
                have hpm_eq : a * pm + c = pm := by
                  simpa [piecewiseLinear_of_nonpos hpm_neg.le] using hpm_fix
                nlinarith [ha1]
              · push Not at hmid; rw [piecewiseLinear_of_pos hmid]
                have hpp_eq : b * pp + c = pp := by
                  simpa [piecewiseLinear_of_pos hpp_pos] using hpp_fix
                nlinarith [hb1]
            have hstep := hx (-((k + 1 : ℕ) : ℤ))
            rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hstep
            have hlt2 := (piecewiseLinear_strictMono ha0 hb0 c) hlt
            rw [← hstep] at hlt2; linarith
        linarith [hx_mono m]
      exact eventually_atTop.mpr ⟨1, fun m hm ↦ by
        have hym : y (-(m : ℤ)) = pm := by dsimp [y]; exact ite_eq_left (by omega)
        rw [hym, Real.dist_eq, abs_of_nonneg (by linarith [hx_ge m])]; linarith [hx_ge m]⟩
  · exact (not_piecewiseLinear_shadowing_of_lt_one_lt_zero ha0 ha1 hb1).2
  · exact (not_piecewiseLinear_shadowing_of_lt_one_lt_pos ha0 ha1 hb1 hc).2

/-- Surprise regime of Proposition `\ref{p:p-lin}`: when `0 < a < 1 < b` and `c < 0`,
`piecewiseLinear a b c` satisfies `(U, U)`-shadowing even though it fails `(A, A)`-shadowing.
This refutes the `(U, U)` direction of Proposition `\ref{p:p-lin}` as stated in the source paper
(`arXiv:2501.00834v1`, Section 6.2). -/
theorem piecewiseLinear_uniform_shadowing_of_lt_one_lt_neg {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) (hc : c < 0) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  let e := piecewiseLinearEquiv ha0 hb0 c
  let K : ℝ := max (1 / (1 - a)) (b + 1 + 1 / (1 - a))
  have hKpos : 0 < K := lt_of_lt_of_le (div_pos one_pos (sub_pos.mpr ha1)) (le_max_left _ _)
  let K' : ℝ := max (1 / (b - 1)) K
  have hK'pos : 0 < K' := lt_of_lt_of_le hKpos (le_max_right _ _)
  rw [hasShadowingProp_iff]; intro δ hδ
  let ε : ℝ := min ((-c) / (4 * b)) (δ / (2 * K'))
  have hε0 : 0 < ε := lt_min (div_pos (neg_pos.mpr hc) (by positivity)) (div_pos hδ (by positivity))
  have hε_c : ε ≤ (-c) / (4 * b) := min_le_left _ _
  have hε_K : K' * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * K') := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have h2bε : 2 * b * ε < -c := by
    rw [le_div_iff₀ (by positivity)] at hε_c; linarith [hc]
  have hε_lt_neg_c : ε < -c := by nlinarith [hb1]
  refine ⟨ε, hε0, fun y hy ↦ ?_⟩
  rw [isPseudoTrajectory_uniform_iff] at hy
  have hy_step : ∀ k : ℤ, |piecewiseLinear a b c (y k) - y (k + 1)| ≤ ε := fun k ↦ by
    simpa [stepGap_singleton, Real.dist_eq] using hy k
  have hy_trap : ∀ k : ℤ, y k ≤ 0 → y (k + 1) < 0 := fun k hk ↦ by
    have hle : piecewiseLinear a b c (y k) ≤ c := by
      rw [piecewiseLinear_of_nonpos hk]
      have : a * y k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hk
      linarith
    have hdist := (abs_sub_le_iff.mp (hy_step k)).2
    linarith
  have he_nonpos_closed : ∀ u : ℝ, u ≤ 0 → e u ≤ 0 := fun u hu ↦ by
    rw [piecewiseLinearEquiv_apply, piecewiseLinear_of_nonpos hu]
    have : a * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hu
    linarith
  have he_symm_pos : ∀ u : ℝ, 0 < u → 0 < e.symm u := fun u hu ↦ by
    dsimp only [e]
    rw [piecewiseLinearEquiv_symm_apply, ite_eq_right (not_le.mpr (hc.trans hu))]
    exact mul_pos (inv_pos.mpr hb0) (sub_pos.mpr (hc.trans hu))
  have he_traj : ∀ (w₀ : ℝ) (k₀ : ℤ),
      IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ))
        (fun k ↦ if k₀ ≤ k then e^[(k - k₀).toNat] w₀ else (e.symm)^[(k₀ - k).toNat] w₀) :=
    fun w₀ k₀ ↦ by
      rw [isTrajectory_singleton_iff]; intro k
      by_cases hk : k₀ ≤ k
      · have h1 : k₀ ≤ k + 1 := by omega
        rw [ite_eq_left h1, ite_eq_left hk, show (k + 1 - k₀).toNat = (k - k₀).toNat + 1 by omega,
          Function.iterate_succ_apply']
        rfl
      · push Not at hk
        by_cases hk1 : k + 1 = k₀
        · have heq : k = k₀ - 1 := by omega
          subst heq
          have hle1 : k₀ ≤ k₀ - 1 + 1 := by omega
          have hnot1 : ¬ k₀ ≤ k₀ - 1 := by omega
          rw [ite_eq_left hle1, ite_eq_right hnot1,
            show k₀ - 1 + 1 - k₀ = 0 by omega, Int.toNat_zero, Function.iterate_zero, id_eq,
            show k₀ - (k₀ - 1) = 1 by omega, show (1 : ℤ).toNat = 1 by decide,
            Function.iterate_one]
          exact (e.apply_symm_apply w₀).symm
        · rw [ite_eq_right (show ¬ k₀ ≤ k + 1 by omega), ite_eq_right (not_le.mpr hk),
            show (k₀ - k).toNat = (k₀ - (k + 1)).toNat + 1 by omega, Function.iterate_succ_apply']
          exact (e.apply_symm_apply _).symm
  have hshadow_all_pos : (∀ k : ℤ, 0 < y k) → ∃ x : ℤ → ℝ,
      IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) x ∧ Shadows .uniform δ x y := by
    intro hypos
    let R : ℝ := ε / (b - 1)
    have hR0 : 0 < R := div_pos hε0 (sub_pos.mpr hb1)
    let xN : ℕ → ℤ → ℝ := fun N k ↦
      if (N : ℤ) ≤ k then e^[(k - N).toNat] (y N) else (e.symm)^[((N : ℤ) - k).toNat] (y N)
    have hxN_eq : ∀ (N : ℕ) (m : ℕ), xN N ((N : ℤ) - m) = (e.symm)^[m] (y N) := fun N m ↦ by
      cases m with
      | zero => simp [xN]
      | succ m =>
        dsimp [xN]
        rw [ite_eq_right (by omega), show (N : ℤ) - ((N : ℤ) - ((m : ℤ) + 1)) =
          ((m + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast, Function.iterate_succ_apply]
    have hxN_pos' : ∀ (N m : ℕ), 0 < (e.symm)^[m] (y N) := fun N m ↦ by
      induction m with
      | zero => simpa using hypos N
      | succ m ih => rw [Function.iterate_succ_apply']; exact he_symm_pos _ ih
    have hxN_err : ∀ (N m : ℕ), |xN N ((N : ℤ) - m) - y ((N : ℤ) - m)| ≤ R := fun N m ↦ by
      induction m with
      | zero => simp [xN, hR0.le]
      | succ m ih =>
        have hih' : |(e.symm)^[m] (y N) - y ((N : ℤ) - (m : ℤ))| ≤ R := by
          simpa [hxN_eq] using ih
        rw [hxN_eq]
        have hstep_y := hy_step ((N : ℤ) - ((m + 1 : ℕ) : ℤ))
        have hk1 : (N : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = (N : ℤ) - (m : ℤ) := by push_cast; ring
        rw [hk1] at hstep_y
        have hpos_x : 0 < (e.symm)^[m + 1] (y N) := hxN_pos' N (m + 1)
        have hpos_y : 0 < y ((N : ℤ) - ((m + 1 : ℕ) : ℤ)) := hypos _
        have he_x : piecewiseLinear a b c ((e.symm)^[m + 1] (y N)) = (e.symm)^[m] (y N) := by
          rw [Function.iterate_succ_apply']; exact e.apply_symm_apply _
        have hdiff : b * ((e.symm)^[m + 1] (y N) - y ((N : ℤ) - ((m + 1 : ℕ) : ℤ))) =
            ((e.symm)^[m] (y N) - y ((N : ℤ) - (m : ℤ))) +
              (y ((N : ℤ) - (m : ℤ)) -
                piecewiseLinear a b c (y ((N : ℤ) - ((m + 1 : ℕ) : ℤ)))) := by
          have h1 : piecewiseLinear a b c ((e.symm)^[m + 1] (y N)) =
              b * ((e.symm)^[m + 1] (y N)) + c := piecewiseLinear_of_pos hpos_x
          have h2 : piecewiseLinear a b c (y ((N : ℤ) - ((m + 1 : ℕ) : ℤ))) =
              b * y ((N : ℤ) - ((m + 1 : ℕ) : ℤ)) + c := piecewiseLinear_of_pos hpos_y
          linarith
        have hbmul : b * |(e.symm)^[m + 1] (y N) - y ((N : ℤ) - ((m + 1 : ℕ) : ℤ))| ≤
            |(e.symm)^[m] (y N) - y ((N : ℤ) - (m : ℤ))| + ε := by
          rw [← abs_of_pos hb0, ← abs_mul, hdiff]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rwa [abs_sub_comm]
        have hbd : b * R = R + ε := by
          dsimp [R]; field_simp [show b - 1 ≠ 0 by linarith]; ring
        have hmul_le : b * |(e.symm)^[m + 1] (y N) - y ((N : ℤ) - ((m + 1 : ℕ) : ℤ))| ≤ b * R := by
          linarith [hih']
        exact (mul_le_mul_iff_right₀ hb0).mp hmul_le
    have hmem : ∀ N : ℕ, xN N 0 ∈ Icc (y 0 - R) (y 0 + R) := fun N ↦ by
      have h0 : |xN N 0 - y 0| ≤ R := by simpa using hxN_err N N
      rw [abs_sub_le_iff] at h0; constructor <;> linarith
    obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    let x : ℤ → ℝ := fun k ↦ if 0 ≤ k then e^[k.toNat] x₀ else (e.symm)^[(-k).toNat] x₀
    have he_cont : Continuous (e : ℝ → ℝ) := by
      have heq : (e : ℝ → ℝ) = fun z ↦ if z ≤ 0 then a * z + c else b * z + c :=
        funext (piecewiseLinear_def a b c)
      rw [heq]
      exact Continuous.if_le ((continuous_const.mul continuous_id).add continuous_const)
        ((continuous_const.mul continuous_id).add continuous_const) continuous_id continuous_const
        (by rintro z rfl; ring)
    have he_symm_cont : Continuous (e.symm : ℝ → ℝ) := by
      have heq : (e.symm : ℝ → ℝ) = fun z ↦ if z ≤ c then a⁻¹ * (z - c) else b⁻¹ * (z - c) :=
        funext fun z ↦ rfl
      rw [heq]
      exact Continuous.if_le (continuous_const.mul (continuous_id.sub continuous_const))
        (continuous_const.mul (continuous_id.sub continuous_const)) continuous_id continuous_const
        (by rintro z rfl; ring)
    have hx_lim_k : ∀ k : ℤ, Tendsto (fun j ↦ xN (φ j) k) atTop (nhds (x k)) := fun k ↦ by
      have hconv : Tendsto (fun j ↦ (if 0 ≤ k then e^[k.toNat] (xN (φ j) 0) else
          (e.symm)^[(-k).toNat] (xN (φ j) 0))) atTop (nhds (x k)) := by
        by_cases hk : 0 ≤ k
        · simp only [x, hk, ↓reduceIte]
          exact (he_cont.iterate k.toNat).continuousAt.tendsto.comp hφ_lim
        · simp only [x, hk, ↓reduceIte]
          exact (he_symm_cont.iterate (-k).toNat).continuousAt.tendsto.comp hφ_lim
      refine hconv.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop k.natAbs)
      refine ⟨J, fun j hj ↦ ?_⟩
      have hxN_traj := he_traj (y (φ j)) (φ j)
      have hstep : ∀ (w : ℤ → ℝ), IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w →
          ∀ v : ℤ, w v = if 0 ≤ v then e^[v.toNat] (w 0) else (e.symm)^[(-v).toNat] (w 0) := by
        intro w hw v
        induction v using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have h1 := isTrajectory_singleton_iff.mp hw (n : ℤ)
          rw [ite_eq_left (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega,
            Function.iterate_succ_apply']
          change w ((n : ℤ) + 1) = e (e^[n] (w 0))
          rw [h1]
          have h0le : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
          rw [ih, ite_eq_left h0le, Int.toNat_natCast]; rfl
        | pred n ih =>
          have h1 := isTrajectory_singleton_iff.mp hw (-(n : ℤ) - 1)
          rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h1
          have hnot : ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
          rw [ite_eq_right hnot, show (-(-(n : ℤ) - 1)).toNat = n + 1 by omega,
            Function.iterate_succ_apply']
          have he_apply : e.symm (w (-(n : ℤ))) = w (-(n : ℤ) - 1) := by
            rw [h1]; exact e.symm_apply_apply _
          rw [← he_apply, ih]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · rw [ite_eq_right (by omega), show (-(-(n : ℤ))).toNat = n by omega]
      exact (hstep (xN (φ j)) hxN_traj k).symm
    have hx_traj : IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) x := by
      have h0 := he_traj x₀ 0
      simpa [x] using h0
    refine ⟨x, hx_traj, shadows_uniform_iff.mpr fun k ↦ ?_⟩
    have hk_ev : ∀ᶠ j : ℕ in atTop, |xN (φ j) k - y k| ≤ R := by
      rw [eventually_atTop]
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop k.natAbs)
      refine ⟨J, fun j hj ↦ ?_⟩
      have hm : k ≤ (φ j : ℤ) := by have := hJ j hj; omega
      have heq : ((φ j : ℤ) - ((φ j - k).toNat : ℤ)) = k := by omega
      have hbd := hxN_err (φ j) (φ j - k).toNat
      rwa [heq] at hbd
    have hlim_dist : Tendsto (fun j ↦ |xN (φ j) k - y k|) atTop (nhds |x k - y k|) :=
      ((hx_lim_k k).sub tendsto_const_nhds).abs
    have hleR : |x k - y k| ≤ R := le_of_tendsto hlim_dist hk_ev
    have hR_le_δ : R ≤ δ := by
      have : R ≤ K' * ε := by
        dsimp [R]; rw [← one_div_mul_eq_div]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le
      linarith
    rw [Real.dist_eq]; exact hleR.trans hR_le_δ
  have hshadow_all_nonpos : (∀ k : ℤ, y k ≤ 0) → ∃ x : ℤ → ℝ,
      IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) x ∧ Shadows .uniform δ x y := by
    intro hynonpos
    let R : ℝ := ε / (1 - a)
    have hR0 : 0 < R := div_pos hε0 (sub_pos.mpr ha1)
    let xN : ℕ → ℤ → ℝ := fun N k ↦
      if -(N : ℤ) ≤ k then e^[(k - (-(N : ℤ))).toNat] (y (-(N : ℤ)))
      else (e.symm)^[((-(N : ℤ)) - k).toNat] (y (-(N : ℤ)))
    have hxN_nonpos : ∀ (N n : ℕ), xN N (-(N : ℤ) + n) ≤ 0 := fun N n ↦ by
      induction n with
      | zero => simpa [xN] using hynonpos (-(N : ℤ))
      | succ n ih =>
        have hstep_le : xN N (-(N : ℤ) + (n : ℤ)) ≤ 0 := ih
        have h1 : xN N (-(N : ℤ) + ((n + 1 : ℕ) : ℤ)) =
            e (xN N (-(N : ℤ) + (n : ℤ))) := by
          have h := isTrajectory_singleton_iff.mp (he_traj (y (-(N : ℤ))) (-(N : ℤ)))
            (-(N : ℤ) + (n : ℤ))
          rw [show -(N : ℤ) + (n : ℤ) + 1 = -(N : ℤ) + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h
          exact h
        rw [h1]; exact he_nonpos_closed _ hstep_le
    have hxN_err : ∀ (N n : ℕ), |xN N (-(N : ℤ) + n) - y (-(N : ℤ) + n)| ≤ R := fun N n ↦ by
      induction n with
      | zero => simp [xN, hR0.le]
      | succ n ih =>
        have h1 : xN N (-(N : ℤ) + ((n + 1 : ℕ) : ℤ)) =
            piecewiseLinear a b c (xN N (-(N : ℤ) + (n : ℤ))) := by
          have h := isTrajectory_singleton_iff.mp (he_traj (y (-(N : ℤ))) (-(N : ℤ)))
            (-(N : ℤ) + (n : ℤ))
          rw [show -(N : ℤ) + (n : ℤ) + 1 = -(N : ℤ) + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h
          exact h
        have h2 : (-(N : ℤ) + ((n + 1 : ℕ) : ℤ)) = -(N : ℤ) + (n : ℤ) + 1 := by push_cast; ring
        rw [h1, h2, piecewiseLinear_of_nonpos (hxN_nonpos N n)]
        have hy_np : y (-(N : ℤ) + (n : ℤ)) ≤ 0 := hynonpos _
        have hstep_y := hy_step (-(N : ℤ) + (n : ℤ))
        rw [piecewiseLinear_of_nonpos hy_np] at hstep_y
        have hdiff : (a * xN N (-(N : ℤ) + (n : ℤ)) + c) - y (-(N : ℤ) + (n : ℤ) + 1) =
            a * (xN N (-(N : ℤ) + (n : ℤ)) - y (-(N : ℤ) + (n : ℤ))) +
              ((a * y (-(N : ℤ) + (n : ℤ)) + c) - y (-(N : ℤ) + (n : ℤ) + 1)) := by ring
        rw [hdiff]
        have htri := abs_add_le (a * (xN N (-(N : ℤ) + (n : ℤ)) - y (-(N : ℤ) + (n : ℤ))))
          (a * y (-(N : ℤ) + (n : ℤ)) + c - y (-(N : ℤ) + (n : ℤ) + 1))
        rw [abs_mul, abs_of_pos ha0] at htri
        have hstep_bound : a * R + ε = R := by
          dsimp [R]; field_simp [show 1 - a ≠ 0 by linarith]; ring
        linarith [mul_le_mul_of_nonneg_left ih ha0.le]
    have hmem : ∀ N : ℕ, xN N 0 ∈ Icc (y 0 - R) (y 0 + R) := fun N ↦ by
      have h0 : |xN N 0 - y 0| ≤ R := by simpa using hxN_err N N
      rw [abs_sub_le_iff] at h0; constructor <;> linarith
    obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    let x : ℤ → ℝ := fun k ↦ if 0 ≤ k then e^[k.toNat] x₀ else (e.symm)^[(-k).toNat] x₀
    have he_cont : Continuous (e : ℝ → ℝ) := by
      have heq : (e : ℝ → ℝ) = fun z ↦ if z ≤ 0 then a * z + c else b * z + c :=
        funext (piecewiseLinear_def a b c)
      rw [heq]
      exact Continuous.if_le ((continuous_const.mul continuous_id).add continuous_const)
        ((continuous_const.mul continuous_id).add continuous_const) continuous_id continuous_const
        (by rintro z rfl; ring)
    have he_symm_cont : Continuous (e.symm : ℝ → ℝ) := by
      have heq : (e.symm : ℝ → ℝ) = fun z ↦ if z ≤ c then a⁻¹ * (z - c) else b⁻¹ * (z - c) :=
        funext fun z ↦ rfl
      rw [heq]
      exact Continuous.if_le (continuous_const.mul (continuous_id.sub continuous_const))
        (continuous_const.mul (continuous_id.sub continuous_const)) continuous_id continuous_const
        (by rintro z rfl; ring)
    have hx_lim_k : ∀ k : ℤ, Tendsto (fun j ↦ xN (φ j) k) atTop (nhds (x k)) := fun k ↦ by
      have hconv : Tendsto (fun j ↦ (if 0 ≤ k then e^[k.toNat] (xN (φ j) 0) else
          (e.symm)^[(-k).toNat] (xN (φ j) 0))) atTop (nhds (x k)) := by
        by_cases hk : 0 ≤ k
        · simp only [x, hk, ↓reduceIte]
          exact (he_cont.iterate k.toNat).continuousAt.tendsto.comp hφ_lim
        · simp only [x, hk, ↓reduceIte]
          exact (he_symm_cont.iterate (-k).toNat).continuousAt.tendsto.comp hφ_lim
      refine hconv.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨0, fun j _ ↦ ?_⟩
      have hxN_traj := he_traj (y (-(φ j : ℤ))) (-(φ j : ℤ))
      have hstep : ∀ (w : ℤ → ℝ), IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) w →
          ∀ v : ℤ, w v = if 0 ≤ v then e^[v.toNat] (w 0) else (e.symm)^[(-v).toNat] (w 0) := by
        intro w hw v
        induction v using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have h1 := isTrajectory_singleton_iff.mp hw (n : ℤ)
          rw [ite_eq_left (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega,
            Function.iterate_succ_apply']
          change w ((n : ℤ) + 1) = e (e^[n] (w 0))
          rw [h1]
          have h0le : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
          rw [ih, ite_eq_left h0le, Int.toNat_natCast]; rfl
        | pred n ih =>
          have h1 := isTrajectory_singleton_iff.mp hw (-(n : ℤ) - 1)
          rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h1
          have hnot : ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
          rw [ite_eq_right hnot, show (-(-(n : ℤ) - 1)).toNat = n + 1 by omega,
            Function.iterate_succ_apply']
          have he_apply : e.symm (w (-(n : ℤ))) = w (-(n : ℤ) - 1) := by
            rw [h1]; exact e.symm_apply_apply _
          rw [← he_apply, ih]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · rw [ite_eq_right (by omega), show (-(-(n : ℤ))).toNat = n by omega]
      exact (hstep (xN (φ j)) hxN_traj k).symm
    have hx_traj : IsTrajectory ({piecewiseLinear a b c} : Set (ℝ → ℝ)) x := by
      have h0 := he_traj x₀ 0
      simpa [x] using h0
    refine ⟨x, hx_traj, shadows_uniform_iff.mpr fun k ↦ ?_⟩
    have hk_ev : ∀ᶠ j : ℕ in atTop, |xN (φ j) k - y k| ≤ R := by
      rw [eventually_atTop]
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop k.natAbs)
      refine ⟨J, fun j hj ↦ ?_⟩
      have hge : -(φ j : ℤ) ≤ k := by have := hJ j hj; omega
      have heq : (-(φ j : ℤ) + (((k + (φ j : ℤ)).toNat : ℕ) : ℤ)) = k := by omega
      have hbd := hxN_err (φ j) (k + (φ j : ℤ)).toNat
      rwa [heq] at hbd
    have hlim_dist : Tendsto (fun j ↦ |xN (φ j) k - y k|) atTop (nhds |x k - y k|) :=
      ((hx_lim_k k).sub tendsto_const_nhds).abs
    have hleR : |x k - y k| ≤ R := le_of_tendsto hlim_dist hk_ev
    have hR_le_δ : R ≤ δ := by
      have : R ≤ K' * ε := by
        dsimp [R]; rw [← one_div_mul_eq_div]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε0.le
      linarith
    rw [Real.dist_eq]; exact hleR.trans hR_le_δ
  by_cases hall_pos : ∀ k : ℤ, 0 < y k
  · exact hshadow_all_pos hall_pos
  · push Not at hall_pos
    by_cases hall_nonpos : ∀ k : ℤ, y k ≤ 0
    · exact hshadow_all_nonpos hall_nonpos
    · push Not at hall_nonpos
      rcases hall_pos with ⟨k_neg, hk_neg⟩
      rcases hall_nonpos with ⟨k_pos, hk_pos⟩
      have hk_ord : k_pos < k_neg := by
        by_contra hle; push Not at hle
        have hstep_le : ∀ n : ℕ, y (k_neg + n) ≤ 0 := fun n ↦ by
          induction n with
          | zero => simpa using hk_neg
          | succ n ih =>
            rw [show k_neg + ((n + 1 : ℕ) : ℤ) = k_neg + (n : ℤ) + 1 by push_cast; ring]
            exact (hy_trap _ ih).le
        have hbad := hstep_le (k_pos - k_neg).toNat
        rw [show k_neg + (((k_pos - k_neg).toNat : ℕ) : ℤ) = k_pos by omega] at hbad
        linarith
      let S : Finset ℕ := (Finset.range (k_neg - k_pos + 1).toNat).filter
        (fun d ↦ y (k_pos + (d : ℤ)) ≤ 0)
      have hSne : S.Nonempty := ⟨(k_neg - k_pos).toNat, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          rw [show k_pos + (((k_neg - k_pos).toNat : ℕ) : ℤ) = k_neg by omega]
          exact hk_neg⟩⟩
      set d₀ := S.min' hSne
      have hd₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hd₀_pos : 1 ≤ d₀ := by
        by_contra h0; have hd0 : d₀ = 0 := by omega
        have hle0 : y (k_pos + (d₀ : ℤ)) ≤ 0 := hd₀_mem.2
        rw [hd0] at hle0; simp at hle0; linarith
      set t₀ : ℤ := k_pos + (d₀ : ℤ)
      have ht₀_le : y t₀ ≤ 0 := hd₀_mem.2
      have hprev_pos : 0 < y (t₀ - 1) := by
        by_contra hle; push Not at hle
        have hmin := Finset.min'_le S (d₀ - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hd₀_mem.1; omega),
            by simpa [t₀, show k_pos + ((d₀ - 1 : ℕ) : ℤ) = t₀ - 1 by omega] using hle⟩)
        omega
      have hy_before_pos : ∀ k : ℤ, k < t₀ → 0 < y k := by
        intro k hk; by_contra hle; push Not at hle
        have hstep_le : ∀ n : ℕ, y (k + n) ≤ 0 := fun n ↦ by
          induction n with
          | zero => simpa using hle
          | succ n ih =>
            rw [show k + ((n + 1 : ℕ) : ℤ) = k + (n : ℤ) + 1 by push_cast; ring]
            exact (hy_trap _ ih).le
        have hbad := hstep_le ((t₀ - 1) - k).toNat
        rw [show k + ((((t₀ - 1) - k).toNat : ℕ) : ℤ) = t₀ - 1 by omega] at hbad
        linarith
      have hy_after_nonpos : ∀ k : ℤ, t₀ ≤ k → y k ≤ 0 := by
        intro k hk
        have hstep_le : ∀ n : ℕ, y (t₀ + n) ≤ 0 := fun n ↦ by
          induction n with
          | zero => simpa using ht₀_le
          | succ n ih =>
            rw [show t₀ + ((n + 1 : ℕ) : ℤ) = t₀ + (n : ℤ) + 1 by push_cast; ring]
            exact (hy_trap _ ih).le
        have h := hstep_le (k - t₀).toNat
        rwa [show t₀ + (((k - t₀).toNat : ℕ) : ℤ) = k by omega] at h
      let x : ℤ → ℝ := fun k ↦
        if t₀ - 1 ≤ k then e^[(k - (t₀ - 1)).toNat] (y (t₀ - 1))
        else (e.symm)^[((t₀ - 1) - k).toNat] (y (t₀ - 1))
      refine ⟨x, he_traj (y (t₀ - 1)) (t₀ - 1), shadows_uniform_iff.mpr fun k ↦ ?_⟩
      have hx_before_eq : ∀ m : ℕ, x ((t₀ - 1) - m) = (e.symm)^[m] (y (t₀ - 1)) := fun m ↦ by
        cases m with
        | zero => simp [x]
        | succ m =>
          dsimp [x]
          rw [ite_eq_right (by omega), show (t₀ - 1) - ((t₀ - 1) - ((m : ℤ) + 1)) =
            ((m + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast, Function.iterate_succ_apply]
      have hx_before_pos : ∀ m : ℕ, 0 < x ((t₀ - 1) - m) := fun m ↦ by
        rw [hx_before_eq]
        induction m with
        | zero => simpa using hprev_pos
        | succ m ih => rw [Function.iterate_succ_apply']; exact he_symm_pos _ ih
      have hx_before_err : ∀ m : ℕ, |x ((t₀ - 1) - m) - y ((t₀ - 1) - m)| ≤ ε / (b - 1) := by
        intro m; induction m with
        | zero =>
          have h0 : x ((t₀ - 1) - (0 : ℕ)) = y (t₀ - 1) := by simp [x]
          rw [h0, CharP.cast_eq_zero, sub_zero, sub_self, abs_zero]; positivity
        | succ m ih =>
          have hk1 : (t₀ - 1) - ((m + 1 : ℕ) : ℤ) + 1 = (t₀ - 1) - (m : ℤ) := by push_cast; ring
          have hstep_x := isTrajectory_singleton_iff.mp (he_traj (y (t₀ - 1)) (t₀ - 1))
            ((t₀ - 1) - ((m + 1 : ℕ) : ℤ))
          change x ((t₀ - 1) - ((m + 1 : ℕ) : ℤ) + 1) =
            piecewiseLinear a b c (x ((t₀ - 1) - ((m + 1 : ℕ) : ℤ))) at hstep_x
          rw [hk1, piecewiseLinear_of_pos (hx_before_pos (m + 1))] at hstep_x
          have hstep_y := hy_step ((t₀ - 1) - ((m + 1 : ℕ) : ℤ))
          have hy_p : 0 < y ((t₀ - 1) - ((m + 1 : ℕ) : ℤ)) := hy_before_pos _ (by omega)
          rw [hk1, piecewiseLinear_of_pos hy_p] at hstep_y
          have hdiff : b * (x ((t₀ - 1) - ((m + 1 : ℕ) : ℤ)) - y ((t₀ - 1) - ((m + 1 : ℕ) : ℤ))) =
              (x ((t₀ - 1) - (m : ℤ)) - y ((t₀ - 1) - (m : ℤ))) +
                (y ((t₀ - 1) - (m : ℤ)) - (b * y ((t₀ - 1) - ((m + 1 : ℕ) : ℤ)) + c)) := by
            linarith
          have hbmul : b * |x ((t₀ - 1) - ((m + 1 : ℕ) : ℤ)) - y ((t₀ - 1) - ((m + 1 : ℕ) : ℤ))| ≤
              |x ((t₀ - 1) - (m : ℤ)) - y ((t₀ - 1) - (m : ℤ))| + ε := by
            rw [← abs_of_pos hb0, ← abs_mul, hdiff]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rwa [abs_sub_comm]
          have hbd : b * (ε / (b - 1)) = ε / (b - 1) + ε := by
            field_simp [show b - 1 ≠ 0 by linarith]; ring
          have hmul_le :
              b * |x ((t₀ - 1) - ((m + 1 : ℕ) : ℤ)) - y ((t₀ - 1) - ((m + 1 : ℕ) : ℤ))| ≤
                b * (ε / (b - 1)) := by linarith
          exact (mul_le_mul_iff_right₀ hb0).mp hmul_le
      have hxt0 : x t₀ = piecewiseLinear a b c (y (t₀ - 1)) := by
        have h := isTrajectory_singleton_iff.mp (he_traj (y (t₀ - 1)) (t₀ - 1)) (t₀ - 1)
        change x (t₀ - 1 + 1) = piecewiseLinear a b c (x (t₀ - 1)) at h
        rw [show t₀ - 1 + 1 = t₀ by ring] at h
        simpa [x] using h
      have hxt0_err : |x t₀ - y t₀| ≤ ε := by
        have hy_t := hy_step (t₀ - 1)
        rw [show t₀ - 1 + 1 = t₀ by ring] at hy_t
        rwa [hxt0]
      have hxt0_le : x t₀ ≤ ε := by
        have := (abs_sub_le_iff.mp hxt0_err).1
        linarith
      have hxt1_nonpos : x (t₀ + 1) ≤ 0 := by
        have h : x (t₀ + 1) = piecewiseLinear a b c (x t₀) :=
          isTrajectory_singleton_iff.mp (he_traj (y (t₀ - 1)) (t₀ - 1)) t₀
        rw [h]
        by_cases hx_le : x t₀ ≤ 0
        · rw [piecewiseLinear_of_nonpos hx_le]
          have : a * x t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hx_le
          linarith
        · push Not at hx_le
          rw [piecewiseLinear_of_pos hx_le]
          nlinarith
      have hxt1_err : |x (t₀ + 1) - y (t₀ + 1)| ≤ (b + 1) * ε := by
        have h1 : x (t₀ + 1) = piecewiseLinear a b c (x t₀) :=
          isTrajectory_singleton_iff.mp (he_traj (y (t₀ - 1)) (t₀ - 1)) t₀
        have hy1 := hy_step t₀
        have hy_fp : piecewiseLinear a b c (y t₀) = a * y t₀ + c :=
          piecewiseLinear_of_nonpos ht₀_le
        have hf_lip : |piecewiseLinear a b c (x t₀) - piecewiseLinear a b c (y t₀)| ≤
            b * |x t₀ - y t₀| := by
          rw [hy_fp]
          by_cases hx_le : x t₀ ≤ 0
          · rw [piecewiseLinear_of_nonpos hx_le]
            have hdiff : a * x t₀ + c - (a * y t₀ + c) = a * (x t₀ - y t₀) := by ring
            rw [hdiff, abs_mul, abs_of_pos ha0]
            exact mul_le_mul_of_nonneg_right (ha1.le.trans hb1.le) (abs_nonneg _)
          · push Not at hx_le
            rw [piecewiseLinear_of_pos hx_le]
            have hdiff : b * x t₀ + c - (a * y t₀ + c) = b * x t₀ + a * (-y t₀) := by ring
            rw [hdiff, abs_of_nonneg (by nlinarith [ht₀_le]),
              abs_of_nonneg (sub_nonneg.mpr (ht₀_le.trans hx_le.le))]
            nlinarith [ha1, hb1, ht₀_le]
        rw [h1]
        have hsplit : piecewiseLinear a b c (x t₀) - y (t₀ + 1) =
            (piecewiseLinear a b c (x t₀) - piecewiseLinear a b c (y t₀)) +
              (piecewiseLinear a b c (y t₀) - y (t₀ + 1)) := by ring
        rw [hsplit]
        calc |piecewiseLinear a b c (x t₀) - piecewiseLinear a b c (y t₀) +
                (piecewiseLinear a b c (y t₀) - y (t₀ + 1))|
            ≤ |piecewiseLinear a b c (x t₀) - piecewiseLinear a b c (y t₀)| +
                |piecewiseLinear a b c (y t₀) - y (t₀ + 1)| := abs_add_le _ _
          _ ≤ b * |x t₀ - y t₀| + ε := add_le_add hf_lip hy1
          _ ≤ b * ε + ε := add_le_add (mul_le_mul_of_nonneg_left hxt0_err hb0.le) le_rfl
          _ = (b + 1) * ε := by ring
      have hx_after_nonpos : ∀ n : ℕ, x (t₀ + 1 + n) ≤ 0 := fun n ↦ by
        induction n with
        | zero => simpa using hxt1_nonpos
        | succ n ih =>
          have h1 : x (t₀ + 1 + (n : ℤ) + 1) = piecewiseLinear a b c (x (t₀ + 1 + (n : ℤ))) :=
            isTrajectory_singleton_iff.mp (he_traj (y (t₀ - 1)) (t₀ - 1)) (t₀ + 1 + n)
          rw [show t₀ + 1 + ((n + 1 : ℕ) : ℤ) = t₀ + 1 + (n : ℤ) + 1 by push_cast; ring, h1,
            piecewiseLinear_of_nonpos ih]
          have : a * x (t₀ + 1 + (n : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le ih
          linarith
      have hx_after_err : ∀ n : ℕ,
          |x (t₀ + 1 + n) - y (t₀ + 1 + n)| ≤ (b + 1 + 1 / (1 - a)) * ε := by
        intro n; induction n with
        | zero =>
          simp only [CharP.cast_eq_zero, add_zero]
          refine hxt1_err.trans ?_
          have h0le : 0 ≤ 1 / (1 - a) * ε := by positivity
          linarith
        | succ n ih =>
          have hidx : t₀ + 1 + ((n + 1 : ℕ) : ℤ) = t₀ + 1 + (n : ℤ) + 1 := by push_cast; ring
          have h1 : x (t₀ + 1 + (n : ℤ) + 1) = piecewiseLinear a b c (x (t₀ + 1 + (n : ℤ))) :=
            isTrajectory_singleton_iff.mp (he_traj (y (t₀ - 1)) (t₀ - 1)) (t₀ + 1 + n)
          rw [hidx, h1, piecewiseLinear_of_nonpos (hx_after_nonpos n)]
          have hy_n := hy_step (t₀ + 1 + n)
          have hy_np : y (t₀ + 1 + n) ≤ 0 := hy_after_nonpos _ (by omega)
          rw [piecewiseLinear_of_nonpos hy_np] at hy_n
          have hdiff : a * x (t₀ + 1 + (n : ℤ)) + c - y (t₀ + 1 + (n : ℤ) + 1) =
              a * (x (t₀ + 1 + (n : ℤ)) - y (t₀ + 1 + (n : ℤ))) +
                (a * y (t₀ + 1 + (n : ℤ)) + c - y (t₀ + 1 + (n : ℤ) + 1)) := by ring
          rw [hdiff]
          have hstep_bound : a * ((b + 1 + 1 / (1 - a)) * ε) + ε ≤ (b + 1 + 1 / (1 - a)) * ε := by
            have hid : a * (1 / (1 - a)) + 1 = 1 / (1 - a) := by
              field_simp [show 1 - a ≠ 0 by linarith]; ring
            have hmul : a * ((b + 1 + 1 / (1 - a)) * ε) + ε =
                (a * (b + 1) + (a * (1 / (1 - a)) + 1)) * ε := by ring
            rw [hmul, hid]
            have hle : a * (b + 1) ≤ b + 1 :=
              mul_le_of_le_one_left (by positivity) ha1.le
            nlinarith [hε0]
          calc |a * (x (t₀ + 1 + (n : ℤ)) - y (t₀ + 1 + (n : ℤ))) +
                  (a * y (t₀ + 1 + (n : ℤ)) + c - y (t₀ + 1 + (n : ℤ) + 1))|
              ≤ a * |x (t₀ + 1 + (n : ℤ)) - y (t₀ + 1 + (n : ℤ))| +
                  |a * y (t₀ + 1 + (n : ℤ)) + c - y (t₀ + 1 + (n : ℤ) + 1)| := by
                have h := abs_add_le (a * (x (t₀ + 1 + (n : ℤ)) - y (t₀ + 1 + (n : ℤ))))
                  (a * y (t₀ + 1 + (n : ℤ)) + c - y (t₀ + 1 + (n : ℤ) + 1))
                rwa [abs_mul, abs_of_pos ha0] at h
            _ ≤ a * ((b + 1 + 1 / (1 - a)) * ε) + ε :=
                add_le_add (mul_le_mul_of_nonneg_left ih ha0.le) hy_n
            _ ≤ (b + 1 + 1 / (1 - a)) * ε := hstep_bound
      rw [Real.dist_eq]
      rcases lt_trichotomy k t₀ with hk | rfl | hk
      · have heq : (t₀ - 1) - ((t₀ - 1 - k).toNat : ℤ) = k := by omega
        have hbd := hx_before_err (t₀ - 1 - k).toNat
        rw [heq] at hbd
        have hle1 : ε / (b - 1) ≤ K' * ε := by
          rw [← one_div_mul_eq_div]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le
        linarith
      · have h1le : 1 ≤ K' := by
          have : 1 ≤ 1 / (1 - a) := one_le_one_div (sub_pos.mpr ha1) (by linarith)
          exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
        have hle1 : ε ≤ K' * ε := le_mul_of_one_le_left hε0.le h1le
        linarith [hxt0_err]
      · have heq : t₀ + 1 + ((k - (t₀ + 1)).toNat : ℤ) = k := by omega
        have hbd := hx_after_err (k - (t₀ + 1)).toNat
        rw [heq] at hbd
        have hle1 : (b + 1 + 1 / (1 - a)) * ε ≤ K' * ε :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε0.le
        linarith

/-- Symmetric surprise regime of Proposition `\ref{p:p-lin}`: when `0 < b < 1 < a` and `0 < c`,
`piecewiseLinear a b c` satisfies `(U, U)`-shadowing even though it fails `(A, A)`-shadowing. -/
theorem piecewiseLinear_uniform_shadowing_of_gt_one_lt_pos {a b c : ℝ} (ha1 : 1 < a)
    (hb0 : 0 < b) (hb1 : b < 1) (hc : 0 < c) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform :=
  (hasShadowingProp_piecewiseLinear_swap_iff a b c .uniform .uniform).mpr
    (piecewiseLinear_uniform_shadowing_of_lt_one_lt_neg hb0 hb1 ha1 (neg_lt_zero.mpr hc))

/-- Symmetric non-average-shadowable opposite-slope case `0 < b < 1 < a`. -/
theorem not_piecewiseLinear_average_of_gt_one_lt {a b : ℝ} (ha1 : 1 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (c : ℝ) :
    ¬ HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average := fun h ↦
  not_piecewiseLinear_average_of_lt_one_lt hb0 hb1 ha1 (-c)
    ((hasShadowingProp_piecewiseLinear_swap_iff a b c .average .average).mp h)

/-- Symmetric non-shadowable opposite-slope cases `0 < b < 1 < a` with `c = 0` or `c < 0`. -/
theorem not_piecewiseLinear_uniform_of_gt_one_lt_nonpos {a b c : ℝ} (ha1 : 1 < a)
    (hb0 : 0 < b) (hb1 : b < 1) (hc : c ≤ 0) :
    ¬ HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform := by
  rcases eq_or_lt_of_le hc with rfl | hcneg
  · have h := (not_piecewiseLinear_shadowing_of_lt_one_lt_zero hb0 hb1 ha1).1
    exact fun hu ↦ h (by
      have hu' := (hasShadowingProp_piecewiseLinear_swap_iff a b 0 .uniform .uniform).mp hu
      simpa using hu')
  · have h := (not_piecewiseLinear_shadowing_of_lt_one_lt_pos hb0 hb1 ha1 (neg_pos.mpr hcneg)).1
    exact fun hu ↦ h ((hasShadowingProp_piecewiseLinear_swap_iff a b c .uniform .uniform).mp hu)

/-- Average-shadowing classification (`Proposition \ref{p:p-lin}`, `(A, A)` part): for `a, b > 0`,
`piecewiseLinear a b c` belongs to `𝒮(A, A)` if and only if `(a < 1 ∧ b < 1)` or
`(1 < a ∧ 1 < b)`. -/
theorem piecewiseLinear_average_shadowing_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average ↔
      ((a < 1 ∧ b < 1) ∨ (1 < a ∧ 1 < b)) := by
  constructor
  · intro hshad
    rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
    · rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
      · exact Or.inl ⟨ha_lt, hb_lt⟩
      · exact absurd hshad (not_piecewiseLinear_shadowing_of_b_eq_one (c := c) ha).2
      · exact absurd hshad (not_piecewiseLinear_average_of_lt_one_lt ha ha_lt hb_gt c)
    · exact absurd hshad (not_piecewiseLinear_shadowing_of_a_eq_one (c := c) hb).2
    · rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
      · exact absurd hshad (not_piecewiseLinear_average_of_gt_one_lt ha_gt hb hb_lt c)
      · exact absurd hshad (not_piecewiseLinear_shadowing_of_b_eq_one (c := c) ha).2
      · exact Or.inr ⟨ha_gt, hb_gt⟩
  · rintro (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩)
    · exact (piecewiseLinear_shadowing_of_lt_one ha ha1 hb hb1 c).2
    · exact (piecewiseLinear_shadowing_of_gt_one ha1 hb1 c).2

/-- Uniform-shadowing classification (sharp correction to Proposition `\ref{p:p-lin}`): for
`a, b > 0`, `piecewiseLinear a b c` belongs to `𝒮(U, U)` if and only if `(a < 1 ∧ b < 1)`,
`(1 < a ∧ 1 < b)`, `(a < 1 ∧ 1 < b ∧ c < 0)`, or `(1 < a ∧ b < 1 ∧ 0 < c)`. -/
theorem piecewiseLinear_uniform_shadowing_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform ↔
      ((a < 1 ∧ b < 1) ∨ (1 < a ∧ 1 < b) ∨
        (a < 1 ∧ 1 < b ∧ c < 0) ∨ (1 < a ∧ b < 1 ∧ 0 < c)) := by
  constructor
  · intro hshad
    rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
    · rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
      · exact Or.inl ⟨ha_lt, hb_lt⟩
      · exact absurd hshad (not_piecewiseLinear_shadowing_of_b_eq_one (c := c) ha).1
      · rcases lt_trichotomy c 0 with hc | rfl | hc
        · exact Or.inr (Or.inr (Or.inl ⟨ha_lt, hb_gt, hc⟩))
        · exact absurd hshad (not_piecewiseLinear_shadowing_of_lt_one_lt_zero ha ha_lt hb_gt).1
        · exact absurd hshad (not_piecewiseLinear_shadowing_of_lt_one_lt_pos ha ha_lt hb_gt hc).1
    · exact absurd hshad (not_piecewiseLinear_shadowing_of_a_eq_one (c := c) hb).1
    · rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
      · rcases le_or_gt c 0 with hc | hc
        · exact absurd hshad (not_piecewiseLinear_uniform_of_gt_one_lt_nonpos ha_gt hb hb_lt hc)
        · exact Or.inr (Or.inr (Or.inr ⟨ha_gt, hb_lt, hc⟩))
      · exact absurd hshad (not_piecewiseLinear_shadowing_of_b_eq_one (c := c) ha).1
      · exact Or.inr (Or.inl ⟨ha_gt, hb_gt⟩)
  · rintro (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1, hc⟩ | ⟨ha1, hb1, hc⟩)
    · exact (piecewiseLinear_shadowing_of_lt_one ha ha1 hb hb1 c).1
    · exact (piecewiseLinear_shadowing_of_gt_one ha1 hb1 c).1
    · exact piecewiseLinear_uniform_shadowing_of_lt_one_lt_neg ha ha1 hb1 hc
    · exact piecewiseLinear_uniform_shadowing_of_gt_one_lt_pos ha1 hb hb1 hc

/-- Explicit counterexample to the forward `(U, U) ∪ (A, A)` direction of Proposition
`\ref{p:p-lin}` (`main.tex`, lines 875–877): the map
`piecewiseLinear (1/2) 2 (-1)` has opposite slopes `0 < 1/2 < 1 < 2`, fails `(A, A)`-shadowing,
yet satisfies `(U, U)`-shadowing. -/
theorem exists_counterexample_piecewiseLinear_uniform :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ ¬ ((a < 1 ∧ b < 1) ∨ (1 < a ∧ 1 < b)) ∧
      HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      ¬ HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average :=
  ⟨1 / 2, 2, -1, by norm_num, by norm_num, by norm_num,
    piecewiseLinear_uniform_shadowing_of_lt_one_lt_neg (by norm_num) (by norm_num) one_lt_two
      (by norm_num),
    not_piecewiseLinear_average_of_lt_one_lt (by norm_num) (by norm_num) one_lt_two (-1)⟩

/-- Combined `(U, U) ∩ (A, A)` characterization: for `a, b > 0`, `piecewiseLinear a b c` belongs
to `𝒮(U, U) ∩ 𝒮(A, A)` if and only if `a, b < 1` or `a, b > 1`. -/
theorem piecewiseLinear_shadowing_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average) ↔
    ((a < 1 ∧ b < 1) ∨ (1 < a ∧ 1 < b)) := by
  constructor
  · intro h; exact (piecewiseLinear_average_shadowing_iff ha hb).mp h.2
  · rintro (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩)
    · exact piecewiseLinear_shadowing_of_lt_one ha ha1 hb hb1 c
    · exact piecewiseLinear_shadowing_of_gt_one ha1 hb1 c

end PiecewiseLinearOpposite

end Papers.arxiv_2501_00834
