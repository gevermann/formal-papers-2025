module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Cherkaoui, Indrakshi Dey,
   "Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks",
   arXiv:2511.12325, https://arxiv.org/abs/2511.12325. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12325.DevaneyChaos
public import Papers.arxiv_2511_12325.ParryErgodic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Refutations of Theorem 2.4 and Corollary 2.6 (`arXiv:2511.12325`)

This module proves unconditionally under standard Lean axioms that Theorem 2.4 (`main.tex:133-135`)
and Corollary 2.6 (`main.tex:157-159`) of Cherkaoui and Dey (`arXiv:2511.12325`) are false as
stated under all standing and local hypotheses of the paper, and provides an unconditional
non-degenerate witness showing that all standing hypotheses are jointly inhabited.

## Mathematical mechanism of the refutations

1. **Concrete parameter `β = √2 ∈ ℬ`**: Since `√2` is irrational and `1 < √2 < 2`, we have
   `⌊√2⌋₊ = 1`, so `a_m ∈ {0, 1}` and the thresholding rule (`main.tex:141-148`) gives `b_m = a_m`.
   Whenever `a_m = 1`, the next iterate satisfies `T_{√2}^{m+1}(x) < √2 - 1` and
   `T_{√2}^{m+2}(x) < 2 - √2 < 1 / √2`, forcing `a_{m+1} = 0` and `a_{m+2} = 0`.
   - For `n = 1`: every `1` is followed by at least two `0`s, so the frequency of `1` in
     `φ_{√2, x₀}` is bounded above by `(N + 2) / (3 N) → 1 / 3 < 1 / 2` for *every* `x₀ ∈ [0, 1)`.
   - For `n ≥ 2`: the word `2 ^ n - 1` (all `1`s) requires two adjacent `1`s and therefore occurs
     with frequency `0 ≠ 2^{-n}` for *every* `x₀ ∈ [0, 1)`.
   - Moreover, for `β = √2` the refutation holds not only for the paper's thresholding rule but
     for *every* digitwise binary map `g : ℕ → Bool` (`refute_theorem_2_4_any_digitMap`).
2. **Structural Parry-measure bias (`parryMeasure_binaryDigit_zero_gt_half`)**: Because the Parry
   density `h_β` is antitone and strictly positive on `[0, 1)`, for *every* `β ∈ ℬ` with `Odd ⌊β⌋₊`
   (in particular every irrational `β ∈ (1, 2)`), the threshold cutoff `c = (⌊β⌋₊ + 1) / (2 β)`
   satisfies `c > 1 / 2`, yielding `μ_β({x | b_0(x) = 0}) > 1 / 2 > μ_β({x | b_0(x) = 1})`. This
   directly refutes the equidistribution claim used in the proof of Theorem 2.4 (`main.tex:138`).
3. **Corollary 2.6 (`main.tex:157-159`)**: Both for `C = [0, 1) = I_{0,0}` (where `τ_C(k) = k`)
   and for the proper dyadic interval `C = [0, 1 / 2) = I_{1,0}` (with `0 < μ_{√2}(C) < 1`),
   the sampled sequence `s_k = φ_{√2, x₀}(τ_C(k))` fails to be uniformly distributed in
   `Fin (2 ^ n)` for every `n ≥ 1`.

## Main results

- `Papers.arxiv_2511_12325.standing_hypotheses_nonvacuous`: unconditional joint non-vacuity of
  all standing hypotheses (`β ∈ ℬ`, proper dyadic convex `C` with `0 < μ_β(C) < 1`, Devaney
  chaos, and Parry ergodicity).
- `Papers.arxiv_2511_12325.refute_theorem_2_4`: disproof of Theorem 2.4 (`main.tex:133-135`).
- `Papers.arxiv_2511_12325.refute_theorem_2_4_any_digitMap`: disproof of Theorem 2.4 for any
  digitwise binary encoding `g : ℕ → Bool`.
- `Papers.arxiv_2511_12325.parryMeasure_binaryDigit_zero_gt_half`: `μ_β(b_0 = 0) > 1 / 2` for
  every `β ∈ ℬ` with `Odd ⌊β⌋₊`.
- `Papers.arxiv_2511_12325.refute_corollary_2_6`: disproof of Corollary 2.6 (`main.tex:157-159`).
- `Papers.arxiv_2511_12325.refute_corollary_2_6_proper_dyadic`: disproof of Corollary 2.6 on
  the proper dyadic interval `I_{1,0} = [0, 1 / 2)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_12325

/-! ### Standing-hypothesis non-vacuity and exact `√2` arithmetic -/

theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have h : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using h

theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- `√2` lies in the parameter space `ℬ = {β ∈ ℝ \ ℚ : β > 1}`. -/
theorem sqrt_two_mem_betaParamSpace : Real.sqrt 2 ∈ betaParamSpace :=
  mem_betaParamSpace.mpr ⟨irrational_sqrt_two, one_lt_sqrt_two⟩

theorem natFloor_sqrt_two : ⌊Real.sqrt 2⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg 2)]
  exact ⟨by simp, by norm_num⟩

/-- The lower half `I_{1,0} = [0, 1 / 2)` is a proper dyadic convex set with
`0 < μ_{√2}(I_{1,0}) < 1`. -/
theorem lowerHalf_dyadic_properties :
    IsDyadicConvexSet (dyadicInterval 1 0) ∧
      0 < parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) ∧
      parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) < 1 := by
  have hβ : 1 < Real.sqrt 2 := one_lt_sqrt_two
  have hdyad : IsDyadicConvexSet (dyadicInterval 1 0) :=
    isDyadicConvexSet_dyadicInterval (by decide)
  have hmeas : MeasurableSet (dyadicInterval 1 0) := measurableSet_dyadicInterval 1 0
  have hsub : dyadicInterval 1 0 ⊆ seedSpace := dyadicInterval_subset_seedSpace (by decide)
  have hpos : 0 < parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) := by
    apply parryMeasure_pos_of_volume_inter_pos hβ hmeas
    rw [inter_eq_left.mpr hsub]
    have heq : dyadicInterval 1 0 = Ico (0 : ℝ) (1 / 2) := by
      ext x; rw [mem_dyadicInterval]; simp
    rw [heq, Real.volume_Ico]
    norm_num
  have hlt1 : parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) < 1 := by
    have := parryMeasure_isProbabilityMeasure hβ
    have hupper_meas : MeasurableSet (dyadicInterval 1 1) := measurableSet_dyadicInterval 1 1
    have hupper_sub : dyadicInterval 1 1 ⊆ seedSpace := dyadicInterval_subset_seedSpace (by decide)
    have hupper_pos : 0 < parryMeasure (Real.sqrt 2) (dyadicInterval 1 1) := by
      apply parryMeasure_pos_of_volume_inter_pos hβ hupper_meas
      rw [inter_eq_left.mpr hupper_sub]
      have heq : dyadicInterval 1 1 = Ico (1 / 2 : ℝ) 1 := by
        ext x; rw [mem_dyadicInterval]; norm_num
      rw [heq, Real.volume_Ico]
      norm_num
    have hdisj : Disjoint (dyadicInterval 1 0) (dyadicInterval 1 1) := by
      rw [Set.disjoint_left]
      intro x hx0 hx1
      rw [mem_dyadicInterval] at hx0 hx1
      norm_num at hx0 hx1
      linarith
    have hsum_le : parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) +
        parryMeasure (Real.sqrt 2) (dyadicInterval 1 1) ≤ 1 := by
      rw [← measure_union hdisj hupper_meas]
      calc
        parryMeasure (Real.sqrt 2) (dyadicInterval 1 0 ∪ dyadicInterval 1 1)
            ≤ parryMeasure (Real.sqrt 2) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hne_top : parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) ≠ ∞ := measure_ne_top _ _
    have hlt_add : parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) <
        parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) +
          parryMeasure (Real.sqrt 2) (dyadicInterval 1 1) :=
      ENNReal.lt_add_right hne_top hupper_pos.ne'
    exact lt_of_lt_of_le hlt_add hsum_le
  exact ⟨hdyad, hpos, hlt1⟩

/-- Unconditional non-vacuity witness: all standing hypotheses of Section 2 (`β ∈ ℬ`, a proper
dyadic convex set `C` with `0 < μ_β(C) < 1`, probability measure `μ_β`, Devaney chaos, and
ergodicity) are jointly inhabited on `(√2, [0, 1 / 2))`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ β ∈ betaParamSpace, ∃ C : Set ℝ,
      IsDyadicConvexSet C ∧
        0 < parryMeasure β C ∧
        parryMeasure β C < 1 ∧
        IsProbabilityMeasure (parryMeasure β) ∧
        IsDevaneyChaotic (betaTransformOnX β) ∧
        Ergodic (betaTransform β) (parryMeasure β) :=
  ⟨Real.sqrt 2, sqrt_two_mem_betaParamSpace, dyadicInterval 1 0,
    lowerHalf_dyadic_properties.1,
    lowerHalf_dyadic_properties.2.1,
    lowerHalf_dyadic_properties.2.2,
    parryMeasure_isProbabilityMeasure one_lt_sqrt_two,
    theorem_2_2_devaney_chaotic sqrt_two_mem_betaParamSpace,
    theorem_2_3_ergodic sqrt_two_mem_betaParamSpace⟩

/-! ### Forbidden digit patterns for `β = √2` -/

theorem sqrt_two_betaDigit_le_one {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ) :
    betaDigit (Real.sqrt 2) x m ≤ 1 := by
  have h := betaDigit_le_floor (lt_trans zero_lt_one one_lt_sqrt_two) hx m
  rwa [natFloor_sqrt_two] at h

theorem sqrt_two_binaryDigit_eq_betaDigit {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ) :
    binaryDigit (Real.sqrt 2) x m = betaDigit (Real.sqrt 2) x m := by
  rw [binaryDigit_eq_thresholdBit]
  exact thresholdBit_eq_self_of_floor_eq_one natFloor_sqrt_two (sqrt_two_betaDigit_le_one hx m)

/-- For `β = √2`, every digit `1` in the `β`-expansion of `x ∈ [0, 1)` is immediately followed
by two `0` digits (`a_{m+1} = 0` and `a_{m+2} = 0`). -/
theorem sqrt_two_digit_one_forces_two_zeros {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ)
    (h1 : betaDigit (Real.sqrt 2) x m = 1) :
    betaDigit (Real.sqrt 2) x (m + 1) = 0 ∧ betaDigit (Real.sqrt 2) x (m + 2) = 0 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := lt_trans zero_lt_one one_lt_sqrt_two
  have hlt1 : (betaTransform (Real.sqrt 2))^[m] x < 1 :=
    betaTransform_iterate_lt_one (Real.sqrt 2) hx m
  have hstep1 : (betaTransform (Real.sqrt 2))^[m + 1] x < Real.sqrt 2 - 1 := by
    rw [betaTransform_iterate_succ_eq hs_pos.le hx m, h1]
    push_cast
    nlinarith
  have hprod1_lt : Real.sqrt 2 * (betaTransform (Real.sqrt 2))^[m + 1] x < 2 - Real.sqrt 2 := by
    nlinarith [hstep1, hsq]
  have hprod1_lt_one : Real.sqrt 2 * (betaTransform (Real.sqrt 2))^[m + 1] x < 1 := by
    linarith [one_lt_sqrt_two]
  have hdig1 : betaDigit (Real.sqrt 2) x (m + 1) = 0 := by
    rw [betaDigit_eq_iff hs_pos hx (m + 1) 0]
    refine ⟨by simpa using betaTransform_iterate_nonneg (Real.sqrt 2) hx (m + 1), ?_⟩
    rw [Nat.cast_zero, zero_add, lt_div_iff₀ hs_pos]
    linarith
  have hstep2 : (betaTransform (Real.sqrt 2))^[m + 2] x < 2 - Real.sqrt 2 := by
    rw [betaTransform_iterate_succ_eq hs_pos.le hx (m + 1), hdig1]
    simp only [Nat.cast_zero, sub_zero]
    exact hprod1_lt
  have h2sqrt_lt_3 : 2 * Real.sqrt 2 < 3 := by
    have h89 : (8 : ℝ) < 9 := by norm_num
    have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [hsq]
    nlinarith [hs_pos]
  have hprod2_lt_one : Real.sqrt 2 * (betaTransform (Real.sqrt 2))^[m + 2] x < 1 := by
    have hmul : Real.sqrt 2 * (2 - Real.sqrt 2) = 2 * Real.sqrt 2 - 2 := by nlinarith [hsq]
    nlinarith
  have hdig2 : betaDigit (Real.sqrt 2) x (m + 2) = 0 := by
    rw [betaDigit_eq_iff hs_pos hx (m + 2) 0]
    refine ⟨by simpa using betaTransform_iterate_nonneg (Real.sqrt 2) hx (m + 2), ?_⟩
    rw [Nat.cast_zero, zero_add, lt_div_iff₀ hs_pos]
    linarith
  exact ⟨hdig1, hdig2⟩

theorem sqrt_two_no_adjacent_ones {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ) :
    ¬ (binaryDigit (Real.sqrt 2) x m = 1 ∧ binaryDigit (Real.sqrt 2) x (m + 1) = 1) := by
  rintro ⟨h1, h2⟩
  rw [sqrt_two_binaryDigit_eq_betaDigit hx m] at h1
  rw [sqrt_two_binaryDigit_eq_betaDigit hx (m + 1)] at h2
  have h0 := (sqrt_two_digit_one_forces_two_zeros hx m h1).1
  omega

/-- If a predicate `P : ℕ → Prop` never holds at two indices at distance `1` or `2`, then at most
`(N + 2) / 3` elements of `{0, ..., N - 1}` satisfy `P`. -/
private lemma three_mul_card_filter_le {P : ℕ → Prop} [DecidablePred P]
    (hgap : ∀ m : ℕ, P m → ¬ P (m + 1) ∧ ¬ P (m + 2)) (N : ℕ) :
    3 * ((Finset.range N).filter P).card ≤ N + 2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    match N with
    | 0 => simp
    | 1 =>
      have hle : ((Finset.range 1).filter P).card ≤ 1 := by
        calc
          ((Finset.range 1).filter P).card ≤ (Finset.range 1).card := Finset.card_filter_le _ _
          _ = 1 := Finset.card_range 1
      omega
    | 2 =>
      have hle : ((Finset.range 2).filter P).card ≤ 1 := by
        by_cases h0 : P 0
        · have h1 : ¬ P 1 := (hgap 0 h0).1
          have hsub : (Finset.range 2).filter P ⊆ {0} := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            simp only [Finset.mem_singleton]
            by_cases hk0 : k = 0
            · exact hk0
            · have hk1 : k = 1 := by omega
              exact False.elim (h1 (hk1 ▸ hk.2))
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · have hsub : (Finset.range 2).filter P ⊆ {1} := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            simp only [Finset.mem_singleton]
            by_cases hk0 : k = 0
            · exact False.elim (h0 (hk0 ▸ hk.2))
            · omega
          exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    | k + 3 =>
      have hprev := ih k (by omega)
      have hsplit : Finset.range (k + 3) = Finset.range k ∪ {k, k + 1, k + 2} := by
        ext m
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.range k) {k, k + 1, k + 2} := by
        rw [Finset.disjoint_left]
        intro m hm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have htail_le : (({k, k + 1, k + 2} : Finset ℕ).filter P).card ≤ 1 := by
        by_cases hk0 : P k
        · have hsub : ({k, k + 1, k + 2} : Finset ℕ).filter P ⊆ {k} := by
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm
            simp only [Finset.mem_singleton]
            rcases hm.1 with rfl | rfl | rfl
            · rfl
            · exact False.elim ((hgap k hk0).1 hm.2)
            · exact False.elim ((hgap k hk0).2 hm.2)
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · by_cases hk1 : P (k + 1)
          · have hsub : ({k, k + 1, k + 2} : Finset ℕ).filter P ⊆ {k + 1} := by
              intro m hm
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm
              simp only [Finset.mem_singleton]
              rcases hm.1 with rfl | rfl | rfl
              · exact False.elim (hk0 hm.2)
              · rfl
              · exact False.elim ((hgap (k + 1) hk1).1 hm.2)
            exact le_trans (Finset.card_le_card hsub) (by simp)
          · have hsub : ({k, k + 1, k + 2} : Finset ℕ).filter P ⊆ {k + 2} := by
              intro m hm
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm
              simp only [Finset.mem_singleton]
              rcases hm.1 with rfl | rfl | rfl
              · exact False.elim (hk0 hm.2)
              · exact False.elim (hk1 hm.2)
              · rfl
            exact le_trans (Finset.card_le_card hsub) (by simp)
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      omega

/-- A sequence of natural counts `c N` satisfying `3 * c N ≤ N + 2` cannot have asymptotic
frequency `1 / 2`. -/
private lemma not_tendsto_half_of_three_mul_le {c : ℕ → ℕ}
    (hc : ∀ N : ℕ, 3 * c N ≤ N + 2) :
    ¬ Tendsto (fun N : ℕ ↦ (c N : ℝ) / (N : ℝ)) atTop (𝓝 ((2 : ℝ)⁻¹)) := by
  intro htend
  rcases (Metric.tendsto_atTop.mp htend (1 / 12) (by norm_num)) with ⟨N₀, hN₀⟩
  set N : ℕ := max N₀ 9
  have hdist := hN₀ N (le_max_left _ _)
  rw [Real.dist_eq] at hdist
  have hN_ge : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 9
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hbound : (3 : ℝ) * (c N : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hc N
  have hdiv : (c N : ℝ) / (N : ℝ) ≤ ((N : ℝ) + 2) / (3 * (N : ℝ)) := by
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    nlinarith
  have hlt : ((N : ℝ) + 2) / (3 * (N : ℝ)) ≤ 11 / 27 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hge : (2 : ℝ)⁻¹ - 1 / 12 < (c N : ℝ) / (N : ℝ) := by
    have := (abs_lt.mp hdist).1
    linarith
  linarith

/-- A sequence of natural counts `c N` satisfying `c N ≤ 1` for all `N` cannot converge to any
positive frequency `r > 0`. -/
private lemma not_tendsto_pos_of_le_one {c : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ N : ℕ, c N ≤ 1) :
    ¬ Tendsto (fun N : ℕ ↦ (c N : ℝ) / (N : ℝ)) atTop (𝓝 r) := by
  intro htend
  rcases (Metric.tendsto_atTop.mp htend (r / 2) (by positivity)) with ⟨N₀, hN₀⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / r)
  set N : ℕ := max N₀ (max M 1)
  have hdist := hN₀ N (le_max_left _ _)
  rw [Real.dist_eq] at hdist
  have hN_ge_M : (M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (le_max_left M 1) (le_max_right N₀ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right M 1) (le_max_right N₀ _)
    linarith
  have hcN : (c N : ℝ) ≤ 1 := by exact_mod_cast hc N
  have hdiv : (c N : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) :=
    div_le_div_of_nonneg_right hcN hN_pos.le
  have hlt : 1 / (N : ℝ) < r / 2 := by
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    have h2 : 2 / r < (N : ℝ) := lt_of_lt_of_le hM hN_ge_M
    have h3 := (div_lt_iff₀ hr).mp h2
    linarith
  have hge : r - r / 2 < (c N : ℝ) / (N : ℝ) := by
    have := (abs_lt.mp hdist).1
    linarith
  linarith

/-! ### Refutation of Theorem 2.4 (`main.tex:133-135`) -/

/-- For `β = √2`, *no* seed `x₀ ∈ [0, 1)` produces a uniformly distributed `n`-bit block sequence
`φ_{√2, x₀}` in `Fin (2 ^ n)` for any `n ≥ 1`. -/
theorem not_isUniformlyDistributed_blockWord_sqrt_two {n : ℕ} (hn : 1 ≤ n)
    {x₀ : ℝ} (hx₀ : x₀ ∈ seedSpace) :
    ¬ IsUniformlyDistributed (blockWord (Real.sqrt 2) n x₀) := by
  classical
  rw [isUniformlyDistributed_iff]
  intro hunif
  by_cases hn1 : n = 1
  · subst hn1
    have htend := hunif ⟨1, by decide⟩
    simp only [Fintype.card_fin, pow_one, Nat.cast_ofNat] at htend
    simp_rw [natCard_filter_eq_finsetCard] at htend
    refine not_tendsto_half_of_three_mul_le (c := fun N ↦
        ((Finset.range N).filter (fun k ↦ blockWord (Real.sqrt 2) 1 x₀ k = ⟨1, by decide⟩)).card)
      ?_ htend
    intro N
    apply three_mul_card_filter_le
    intro m hm
    have hm1 : betaDigit (Real.sqrt 2) x₀ m = 1 := by
      have hval := congrArg Fin.val hm
      rw [blockWord_one_val, sqrt_two_binaryDigit_eq_betaDigit hx₀ m] at hval
      exact hval
    rcases sqrt_two_digit_one_forces_two_zeros hx₀ m hm1 with ⟨h0a, h0b⟩
    constructor <;> intro hbad
    · have hval := congrArg Fin.val hbad
      rw [blockWord_one_val, sqrt_two_binaryDigit_eq_betaDigit hx₀ (m + 1), h0a] at hval
      exact zero_ne_one hval
    · have hval := congrArg Fin.val hbad
      rw [blockWord_one_val, sqrt_two_binaryDigit_eq_betaDigit hx₀ (m + 2), h0b] at hval
      exact zero_ne_one hval
  · have hn2 : 2 ≤ n := by omega
    have hpow_pos : 0 < 2 ^ n := by positivity
    let w : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt hpow_pos zero_lt_one⟩
    have htend := hunif w
    simp only [Fintype.card_fin] at htend
    simp_rw [natCard_filter_eq_finsetCard] at htend
    have hnever : ∀ k : ℕ, blockWord (Real.sqrt 2) n x₀ k ≠ w := by
      intro k hk
      have hval : bitsToWord n (fun j ↦ binaryDigit (Real.sqrt 2) x₀ (k * n + j)) = 2 ^ n - 1 := by
        rw [← blockWord_val_eq_bitsToWord]
        exact congrArg Fin.val hk
      have hall := (bitsToWord_eq_sub_one_iff
        (fun j _ ↦ binaryDigit_lt_two (Real.sqrt 2) x₀ (k * n + j))).mp hval
      have hb0 : binaryDigit (Real.sqrt 2) x₀ (k * n) = 1 := by
        simpa using hall 0 (by omega)
      have hb1 : binaryDigit (Real.sqrt 2) x₀ (k * n + 1) = 1 := hall 1 (by omega)
      exact sqrt_two_no_adjacent_ones hx₀ (k * n) ⟨hb0, hb1⟩
    have hcard0 : ∀ N : ℕ,
        ((Finset.range N).filter (fun k ↦ blockWord (Real.sqrt 2) n x₀ k = w)).card ≤ 1 := by
      intro N
      have hemp : (Finset.range N).filter (fun k ↦ blockWord (Real.sqrt 2) n x₀ k = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun k _ ↦ hnever k
      rw [hemp, Finset.card_empty]
      exact zero_le_one
    have hinv_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ)⁻¹ := by positivity
    exact not_tendsto_pos_of_le_one hinv_pos hcard0 htend

/-- Helper: since `parryMeasure (√2)` is a probability measure, an almost-everywhere `False`
statement is absurd. -/
private lemma false_of_ae_false_sqrt_two
    (hboth : ∀ᵐ _ ∂(parryMeasure (Real.sqrt 2)), False) : False := by
  have := parryMeasure_isProbabilityMeasure one_lt_sqrt_two
  have huniv : parryMeasure (Real.sqrt 2) Set.univ = 0 := by
    have h := ae_iff.mp hboth
    simp only [not_false_eq_true, ofPred_true] at h
    exact h
  have h1 : parryMeasure (Real.sqrt 2) Set.univ = 1 := measure_univ
  rw [h1] at huniv
  exact one_ne_zero huniv

/-- Per-word-size refutation of Theorem 2.4 (`main.tex:133-135`): for every `n ≥ 1`, at `β = √2`
it is false that `φ_{β, x₀}` is uniformly distributed in `Fin (2 ^ n)` for `μ_β`-almost every
`x₀`. -/
theorem refute_theorem_2_4_for_all_n (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)),
      IsUniformlyDistributed (blockWord (Real.sqrt 2) n x₀)) := by
  intro hae
  have hmem : ∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)), x₀ ∈ seedSpace :=
    ae_iff.mpr (parryMeasure_compl_seedSpace (Real.sqrt 2))
  refine false_of_ae_false_sqrt_two ?_
  filter_upwards [hae, hmem] with x₀ hunif hx₀
  exact not_isUniformlyDistributed_blockWord_sqrt_two hn hx₀ hunif

/-- **Disproof of Theorem 2.4** (`main.tex:133-135`, `arXiv:2511.12325`): the literal statement
of Theorem 2.4 is false under all standing hypotheses. -/
theorem refute_theorem_2_4 :
    ¬ (∀ β ∈ betaParamSpace, ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ x₀ ∂(parryMeasure β), IsUniformlyDistributed (blockWord β n x₀)) := by
  intro h
  exact refute_theorem_2_4_for_all_n 1 le_rfl (h (Real.sqrt 2) sqrt_two_mem_betaParamSpace 1 le_rfl)

/-- Stronger disproof of Theorem 2.4 (`main.tex:133-135`): at `β = √2`, uniform distribution
in `Fin (2 ^ n)` fails for *every* `n ≥ 1` and *every* digitwise binary encoding `g : ℕ → Bool`,
not just the paper's thresholding rule (`main.tex:141-148`). -/
theorem refute_theorem_2_4_any_digitMap (n : ℕ) (hn : 1 ≤ n) (g : ℕ → Bool) :
    ¬ (∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)),
      IsUniformlyDistributed (blockWordOfMap (Real.sqrt 2) g n x₀)) := by
  classical
  have := parryMeasure_isProbabilityMeasure one_lt_sqrt_two
  intro hae
  have hmem : ∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)), x₀ ∈ seedSpace :=
    ae_iff.mpr (parryMeasure_compl_seedSpace (Real.sqrt 2))
  have hboth : ∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)), False := by
    filter_upwards [hae, hmem] with x₀ hunif hx₀
    rw [isUniformlyDistributed_iff] at hunif
    have hpow_pos : 0 < 2 ^ n := by positivity
    have hinv_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ)⁻¹ := by positivity
    cases hg0 : g 0 <;> cases hg1 : g 1
    · -- `g 0 = false, g 1 = false`: every bit is `0`, so word `2 ^ n - 1` never appears.
      let w : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt hpow_pos zero_lt_one⟩
      have htend := hunif w
      simp only [Fintype.card_fin] at htend
      simp_rw [natCard_filter_eq_finsetCard] at htend
      refine not_tendsto_pos_of_le_one hinv_pos (fun N ↦ ?_) htend
      have hemp : (Finset.range N).filter
          (fun k ↦ blockWordOfMap (Real.sqrt 2) g n x₀ k = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        have hval := congrArg Fin.val hk
        have h0 : ∀ j < n, (if g (betaDigit (Real.sqrt 2) x₀ (k * n + j)) then 1 else 0) = 0 := by
          intro j _
          have hle := sqrt_two_betaDigit_le_one hx₀ (k * n + j)
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h, hg0, hg1]
        have hzero : (blockWordOfMap (Real.sqrt 2) g n x₀ k).val = 0 := by
          rw [blockWordOfMap_val]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [h0 j (Finset.mem_range.mp hj), zero_mul]
        have hge2 : 2 ≤ 2 ^ n := by
          have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
          simpa using this
        have : (w : ℕ) = 2 ^ n - 1 := rfl
        omega
      rw [hemp, Finset.card_empty]; exact zero_le_one
    · -- `g 0 = false, g 1 = true`: agrees identically with `blockWord (√2) n x₀`.
      have heq : blockWordOfMap (Real.sqrt 2) g n x₀ = blockWord (Real.sqrt 2) n x₀ := by
        ext k
        rw [blockWordOfMap_val, blockWord_val]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sqrt_two_binaryDigit_eq_betaDigit hx₀ (k * n + j)]
        have hle := sqrt_two_betaDigit_le_one hx₀ (k * n + j)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h, hg0, hg1]
      rw [heq] at hunif
      exact not_isUniformlyDistributed_blockWord_sqrt_two hn hx₀
        (isUniformlyDistributed_iff.mpr hunif)
    · -- `g 0 = true, g 1 = false`: bit is `0` iff `betaDigit = 1` (gap ≥ 3).
      by_cases hn1 : n = 1
      · subst hn1
        have htend := hunif ⟨0, by decide⟩
        simp only [Fintype.card_fin, pow_one, Nat.cast_ofNat] at htend
        simp_rw [natCard_filter_eq_finsetCard] at htend
        refine not_tendsto_half_of_three_mul_le (c := fun N ↦
            ((Finset.range N).filter
              (fun k ↦ blockWordOfMap (Real.sqrt 2) g 1 x₀ k = ⟨0, by decide⟩)).card)
          ?_ htend
        intro N
        apply three_mul_card_filter_le
        intro m hm
        have hm1 : betaDigit (Real.sqrt 2) x₀ m = 1 := by
          have hval := congrArg Fin.val hm
          rw [blockWordOfMap_val] at hval
          simp only [Finset.range_one, Finset.sum_singleton, mul_one, add_zero, pow_zero] at hval
          have hle := sqrt_two_betaDigit_le_one hx₀ m
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
          · simp [h, hg0] at hval
          · exact h
        rcases sqrt_two_digit_one_forces_two_zeros hx₀ m hm1 with ⟨h0a, h0b⟩
        constructor <;> intro hbad
        · have hval := congrArg Fin.val hbad
          rw [blockWordOfMap_val] at hval
          simp [h0a, hg0] at hval
        · have hval := congrArg Fin.val hbad
          rw [blockWordOfMap_val] at hval
          simp [h0b, hg0] at hval
      · have hn2 : 2 ≤ n := by omega
        let w : Fin (2 ^ n) := ⟨0, hpow_pos⟩
        have htend := hunif w
        simp only [Fintype.card_fin] at htend
        simp_rw [natCard_filter_eq_finsetCard] at htend
        refine not_tendsto_pos_of_le_one hinv_pos (fun N ↦ ?_) htend
        have hemp : (Finset.range N).filter
            (fun k ↦ blockWordOfMap (Real.sqrt 2) g n x₀ k = w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ hk
          have hval : bitsToWord n
              (fun j ↦ if g (betaDigit (Real.sqrt 2) x₀ (k * n + j)) then 1 else 0) = 0 := by
            rw [← blockWordOfMap_val_eq_bitsToWord]
            exact congrArg Fin.val hk
          have hall := (bitsToWord_eq_zero_iff (fun j _ ↦ by split_ifs <;> decide)).mp hval
          have hd0 : betaDigit (Real.sqrt 2) x₀ (k * n) = 1 := by
            have h0 : (if g (betaDigit (Real.sqrt 2) x₀ (k * n)) then 1 else 0) = 0 := by
              simpa using hall 0 (by omega)
            have hle := sqrt_two_betaDigit_le_one hx₀ (k * n)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
            · simp [h, hg0] at h0
            · exact h
          have hd1 : betaDigit (Real.sqrt 2) x₀ (k * n + 1) = 1 := by
            have h1 := hall 1 (by omega)
            have hle := sqrt_two_betaDigit_le_one hx₀ (k * n + 1)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
            · simp [h, hg0] at h1
            · exact h
          have h0 := (sqrt_two_digit_one_forces_two_zeros hx₀ (k * n) hd0).1
          omega
        rw [hemp, Finset.card_empty]; exact zero_le_one
    · -- `g 0 = true, g 1 = true`: every bit is `1`, so word `0` never appears.
      let w : Fin (2 ^ n) := ⟨0, hpow_pos⟩
      have htend := hunif w
      simp only [Fintype.card_fin] at htend
      simp_rw [natCard_filter_eq_finsetCard] at htend
      refine not_tendsto_pos_of_le_one hinv_pos (fun N ↦ ?_) htend
      have hemp : (Finset.range N).filter
          (fun k ↦ blockWordOfMap (Real.sqrt 2) g n x₀ k = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        have hval : bitsToWord n
            (fun j ↦ if g (betaDigit (Real.sqrt 2) x₀ (k * n + j)) then 1 else 0) = 0 := by
          rw [← blockWordOfMap_val_eq_bitsToWord]
          exact congrArg Fin.val hk
        have hall := (bitsToWord_eq_zero_iff (fun j _ ↦ by split_ifs <;> decide)).mp hval
        have h0 : (if g (betaDigit (Real.sqrt 2) x₀ (k * n)) then 1 else 0) = 0 := by
          simpa using hall 0 (by omega)
        have hle := sqrt_two_betaDigit_le_one hx₀ (k * n)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h, hg0, hg1] at h0
      rw [hemp, Finset.card_empty]; exact zero_le_one
  exact false_of_ae_false_sqrt_two hboth

/-! ### Structural Parry-measure bias for all odd-floor `β ∈ ℬ` -/

/-- For *every* `β ∈ ℬ` with `Odd ⌊β⌋₊` (in particular every irrational `β ∈ (1, 2)`), the
Parry measure of `{x | b_0(x) = 0}` strictly exceeds `1 / 2`, directly refuting the
equidistribution claim in the proof of Theorem 2.4 (`main.tex:138`). -/
theorem parryMeasure_binaryDigit_zero_gt_half {β : ℝ} (hβ : β ∈ betaParamSpace)
    (hodd : Odd ⌊β⌋₊) :
    parryMeasure β {x : ℝ | binaryDigit β x 0 = 1} <
      parryMeasure β {x : ℝ | binaryDigit β x 0 = 0} := by
  have hβ1 : 1 < β := betaParamSpace_one_lt hβ
  have hβpos : 0 < β := lt_trans zero_lt_one hβ1
  rcases hodd with ⟨m, hm⟩
  set c : ℝ := ((m : ℝ) + 1) / β
  have hβ_lt : β < 2 * ((m : ℝ) + 1) := by
    have hlt := Nat.lt_floor_add_one β
    rw [hm] at hlt
    push_cast at hlt
    linarith
  have hβ_gt : (2 * (m : ℝ) + 1) < β := by
    have hle : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le hβpos.le
    have hne : (⌊β⌋₊ : ℝ) ≠ β := fun heq ↦ (betaParamSpace_irrational hβ).ne_nat ⌊β⌋₊ heq.symm
    rw [hm] at hle hne
    push_cast at hle hne
    exact lt_of_le_of_ne hle hne
  have hc_gt_half : (1 : ℝ) / 2 < c := by
    dsimp only [c]
    rw [div_lt_div_iff₀ (by norm_num) hβpos]
    linarith
  have hc_lt_one : c < 1 := by
    dsimp only [c]
    rw [div_lt_one hβpos]
    linarith
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  have hc_mem : c ∈ seedSpace := mem_seedSpace.mpr ⟨hc_nonneg, hc_lt_one⟩
  have hset0 : {x : ℝ | binaryDigit β x 0 = 0} ∩ seedSpace = Ico 0 c := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, binaryDigit_eq_zero_iff, betaDigit_zero, hm]
    constructor
    · rintro ⟨hlt, hxS⟩
      have hxS' := mem_seedSpace.mp hxS
      have hfl_le : ⌊β * x⌋₊ ≤ m := by
        have hlt' : (⌊β * x⌋₊ : ℝ) < (m : ℝ) + 1 / 2 := by push_cast at hlt; linarith
        by_contra hgt
        push Not at hgt
        have : (m : ℝ) + 1 ≤ (⌊β * x⌋₊ : ℝ) := by exact_mod_cast hgt
        linarith
      have hβx_lt : β * x < (m : ℝ) + 1 := by
        have h1 : β * x < (⌊β * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (β * x)
        have h2 : (⌊β * x⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfl_le
        linarith
      exact ⟨hxS'.1, (lt_div_iff₀ hβpos).mpr (by linarith)⟩
    · intro hx
      have hxS : x ∈ seedSpace := mem_seedSpace.mpr ⟨hx.1, lt_trans hx.2 hc_lt_one⟩
      refine ⟨?_, hxS⟩
      have hβx_lt : β * x < (m : ℝ) + 1 := by
        have := (lt_div_iff₀ hβpos).mp hx.2
        linarith
      have hfl_lt : ⌊β * x⌋₊ < m + 1 :=
        (Nat.floor_lt (mul_nonneg hβpos.le hx.1)).mpr (by exact_mod_cast hβx_lt)
      have hfl_le : (⌊β * x⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hfl_lt
      push_cast
      linarith
  have hset1 : {x : ℝ | binaryDigit β x 0 = 1} ∩ seedSpace = Ico c 1 := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, binaryDigit_eq_one_iff, betaDigit_zero, hm]
    constructor
    · rintro ⟨hge, hxS⟩
      have hxS' := mem_seedSpace.mp hxS
      have hfl_ge : m + 1 ≤ ⌊β * x⌋₊ := by
        have hge' : (m : ℝ) + 1 / 2 ≤ (⌊β * x⌋₊ : ℝ) := by push_cast at hge; linarith
        by_contra hlt
        push Not at hlt
        have : (⌊β * x⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
        linarith
      have hβx_ge : (m : ℝ) + 1 ≤ β * x := by
        have h1 : (⌊β * x⌋₊ : ℝ) ≤ β * x := Nat.floor_le (mul_nonneg hβpos.le hxS'.1)
        have h2 : (m : ℝ) + 1 ≤ (⌊β * x⌋₊ : ℝ) := by exact_mod_cast hfl_ge
        linarith
      exact ⟨(div_le_iff₀ hβpos).mpr (by linarith), hxS'.2⟩
    · intro hx
      have hxS : x ∈ seedSpace := mem_seedSpace.mpr ⟨le_trans hc_nonneg hx.1, hx.2⟩
      refine ⟨?_, hxS⟩
      have hβx_ge : (m : ℝ) + 1 ≤ β * x := by
        have := (div_le_iff₀ hβpos).mp hx.1
        linarith
      have hfl_ge : m + 1 ≤ ⌊β * x⌋₊ :=
        Nat.le_floor (by exact_mod_cast hβx_ge)
      have hfl_ge' : (m : ℝ) + 1 ≤ (⌊β * x⌋₊ : ℝ) := by exact_mod_cast hfl_ge
      push_cast
      linarith
  have hm0 : MeasurableSet {x : ℝ | binaryDigit β x 0 = 0} := by
    have heq : {x : ℝ | binaryDigit β x 0 = 0} =
        (fun x ↦ betaDigit β x 0) ⁻¹' {a : ℕ | thresholdBit β a = 0} := by
      ext x; simp [binaryDigit_eq_thresholdBit]
    rw [heq]
    exact (measurable_betaDigit β 0) (MeasurableSet.of_discrete)
  have hm1 : MeasurableSet {x : ℝ | binaryDigit β x 0 = 1} := by
    have heq : {x : ℝ | binaryDigit β x 0 = 1} =
        (fun x ↦ betaDigit β x 0) ⁻¹' {a : ℕ | thresholdBit β a = 1} := by
      ext x; simp [binaryDigit_eq_thresholdBit]
    rw [heq]
    exact (measurable_betaDigit β 0) (MeasurableSet.of_discrete)
  have hμ0_ge : ENNReal.ofReal (parryDensity β c) * ENNReal.ofReal c ≤
      parryMeasure β {x : ℝ | binaryDigit β x 0 = 0} := by
    rw [parryMeasure_eq_withDensity, withDensity_apply _ hm0, Measure.restrict_restrict hm0, hset0]
    calc
      ENNReal.ofReal (parryDensity β c) * ENNReal.ofReal c
          = ∫⁻ _ in Ico 0 c, ENNReal.ofReal (parryDensity β c) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
      _ ≤ ∫⁻ x in Ico 0 c, ENNReal.ofReal (parryDensity β x) := by
            refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
            have hx_mem : x ∈ seedSpace := mem_seedSpace.mpr ⟨hx.1, lt_trans hx.2 hc_lt_one⟩
            exact ENNReal.ofReal_le_ofReal (parryDensity_antitoneOn hβ1 hx_mem hc_mem hx.2.le)
  have hμ1_le : parryMeasure β {x : ℝ | binaryDigit β x 0 = 1} ≤
      ENNReal.ofReal (parryDensity β c) * ENNReal.ofReal (1 - c) := by
    rw [parryMeasure_eq_withDensity, withDensity_apply _ hm1, Measure.restrict_restrict hm1, hset1]
    calc
      ∫⁻ x in Ico c 1, ENNReal.ofReal (parryDensity β x)
          ≤ ∫⁻ _ in Ico c 1, ENNReal.ofReal (parryDensity β c) := by
            refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
            have hx_mem : x ∈ seedSpace := mem_seedSpace.mpr ⟨le_trans hc_nonneg hx.1, hx.2⟩
            exact ENNReal.ofReal_le_ofReal (parryDensity_antitoneOn hβ1 hc_mem hx_mem hx.1)
      _ = ENNReal.ofReal (parryDensity β c) * ENNReal.ofReal (1 - c) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
  have hdens_pos : 0 < parryDensity β c :=
    lt_of_lt_of_le (inv_pos.mpr (parryNormConst_pos hβ1)) (parryDensity_ge_inv_normConst hβ1 hc_mem)
  have hstrict : ENNReal.ofReal (parryDensity β c) * ENNReal.ofReal (1 - c) <
      ENNReal.ofReal (parryDensity β c) * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul hdens_pos.le, ← ENNReal.ofReal_mul hdens_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hdens_pos (by linarith))).mpr
      (mul_lt_mul_of_pos_left (by linarith) hdens_pos)
  exact lt_of_le_of_lt hμ1_le (lt_of_lt_of_le hstrict hμ0_ge)

/-! ### Refutation of Corollary 2.6 (`main.tex:157-159`) -/

/-- **Disproof of Corollary 2.6** (`main.tex:157-159`, `arXiv:2511.12325`): taking `β = √2` and
`C = [0, 1) = I_{0,0}` (a dyadic convex set of full Parry measure `1 > 0`), `τ_C(k) = k` and
`s_k = φ_{√2, x₀}(k)` is not uniformly distributed for any `n ≥ 1`. -/
theorem refute_corollary_2_6 :
    ¬ (∀ β ∈ betaParamSpace, ∀ C : Set ℝ, IsDyadicConvexSet C →
      0 < parryMeasure β C → ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ x₀ ∂(parryMeasure β), IsUniformlyDistributed (sampledWord β C n x₀)) := by
  intro h
  have := parryMeasure_isProbabilityMeasure one_lt_sqrt_two
  have hpos : 0 < parryMeasure (Real.sqrt 2) seedSpace := by
    have hcomp : parryMeasure (Real.sqrt 2) seedSpace +
        parryMeasure (Real.sqrt 2) seedSpaceᶜ = 1 := by
      rw [measure_add_measure_compl measurableSet_seedSpace, measure_univ]
    rw [parryMeasure_compl_seedSpace, add_zero] at hcomp
    rw [hcomp]
    exact zero_lt_one
  have hae := h (Real.sqrt 2) sqrt_two_mem_betaParamSpace seedSpace
    isDyadicConvexSet_seedSpace hpos 1 le_rfl
  refine refute_theorem_2_4_for_all_n 1 le_rfl ?_
  filter_upwards [hae] with x₀ hx₀
  have heq : sampledWord (Real.sqrt 2) seedSpace 1 x₀ = blockWord (Real.sqrt 2) 1 x₀ := by
    ext k; exact congrArg Fin.val (sampledWord_seedSpace (Real.sqrt 2) 1 x₀ k)
  rwa [← heq]

/-- Stronger disproof of Corollary 2.6 (`main.tex:157-159`): even on the *proper* dyadic interval
`C = I_{1,0} = [0, 1 / 2)` (with `0 < μ_{√2}(C) < 1`), the sampled sequence
`s_k = φ_{√2, x₀}(τ_C(k))` is not uniformly distributed in `Fin (2 ^ n)` for any `n ≥ 1`. -/
theorem refute_corollary_2_6_proper_dyadic (n : ℕ) (hn : 1 ≤ n) :
    IsDyadicConvexSet (dyadicInterval 1 0) ∧
      0 < parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) ∧
      parryMeasure (Real.sqrt 2) (dyadicInterval 1 0) < 1 ∧
      ¬ (∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)),
        IsUniformlyDistributed (sampledWord (Real.sqrt 2) (dyadicInterval 1 0) n x₀)) := by
  classical
  have hβ : 1 < Real.sqrt 2 := one_lt_sqrt_two
  have hs_pos : 0 < Real.sqrt 2 := lt_trans zero_lt_one hβ
  have := parryMeasure_isProbabilityMeasure hβ
  rcases lowerHalf_dyadic_properties with ⟨hdyad, hpos, hlt1⟩
  refine ⟨hdyad, hpos, hlt1, ?_⟩
  intro hae
  have hmem : ∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)), x₀ ∈ seedSpace :=
    ae_iff.mpr (parryMeasure_compl_seedSpace (Real.sqrt 2))
  have hrec := ae_frequently_mem_of_parryMeasure_pos hβ (measurableSet_dyadicInterval 1 0) hpos
  have hboth : ∀ᵐ x₀ ∂(parryMeasure (Real.sqrt 2)), False := by
    filter_upwards [hae, hmem, hrec] with x₀ hunif hx₀ hinf
    rw [isUniformlyDistributed_iff] at hunif
    by_cases hn1 : n = 1
    · subst hn1
      let w : Fin (2 ^ 1) := ⟨1, by decide⟩
      have htend := hunif w
      simp only [Fintype.card_fin, pow_one, Nat.cast_ofNat] at htend
      simp_rw [natCard_filter_eq_finsetCard] at htend
      refine not_tendsto_pos_of_le_one (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (fun N ↦ ?_) htend
      -- For every `k ≥ 1`, `T_{√2}^{τ_C(k)}(x₀) ∈ [0, 1 / 2)`, so `betaDigit = 0` and word ≠ `1`.
      have hsub : (Finset.range N).filter
          (fun k ↦ sampledWord (Real.sqrt 2) (dyadicInterval 1 0) 1 x₀ k = w) ⊆ {0} := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        simp only [Finset.mem_singleton]
        by_contra hk0
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hvisit : (betaTransform (Real.sqrt 2))^[samplingTime (Real.sqrt 2)
            (dyadicInterval 1 0) x₀ (k' + 1)] x₀ ∈ dyadicInterval 1 0 :=
          samplingTime_succ_mem hinf k'
        rw [mem_dyadicInterval] at hvisit
        norm_num at hvisit
        have hlt_inv : (betaTransform (Real.sqrt 2))^[samplingTime (Real.sqrt 2)
            (dyadicInterval 1 0) x₀ (k' + 1)] x₀ < (1 : ℝ) / Real.sqrt 2 := by
          have : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
            rw [div_lt_div_iff₀ (by norm_num) hs_pos]
            linarith [sqrt_two_lt_two]
          linarith [hvisit.2]
        have hdig0 : betaDigit (Real.sqrt 2) x₀
            (samplingTime (Real.sqrt 2) (dyadicInterval 1 0) x₀ (k' + 1)) = 0 := by
          rw [betaDigit_eq_iff hs_pos hx₀ _ 0]
          refine ⟨by simpa using hvisit.1, ?_⟩
          simpa using hlt_inv
        have hval := congrArg Fin.val hk.2
        rw [sampledWord_eq, blockWord_one_val, sqrt_two_binaryDigit_eq_betaDigit hx₀, hdig0] at hval
        exact zero_ne_one hval
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hn2 : 2 ≤ n := by omega
      have hpow_pos : 0 < 2 ^ n := by positivity
      let w : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt hpow_pos zero_lt_one⟩
      have htend := hunif w
      simp only [Fintype.card_fin] at htend
      simp_rw [natCard_filter_eq_finsetCard] at htend
      have hinv_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ)⁻¹ := by positivity
      refine not_tendsto_pos_of_le_one hinv_pos (fun N ↦ ?_) htend
      have hemp : (Finset.range N).filter
          (fun k ↦ sampledWord (Real.sqrt 2) (dyadicInterval 1 0) n x₀ k = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        have hval : bitsToWord n
            (fun j ↦ binaryDigit (Real.sqrt 2) x₀
              (samplingTime (Real.sqrt 2) (dyadicInterval 1 0) x₀ k * n + j)) = 2 ^ n - 1 := by
          have hv := congrArg Fin.val hk
          rw [sampledWord_eq, blockWord_val_eq_bitsToWord] at hv
          exact hv
        have hall := (bitsToWord_eq_sub_one_iff
          (fun j _ ↦ binaryDigit_lt_two (Real.sqrt 2) x₀ _)).mp hval
        have hb0 : binaryDigit (Real.sqrt 2) x₀
            (samplingTime (Real.sqrt 2) (dyadicInterval 1 0) x₀ k * n) = 1 := by
          simpa using hall 0 (by omega)
        have hb1 : binaryDigit (Real.sqrt 2) x₀
            (samplingTime (Real.sqrt 2) (dyadicInterval 1 0) x₀ k * n + 1) = 1 :=
          hall 1 (by omega)
        exact sqrt_two_no_adjacent_ones hx₀ _ ⟨hb0, hb1⟩
      rw [hemp, Finset.card_empty]; exact zero_le_one
  exact false_of_ae_false_sqrt_two hboth

end Papers.arxiv_2511_12325
