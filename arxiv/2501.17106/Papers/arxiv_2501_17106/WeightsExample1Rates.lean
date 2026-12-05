module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_17106.WeightsExample1

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Example 1 Convergence Rates

First-order suboptimality and failure of third-order convergence for simple weights (SW), and
recovery of optimal third-order $\mathcal{O}(h^3)$ convergence for improved weights (IW), on the
first piecewise-polynomial benchmark (`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Section 4.4),
under standard Lean axioms.

## Main declarations

- **SW suboptimality**: `ex1_sw_suboptimal_bounds`, `ex1_sw_not_third_order`.
- **IW third-order recovery**: `ex1WeightsIW`, `ex1WeightsIW_def`, `ex1_iw_third_order`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`, Section 4.4, lines 738–817).

## Formalization Notes

None (see `WeightsExample1.lean` for the prose asymptotic formula discrepancy on
`\omega_1, \omega_2`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_17106

/-! ### First Benchmark: Simple-Weight Degradation and Improved-Weight Recovery -/

section ExampleOneRates

private lemma swWeight_false_mem_half {ISk Ik ε : ℝ} (h0 : 0 ≤ ISk + ε) (hden : 0 < Ik + ε)
    (hle : ISk + ε ≤ (1 / 2) * (Ik + ε)) :
    swWeight false ISk Ik ε 3 3 ∈ Set.Icc 0 (1 / 2) := by
  set q : ℝ := (ISk + ε) / (Ik + ε)
  have hq0 : 0 ≤ q := div_nonneg h0 hden.le
  have hq12 : q ≤ 1 / 2 := (div_le_iff₀ hden).mpr hle
  refine ⟨(swWeight_mem_Icc false h0 (hle.trans (by linarith)) hden 3 3).1, ?_⟩
  rw [swWeight_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hp12 : q ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hq0 hq12 3
  have hpow3 : (1 - (1 / 2 : ℝ) ^ 3) ^ 3 ≤ (1 - q ^ 3) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (sub_le_sub_left hp12 1) 3
  linarith

private lemma one_sub_one_sub_cube_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - (1 - q ^ 3) ^ 3 ≤ 3 * q ^ 3 := by
  have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1
  have hdiff : 3 * q ^ 3 - (1 - (1 - q ^ 3) ^ 3) = q ^ 6 * (3 - q ^ 3) := by ring
  have hnn : 0 ≤ q ^ 6 * (3 - q ^ 3) := mul_nonneg (pow_nonneg hq0 6) (by linarith)
  linarith

/-- Simple weights (`s₁ = s₂ = 3, r₀ = 2`) degrade to first-order `Θ(h)` accuracy on the
first benchmark, satisfying both `c₁ * h ≤ |u_SW - u(x_*)|` and `|u_SW - u(x_*)| ≤ C₁ * h`. -/
theorem ex1_sw_suboptimal_bounds :
    ∃ c₁ > 0, ∃ C₁ > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ ε ∈ Set.Icc 0 (h ^ 3),
      c₁ * h ≤
        |weightedExtrap (ex1Nodes h) (ex1Data h) 5 (ex1Target h) (ex1WeightsSW h ε) -
          ex1Func (ex1Target h)| ∧
      |weightedExtrap (ex1Nodes h) (ex1Data h) 5 (ex1Target h) (ex1WeightsSW h ε) -
        ex1Func (ex1Target h)| ≤ C₁ * h := by
  obtain ⟨M, hM_eq⟩ :
      ∃ M : ℝ, M = (∑ k ∈ Finset.Icc 0 5, lebesgueConstUnif (5 - k) k 6) * 50 + 100 := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hM_eq]; exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      lebesgueConstUnif_nonneg _ _ _) (by norm_num)) (by norm_num)
  refine ⟨1 / 4, by norm_num, 6, by norm_num, min (1 / 20) (1 / (4 * (6 * M * 46875 + 1))),
    by positivity, ?_⟩
  intro h ⟨hh, hh_top⟩ ε ⟨hε0, hε_hi⟩
  have hh20 : h ≤ 1 / 20 := hh_top.le.trans (min_le_left _ _)
  have hh10 : h ≤ 1 / 10 := hh20.trans (by norm_num)
  have hh1 : h ≤ 1 := hh20.trans (by norm_num)
  have hIS1 := ex1_minSubSmoothInd_two_one hh (hh20.trans (by norm_num))
  have hIS2 := ex1_minSubSmoothInd_two_two hh hh10
  have hI1 := ex1_globalSmoothInd_one hh
  have hI2 := ex1_globalSmoothInd_two hh
  have hε_le : ε ≤ (1 / 20) * h ^ 2 := hε_hi.trans
    ((by ring : h ^ 3 = h * h ^ 2).trans_le (mul_le_mul_of_nonneg_right hh20 (sq_nonneg h)))
  have hw1_bounds : ex1WeightsSW h ε 1 ∈ Set.Icc 0 (1 / 2) := by
    rw [ex1WeightsSW_def]; simp only [show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, hIS1, hI1]
    refine swWeight_false_mem_half (by positivity) (by positivity) ?_
    have hsq1 : (1 - 2 * h) ^ 2 ≤ 1 := by nlinarith only [hh, hh20]
    have h9 : (9 : ℝ) ≤ (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2 := by nlinarith only [hh, sq_nonneg h]
    nlinarith only [hsq1, h9, hε_le, hε0, sq_nonneg h]
  have hw2_bounds : ex1WeightsSW h ε 2 ∈ Set.Icc 0 (1 / 2) := by
    rw [ex1WeightsSW_def]; simp only [show (2 : ℕ) ≤ 2 by decide, ↓reduceIte, hIS2, hI2]
    have hh2 : h ^ 2 ≤ 1 / 400 := by nlinarith only [hh, hh20]
    have h17 : (17 / 2 : ℝ) ≤ (3 - (23 / 4) * h ^ 2) ^ 2 := by nlinarith only [hh2, sq_nonneg h]
    have hden_pos : 0 < h ^ 2 * (3 - (23 / 4) * h ^ 2) ^ 2 +
        (37 / 3) * h ^ 4 * (3 + (9 / 2) * h) ^ 2 + ε := by
      have : 0 < h ^ 2 * (3 - (23 / 4) * h ^ 2) ^ 2 :=
        mul_pos (sq_pos_of_pos hh) (by linarith only [h17])
      positivity
    refine swWeight_false_mem_half (by positivity) hden_pos ?_
    have hterm1 : (17 / 2) * h ^ 2 ≤ h ^ 2 * (3 - (23 / 4) * h ^ 2) ^ 2 := by
      nlinarith only [h17, sq_nonneg h]
    have hterm2 : (0 : ℝ) ≤ (37 / 3) * h ^ 4 * (3 + (9 / 2) * h) ^ 2 := by positivity
    have hh4 : h ^ 4 ≤ (1 / 400) * h ^ 2 := by nlinarith only [hh2, sq_nonneg h]
    linarith only [hterm1, hterm2, hh4, hε_le, hε0]
  have hw_jump : ∀ k ∈ Finset.Icc 3 5,
      ex1WeightsSW h ε k ∈ Set.Icc 0 1 ∧ ex1WeightsSW h ε k ≤ 46875 * h ^ 6 := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk3, hk5⟩
    have hnot : ¬ k ≤ 2 := by omega
    rw [ex1WeightsSW_def]; simp only [hnot, ↓reduceIte, hIS2]
    have hIk := ex1_globalSmoothInd_jump_ge hh hk3 hk5
    have hden_pos : 0 < globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k + ε := by
      linarith only [hIk, hε0]
    have hh2 : h ^ 2 ≤ 1 / 400 := by nlinarith only [hh, hh20]
    have hh4 : h ^ 4 ≤ (1 / 400) * h ^ 2 := by nlinarith only [hh2, sq_nonneg h]
    have hnum_le : 4 * h ^ 2 + (37 / 3) * h ^ 4 + ε ≤ 5 * h ^ 2 := by
      linarith only [hh4, hε_le, sq_nonneg h]
    have hle_den : 4 * h ^ 2 + (37 / 3) * h ^ 4 + ε ≤
        globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k + ε := by
      linarith only [hnum_le, hh2, hIk, hε0]
    refine ⟨swWeight_mem_Icc true (by positivity) hle_den hden_pos 3 3, ?_⟩
    rw [swWeight_def]; simp only [↓reduceIte]
    refine (min_le_left _ _).trans ?_
    obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = (4 * h ^ 2 + (37 / 3) * h ^ 4 + ε) /
        (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k + ε) := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by rw [hq_eq]; positivity
    have hq1 : q ≤ 1 := by rw [hq_eq]; exact (div_le_one hden_pos).mpr hle_den
    have hq_le : q ≤ 25 * h ^ 2 := by
      rw [hq_eq, div_le_iff₀ hden_pos]; nlinarith only [hnum_le, hIk, hε0, sq_nonneg h]
    rw [← hq_eq]
    exact (one_sub_one_sub_cube_le hq0 hq1).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq_le 3) (by norm_num)).trans_eq (by ring))
  obtain ⟨hp0, hp1, hp2, hpM⟩ := ex1_poly_errors hh hh1
  have hM'_le : ∀ k ≤ 5, |(extrapPoly (ex1Nodes h) (ex1Data h)
      (greedyLeft (ex1Nodes h) 5 (ex1Target h) k) k).eval (ex1Target h) -
      ex1Func (ex1Target h)| ≤ M := fun k hk ↦ (hpM k hk).trans_eq hM_eq.symm
  let p : ℕ → ℝ := fun k ↦
    (extrapPoly (ex1Nodes h) (ex1Data h) (greedyLeft (ex1Nodes h) 5 (ex1Target h) k) k).eval
      (ex1Target h)
  let uTrue : ℝ := ex1Func (ex1Target h)
  have hω_all : ∀ k ∈ Finset.Icc 1 5, ex1WeightsSW h ε k ∈ Set.Icc 0 1 := by
    intro k hk; have hk15 := Finset.mem_Icc.mp hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hw1_bounds.1, hw1_bounds.2.trans (by norm_num)⟩
    · exact ⟨hw2_bounds.1, hw2_bounds.2.trans (by norm_num)⟩
    all_goals exact (hw_jump _ (by decide)).1
  have hrec5 := weightedExtrapRec_five_sub_two_le (by positivity : 0 ≤ 46875 * h ^ 6) hω_all
    hM'_le (hw_jump 3 (by decide)).2 (hw_jump 4 (by decide)).2 (hw_jump 5 (by decide)).2
  have hrec2_eq : weightedExtrapRec p (ex1WeightsSW h ε) 2 - uTrue =
      (1 - ex1WeightsSW h ε 2) * (1 - ex1WeightsSW h ε 1) * (p 0 - uTrue) +
        (1 - ex1WeightsSW h ε 2) * ex1WeightsSW h ε 1 * (p 1 - uTrue) +
        ex1WeightsSW h ε 2 * (p 2 - uTrue) := by
    rw [weightedExtrapRec_succ, weightedExtrapRec_succ, weightedExtrapRec_zero]; ring
  have hw1_1 : 1 / 2 ≤ 1 - ex1WeightsSW h ε 1 ∧ 1 - ex1WeightsSW h ε 1 ≤ 1 :=
    ⟨by linarith only [hw1_bounds.2], by linarith only [hw1_bounds.1]⟩
  have hw2_1 : 1 / 2 ≤ 1 - ex1WeightsSW h ε 2 ∧ 1 - ex1WeightsSW h ε 2 ≤ 1 :=
    ⟨by linarith only [hw2_bounds.2], by linarith only [hw2_bounds.1]⟩
  have hh2_le : h ^ 2 ≤ (1 / 20) * h := (sq h).trans_le (mul_le_mul_of_nonneg_right hh20 hh.le)
  have hh3_le : h ^ 3 ≤ (1 / 400) * h := (by ring : h ^ 3 = h * h ^ 2).trans_le
    ((mul_le_mul hh20 hh2_le (sq_nonneg h) (by norm_num)).trans_eq (by ring))
  have hrec2_upper : weightedExtrapRec p (ex1WeightsSW h ε) 2 - uTrue ≤ -(1 / 2) * h := by
    rw [hrec2_eq]
    have ht1 : (1 - ex1WeightsSW h ε 2) * (1 - ex1WeightsSW h ε 1) * (p 0 - uTrue) ≤
        -(3 / 4) * h := by
      have hp0_le : p 0 - uTrue ≤ -3 * h := by
        dsimp [p, uTrue]; rw [hp0]; linarith only [sq_nonneg h, pow_nonneg hh.le 3]
      have hwprod : 1 / 4 ≤ (1 - ex1WeightsSW h ε 2) * (1 - ex1WeightsSW h ε 1) :=
        (by norm_num : (1 : ℝ) / 4 = (1 / 2) * (1 / 2)).trans_le
          (mul_le_mul hw2_1.1 hw1_1.1 (by norm_num) (by linarith only [hw2_1.1]))
      calc (1 - ex1WeightsSW h ε 2) * (1 - ex1WeightsSW h ε 1) * (p 0 - uTrue)
          ≤ (1 - ex1WeightsSW h ε 2) * (1 - ex1WeightsSW h ε 1) * (-3 * h) :=
            mul_le_mul_of_nonneg_left hp0_le
              (mul_nonneg (by linarith only [hw2_1.1]) (by linarith only [hw1_1.1]))
        _ ≤ (1 / 4) * (-3 * h) := mul_le_mul_of_nonpos_right hwprod (by linarith only [hh])
        _ = -(3 / 4) * h := by ring
    have ht2 : (1 - ex1WeightsSW h ε 2) * ex1WeightsSW h ε 1 * (p 1 - uTrue) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith only [hw2_1.1]) hw1_bounds.1)
        (by dsimp [p, uTrue]; rw [hp1]; linarith only [sq_nonneg h, pow_nonneg hh.le 3])
    have ht3 : ex1WeightsSW h ε 2 * (p 2 - uTrue) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      hw2_bounds.1 (by dsimp [p, uTrue]; rw [hp2]; linarith only [pow_nonneg hh.le 3])
    linarith only [ht1, ht2, ht3, hh.le]
  have hrec2_abs : |weightedExtrapRec p (ex1WeightsSW h ε) 2 - uTrue| ≤ 5 * h := by
    rw [hrec2_eq]
    have hp0_abs : |p 0 - uTrue| ≤ 4 * h := by
      dsimp [p, uTrue]
      rw [hp0, abs_of_nonpos (by linarith only [hh.le, sq_nonneg h, pow_nonneg hh.le 3])]
      linarith only [hh.le, hh2_le, hh3_le]
    have hp1_abs : |p 1 - uTrue| ≤ h := by
      dsimp [p, uTrue]; rw [hp1, abs_of_nonpos (by linarith only [sq_nonneg h, pow_nonneg hh.le 3])]
      linarith only [hh.le, hh2_le, hh3_le]
    have hp2_abs : |p 2 - uTrue| ≤ h := by
      dsimp [p, uTrue]; rw [hp2, abs_of_nonpos (by linarith only [pow_nonneg hh.le 3])]
      linarith only [hh.le, hh3_le]
    have h01 : (1 - ex1WeightsSW h ε 2) * (1 - ex1WeightsSW h ε 1) * |p 0 - uTrue| ≤ 4 * h :=
      (mul_le_mul (mul_le_mul hw2_1.2 hw1_1.2 (by linarith only [hw1_1.1]) zero_le_one)
        hp0_abs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have h11 : (1 - ex1WeightsSW h ε 2) * ex1WeightsSW h ε 1 * |p 1 - uTrue| ≤ (1 / 2) * h :=
      (mul_le_mul (mul_le_mul hw2_1.2 hw1_bounds.2 hw1_bounds.1 zero_le_one)
        hp1_abs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have h21 : ex1WeightsSW h ε 2 * |p 2 - uTrue| ≤ (1 / 2) * h :=
      (mul_le_mul hw2_bounds.2 hp2_abs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    simp only [abs_mul]
    rw [abs_of_nonneg (by linarith only [hw2_1.1]), abs_of_nonneg (by linarith only [hw1_1.1]),
      abs_of_nonneg hw1_bounds.1, abs_of_nonneg hw2_bounds.1]
    linarith only [h01, h11, h21]
  have hh6_small : 6 * M * (46875 * h ^ 6) ≤ (1 / 4) * h := by
    have hh_bound : h ≤ 1 / (4 * (6 * M * 46875 + 1)) := hh_top.le.trans (min_le_right _ _)
    have hh5 : h ^ 5 ≤ h := by
      rw [pow_succ]; exact mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le hh1)
    have hcoeff : (6 * M * 46875) * h ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hh_bound; linarith only [hh_bound, hh]
    calc 6 * M * (46875 * h ^ 6) = (6 * M * 46875) * h ^ 5 * h := by ring
      _ ≤ (6 * M * 46875) * h * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh5 (by positivity)) hh.le
      _ ≤ (1 / 4) * h := mul_le_mul_of_nonneg_right hcoeff hh.le
  rw [weightedExtrap_def]
  change (1 / 4) * h ≤ |weightedExtrapRec p (ex1WeightsSW h ε) 5 - uTrue| ∧
    |weightedExtrapRec p (ex1WeightsSW h ε) 5 - uTrue| ≤ 6 * h
  change |weightedExtrapRec p (ex1WeightsSW h ε) 5 -
      weightedExtrapRec p (ex1WeightsSW h ε) 2| ≤ 6 * M * (46875 * h ^ 6) at hrec5
  have h5_sub_2 : weightedExtrapRec p (ex1WeightsSW h ε) 5 -
      weightedExtrapRec p (ex1WeightsSW h ε) 2 ≤ 6 * M * (46875 * h ^ 6) :=
    (le_abs_self _).trans hrec5
  have hsplit : weightedExtrapRec p (ex1WeightsSW h ε) 5 - uTrue =
      (weightedExtrapRec p (ex1WeightsSW h ε) 2 - uTrue) +
      (weightedExtrapRec p (ex1WeightsSW h ε) 5 - weightedExtrapRec p (ex1WeightsSW h ε) 2) := by
    ring
  refine ⟨by linarith only [hrec2_upper, h5_sub_2, hh6_small,
      neg_le_abs (weightedExtrapRec p (ex1WeightsSW h ε) 5 - uTrue)], ?_⟩
  linarith only [hh.le, hrec2_abs, hrec5, hh6_small, hsplit ▸ abs_add_le
    (weightedExtrapRec p (ex1WeightsSW h ε) 2 - uTrue)
    (weightedExtrapRec p (ex1WeightsSW h ε) 5 - weightedExtrapRec p (ex1WeightsSW h ε) 2)]

/-- Simple weights (`s₁ = s₂ = 3, r₀ = 2`) fail to achieve third-order `O(h^3)` accuracy on
the first benchmark. -/
theorem ex1_sw_not_third_order :
    ¬ (∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
      |weightedExtrap (ex1Nodes h) (ex1Data h) 5 (ex1Target h) (ex1WeightsSW h 0) -
        ex1Func (ex1Target h)| ≤ C * h ^ 3) := by
  rintro ⟨C, h₀, hh₀, hbound⟩
  obtain ⟨c₁, hc₁, _, _, h₁, hh₁, hsub⟩ := ex1_sw_suboptimal_bounds
  let m : ℝ := min (min h₀ h₁) (min 1 (c₁ / (2 * (|C| + 1))))
  let h : ℝ := m / 2
  have hh_pos : 0 < h := by dsimp [h, m]; positivity
  have hm0 : m ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ h₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm_one : m ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmc : m ≤ c₁ / (2 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hh_lt0 : h < h₀ := by dsimp [h] at hh_pos ⊢; linarith only [hh_pos, hm0]
  have hh_lt1 : h < h₁ := by dsimp [h] at hh_pos ⊢; linarith only [hh_pos, hm1]
  have hh1 : h ≤ 1 := by dsimp [h] at hh_pos ⊢; linarith only [hh_pos, hm_one]
  have hh_le_c : h ≤ c₁ / (2 * (|C| + 1)) := by dsimp [h] at hh_pos ⊢; linarith only [hh_pos, hmc]
  have h1 := (hsub h ⟨hh_pos, hh_lt1⟩ 0 ⟨le_rfl, by positivity⟩).1
  have h2 := hbound h ⟨hh_pos, hh_lt0⟩
  have hC : C * h ^ 3 ≤ (|C| + 1) * h ^ 3 :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (pow_nonneg hh_pos.le 3)
  have hquad : (|C| + 1) * h ^ 2 ≤ c₁ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hh_le_c
    have hsq : h ^ 2 ≤ h := (sq h).trans_le (mul_le_of_le_one_left hh_pos.le hh1)
    nlinarith only [hh_le_c, hsq, abs_nonneg C]
  have hcub : (|C| + 1) * h ^ 3 ≤ (c₁ / 2) * h :=
    (by ring : (|C| + 1) * h ^ 3 = ((|C| + 1) * h ^ 2) * h).trans_le
      (mul_le_mul_of_nonneg_right hquad hh_pos.le)
  nlinarith only [h1, h2, hC, hcub, hc₁, hh_pos]

/-- Improved weights (`d = 3, r₀ = 1`) for the six-point piecewise-polynomial benchmark. -/
noncomputable def ex1WeightsIW (h ε : ℝ) (k : ℕ) : ℝ :=
  let IS1 := minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1
  let Ik := globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k
  let I5 := globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 5
  iwWeight (iwRho (iwSigma IS1 Ik ε) (iwTau Ik I5) 3)

theorem ex1WeightsIW_def (h ε : ℝ) (k : ℕ) :
    ex1WeightsIW h ε k =
      iwWeight (iwRho
        (iwSigma (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1)
          (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) ε)
        (iwTau (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k)
          (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 5)) 3) := by rfl

/-- Improved weights (`d = 3, r₀ = 1`) recover optimal third-order `O(h^3)` accuracy on the
first benchmark. -/
theorem ex1_iw_third_order :
    ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
      |weightedExtrap (ex1Nodes h) (ex1Data h) 5 (ex1Target h) (ex1WeightsIW h 0) -
        ex1Func (ex1Target h)| ≤ C * h ^ 3 := by
  obtain ⟨C₅, hC₅, hI5_top⟩ := globalSmoothInd_top_le_const 5 (by decide)
  obtain ⟨A₃, hA₃_eq⟩ :
      ∃ A₃ : ℝ, A₃ = (∑ k ∈ Finset.Icc 0 5, lebesgueConstUnif (5 - k) k 6) * 50 + 100 := ⟨_, rfl⟩
  have hA₃ : 0 ≤ A₃ := by
    rw [hA₃_eq]; exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      lebesgueConstUnif_nonneg _ _ _) (by norm_num)) (by norm_num)
  let B₁ : ℝ := 216000
  let B₂ : ℝ := 78125 * 2500 * C₅
  refine ⟨B₁ ^ 2 * 50 + B₁ * 21 + 6 + 3 * B₂ * (50 + 21 + 6 + 2 * A₃), by positivity,
    1 / 10, by norm_num, ?_⟩
  intro h ⟨hh, hh10⟩
  have hh1 : h ≤ 1 := by linarith
  have hIS1 := ex1_minSubSmoothInd_one_one hh (by linarith)
  have hIS1_lb : 2 * h ^ 2 ≤ minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1 := by
    rw [hIS1]; nlinarith [sq_nonneg h]
  have hIS1_ub : minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1 ≤ 4 * h ^ 2 := by
    rw [hIS1]; have : (1 - 2 * h) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg h]
  have hI5_lb : 1 / 5 ≤ globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 5 :=
    ex1_globalSmoothInd_jump_ge hh (by decide) le_rfl
  have hI5_ub : globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 5 ≤ C₅ * 50 ^ 2 :=
    hI5_top (c := 1 - (5 / 2) * h) hh (fun m ↦ by simp [ex1Nodes_apply]; ring)
      (ex1_greedyLeft_eq hh le_rfl) (by norm_num) fun _ hm ↦ ex1_data_le_50 hh hh1 hm
  have hsmooth_w : ∀ k ∈ ({1, 2} : Finset ℕ),
      ex1WeightsIW h 0 k ∈ Set.Icc 0 1 ∧ 1 - ex1WeightsIW h 0 k ≤ B₁ * h ^ 2 := by
    intro k hk
    have hIk_bounds : 8 * h ^ 2 ≤ globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k ∧
        globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k ≤ 25 * h ^ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [ex1_globalSmoothInd_one hh]
        constructor <;> nlinarith [sq_nonneg h, pow_nonneg hh.le 3, pow_nonneg hh.le 4]
      · rw [ex1_globalSmoothInd_two hh]
        constructor <;> nlinarith [sq_nonneg h, pow_nonneg hh.le 3, pow_nonneg hh.le 4]
    have hIk_pos : 0 < globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k := by
      linarith [sq_pos_of_pos hh]
    rw [ex1WeightsIW_def]
    set IS1 := minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1
    set Ik := globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k
    set I5 := globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 5
    have hσ_eq : iwSigma IS1 Ik 0 = IS1 / Ik := by
      rw [iwSigma_def, add_zero, add_zero]
      exact min_eq_left ((div_le_one hIk_pos).mpr (by linarith [sq_nonneg h]))
    have hσ_lb : 2 / 25 ≤ IS1 / Ik := by rw [le_div_iff₀ hIk_pos]; linarith
    have hσ_ub : IS1 / Ik ≤ 1 := (div_le_one hIk_pos).mpr (by linarith [sq_nonneg h])
    have hτ_ub : iwTau Ik I5 ≤ 125 * h ^ 2 := by
      rw [iwTau_def, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg h, hIk_bounds.2, hI5_lb]
    have hτ_nn : 0 ≤ iwTau Ik I5 := by rw [iwTau_def]; positivity
    have hquot_ub : (1 - IS1 / Ik) / (IS1 / Ik) ≤ 12 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hquot_nn : 0 ≤ (1 - IS1 / Ik) / (IS1 / Ik) :=
      div_nonneg (sub_nonneg.mpr hσ_ub) (by linarith)
    have hρ_nn : 0 ≤ iwRho (iwSigma IS1 Ik 0) (iwTau Ik I5) 3 := by
      rw [iwRho_def, hσ_eq]; exact mul_nonneg hτ_nn (pow_nonneg hquot_nn 3)
    have hρ_ub : iwRho (iwSigma IS1 Ik 0) (iwTau Ik I5) 3 ≤ B₁ * h ^ 2 := by
      rw [iwRho_def, hσ_eq]
      exact (mul_le_mul hτ_ub (pow_le_pow_left₀ hquot_nn hquot_ub 3) (pow_nonneg hquot_nn 3)
        (by positivity)).trans_eq (by dsimp [B₁]; ring)
    have hw_mem := iwWeight_mem_Ioc hρ_nn
    refine ⟨⟨hw_mem.1.le, hw_mem.2⟩, ?_⟩
    rw [iwWeight_def, one_sub_div (by linarith), add_sub_cancel_left]
    exact (div_le_self hρ_nn (by linarith)).trans hρ_ub
  have hjump_w : ∀ k ∈ Finset.Icc 3 5,
      ex1WeightsIW h 0 k ∈ Set.Icc 0 1 ∧ ex1WeightsIW h 0 k ≤ B₂ * h ^ 6 := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk3, hk5⟩
    have hIk_lb := ex1_globalSmoothInd_jump_ge hh hk3 hk5
    have hIk_pos : 0 < globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k := by linarith
    rw [ex1WeightsIW_def]
    set IS1 := minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1
    set Ik := globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k
    set I5 := globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 5
    have hIS1_pos : 0 < IS1 := by linarith [sq_pos_of_pos hh]
    have hσ_ub : IS1 / Ik ≤ 20 * h ^ 2 := by
      rw [div_le_iff₀ hIk_pos]; nlinarith [sq_nonneg h, hIk_lb, hIS1_ub]
    have hσ_eq : iwSigma IS1 Ik 0 = IS1 / Ik := by
      rw [iwSigma_def, add_zero, add_zero]
      exact min_eq_left (hσ_ub.trans (by nlinarith [sq_nonneg h]))
    have hσ_pos : 0 < IS1 / Ik := div_pos hIS1_pos hIk_pos
    have hquot_lb : 1 / (25 * h ^ 2) ≤ (1 - IS1 / Ik) / (IS1 / Ik) := by
      rw [le_div_iff₀ hσ_pos]
      have : 1 - IS1 / Ik ≥ 4 / 5 := by nlinarith [sq_nonneg h]
      have : (1 / (25 * h ^ 2)) * (IS1 / Ik) ≤ (1 / (25 * h ^ 2)) * (20 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hσ_ub (by positivity)
      have hhne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
      have hsimp : (1 / (25 * h ^ 2)) * (20 * h ^ 2) = 4 / 5 := by field_simp [hhne]; norm_num
      linarith
    have hτ_lb : 1 / (12500 * C₅) ≤ iwTau Ik I5 := by
      rw [iwTau_def, le_div_iff₀ (by linarith)]
      calc (1 / (12500 * C₅)) * I5 ≤ (1 / (12500 * C₅)) * (C₅ * 50 ^ 2) :=
            mul_le_mul_of_nonneg_left hI5_ub (by positivity)
        _ = 1 / 5 := by field_simp [hC₅.ne']; norm_num
        _ ≤ Ik := hIk_lb
    have hρ_lb : 1 / (B₂ * h ^ 6) ≤ iwRho (iwSigma IS1 Ik 0) (iwTau Ik I5) 3 := by
      rw [iwRho_def, hσ_eq]
      calc 1 / (B₂ * h ^ 6) = (1 / (12500 * C₅)) * (1 / (25 * h ^ 2)) ^ 3 := by
            dsimp [B₂]; field_simp [hC₅.ne', hh.ne']; ring
        _ ≤ iwTau Ik I5 * ((1 - IS1 / Ik) / (IS1 / Ik)) ^ 3 := mul_le_mul hτ_lb
            (pow_le_pow_left₀ (by positivity) hquot_lb 3) (by positivity)
            (by rw [iwTau_def]; positivity)
    have hρ_nn : 0 ≤ iwRho (iwSigma IS1 Ik 0) (iwTau Ik I5) 3 := le_trans (by positivity) hρ_lb
    have hw_mem := iwWeight_mem_Ioc hρ_nn
    refine ⟨⟨hw_mem.1.le, hw_mem.2⟩, ?_⟩
    rw [iwWeight_def]
    exact (one_div_le_one_div_of_le (by dsimp [B₂]; positivity)
      (by linarith)).trans_eq (one_div_one_div _)
  obtain ⟨hp0, hp1, hp2, hpM⟩ := ex1_poly_errors hh hh1
  have hh2_le : h ^ 2 ≤ h := (sq h).trans_le (mul_le_of_le_one_left hh.le hh1)
  have hh3_le : h ^ 3 ≤ h :=
    (pow_succ h 2).symm ▸ mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le hh1)
  have hh3_le2 : h ^ 3 ≤ h ^ 2 := (pow_succ h 2).symm ▸ mul_le_of_le_one_right (sq_nonneg h) hh1
  have hp0_abs : |(extrapPoly (ex1Nodes h) (ex1Data h)
      (greedyLeft (ex1Nodes h) 5 (ex1Target h) 0) 0).eval (ex1Target h) -
      ex1Func (ex1Target h)| ≤ 50 * h := by
    rw [hp0, abs_of_nonpos (by linarith [sq_nonneg h, pow_nonneg hh.le 3])]; linarith
  have hp1_abs : |(extrapPoly (ex1Nodes h) (ex1Data h)
      (greedyLeft (ex1Nodes h) 5 (ex1Target h) 1) 1).eval (ex1Target h) -
      ex1Func (ex1Target h)| ≤ 21 * h ^ 2 := by
    rw [hp1, abs_of_nonpos (by linarith [sq_nonneg h, pow_nonneg hh.le 3])]; linarith
  have hp2_abs : |(extrapPoly (ex1Nodes h) (ex1Data h)
      (greedyLeft (ex1Nodes h) 5 (ex1Target h) 2) 2).eval (ex1Target h) -
      ex1Func (ex1Target h)| ≤ 6 * h ^ 3 := by
    rw [hp2, abs_of_nonpos (by linarith [pow_nonneg hh.le 3])]; linarith
  have hω_all : ∀ k ∈ Finset.Icc 1 5, ex1WeightsIW h 0 k ∈ Set.Icc 0 1 := fun k hk ↦ by
    have hk15 := Finset.mem_Icc.mp hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl
    exacts [(hsmooth_w 1 (by decide)).1, (hsmooth_w 2 (by decide)).1,
      (hjump_w _ (by decide)).1, (hjump_w _ (by decide)).1, (hjump_w _ (by decide)).1]
  rw [weightedExtrap_def]
  exact weightedExtrapRec_five_error_le hh.le hh1 (by norm_num) (by norm_num) (by norm_num)
    hA₃ (by positivity) (by positivity) hω_all hp0_abs hp1_abs hp2_abs
    ((hpM 3 (by decide)).trans_eq hA₃_eq.symm) ((hpM 4 (by decide)).trans_eq hA₃_eq.symm)
    ((hpM 5 (by decide)).trans_eq hA₃_eq.symm)
    (hsmooth_w 1 (by decide)).2 (hsmooth_w 2 (by decide)).2
    (hjump_w 3 (by decide)).2 (hjump_w 4 (by decide)).2 (hjump_w 5 (by decide)).2

end ExampleOneRates

end Papers.arxiv_2501_17106
