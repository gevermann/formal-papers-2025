module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson J. Chen, Vincent Nguyen, "A series
   involving a product of four consecutive harmonic numbers", arXiv:2507.19502,
   https://arxiv.org/abs/2507.19502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.AuYeung
public import Papers.arxiv_2507_19502.Expansion

import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Evaluation of the Thirteen Auxiliary Subseries and the Three-Factor Product Series

This module establishes summability and exact closed-form evaluations for the thirteen auxiliary
subseries $\mathcal{S}_1, \dots, \mathcal{S}_{13}$ arising from the partial-fraction expansion of
$\frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)}$ in `arXiv:2507.19502`, as well as the
three-factor consecutive harmonic product series:
* re-indexed Riemann zeta combinations $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_3$
  (`tsum_subseriesTerm1`, `tsum_subseriesTerm2`, `tsum_subseriesTerm3`);
* telescoping harmonic power combinations $\mathcal{S}_4, \mathcal{S}_5, \mathcal{S}_6,
  \mathcal{S}_7$ (`tsum_subseriesTerm4`, `tsum_subseriesTerm5`, `tsum_subseriesTerm6`,
  `tsum_subseriesTerm7`);
* re-indexed linear and quadratic Euler-sum combinations $\mathcal{S}_8, \mathcal{S}_9,
  \mathcal{S}_{10}, \mathcal{S}_{11}$ (`tsum_subseriesTerm8`, `tsum_subseriesTerm9`,
  `tsum_subseriesTerm10`, `tsum_subseriesTerm11`);
* higher-power telescoping Euler-sum combinations $\mathcal{S}_{12}, \mathcal{S}_{13}$
  (`tsum_subseriesTerm12`, `tsum_subseriesTerm13`);
* summability and evaluation of $\sum_{k=1}^\infty \frac{H_k H_{k+1} H_{k+2}}{k(k+1)(k+2)} =
  -\frac{1}{2}\mathrm{Re}\,\zeta(2) + \frac{5}{4}\mathrm{Re}\,\zeta(3) +
  \frac{5}{8}\mathrm{Re}\,\zeta(4)$ (`tsum_threeConsecHarmonicTerm_succ`,
  `tsum_threeConsecHarmonicTerm`).

## Main declarations

- `Papers.arxiv_2507_19502.summable_subseriesTerm1` through `summable_subseriesTerm13`:
  summability of each shifted subseries summand $k \mapsto \mathcal{S}_i(k + 1)$ over $\mathbb{N}$
- `tsum_subseriesTerm1`, `tsum_subseriesTerm2`, `tsum_subseriesTerm3`: closed-form evaluations
  of $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_3$
- `tsum_subseriesTerm4`, `tsum_subseriesTerm5`, `tsum_subseriesTerm6`, `tsum_subseriesTerm7`:
  closed-form telescoping evaluations of $\mathcal{S}_4, \mathcal{S}_5, \mathcal{S}_6,
  \mathcal{S}_7$
- `tsum_subseriesTerm8`, `tsum_subseriesTerm9`, `tsum_subseriesTerm10`, `tsum_subseriesTerm11`:
  closed-form Euler-sum evaluations of $\mathcal{S}_8, \mathcal{S}_9, \mathcal{S}_{10},
  \mathcal{S}_{11}$
- `tsum_subseriesTerm12`, `tsum_subseriesTerm13`: closed-form telescoping evaluations of
  $\mathcal{S}_{12}, \mathcal{S}_{13}$
- `summable_threeConsecHarmonicTerm_succ`, `summable_threeConsecHarmonicTerm`,
  `tsum_threeConsecHarmonicTerm_succ`, `tsum_threeConsecHarmonicTerm`: summability and exact
  value of the three-factor consecutive harmonic product series

## Source correspondence (`arXiv:2507.19502`)

- `main.tex`, Equation:
  `summable_threeConsecHarmonicTerm_succ`, `summable_threeConsecHarmonicTerm`,
  `tsum_threeConsecHarmonicTerm_succ`, `tsum_threeConsecHarmonicTerm`
- `main.tex`, Lemma:
  `summable_subseriesTerm1` through `summable_subseriesTerm3`, `tsum_subseriesTerm1`,
  `tsum_subseriesTerm2`, `tsum_subseriesTerm3`
- `main.tex`, Lemma:
  `summable_subseriesTerm4` through `summable_subseriesTerm7`, `tsum_subseriesTerm4`,
  `tsum_subseriesTerm5`, `tsum_subseriesTerm6`, `tsum_subseriesTerm7`
- `main.tex`, Lemma:
  `summable_subseriesTerm8` through `summable_subseriesTerm11`, `tsum_subseriesTerm8`,
  `tsum_subseriesTerm9`, `tsum_subseriesTerm10`, `tsum_subseriesTerm11`
- `main.tex`, Lemma:
  `summable_subseriesTerm12`, `summable_subseriesTerm13`, `tsum_subseriesTerm12`,
  `tsum_subseriesTerm13`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19502

open Filter Finset
open scoped Topology

/-! ### Re-indexed $p$-Series Helpers -/

private lemma summable_one_div_nat_add_pow {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + m) ^ p) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ((Harmonic.summable_one_div_nat_add_one_pow hp).comp_injective
    (add_left_injective m')).congr fun k ↦ ?_
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma tsum_one_div_nat_add_two_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ p) = (riemannZeta (p : ℂ)).re - 1 := by
  have hs := (Harmonic.summable_one_div_nat_add_one_pow hp).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [CharP.cast_eq_zero, zero_add, one_pow, div_one] at hs
  have hcongr : (∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ p) =
      ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ p := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [hcongr, Harmonic.tsum_one_div_nat_add_one_pow hp] at hs
  linarith

private lemma tsum_one_div_nat_add_three_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, 1 / ((k : ℝ) + 3) ^ p) = (riemannZeta (p : ℂ)).re - 1 - 1 / (2 : ℝ) ^ p := by
  have hs := (summable_one_div_nat_add_pow (m := 2) (by omega) hp).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [CharP.cast_eq_zero, zero_add, Nat.cast_ofNat] at hs
  have hcongr : (∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 2) ^ p) =
      ∑' k : ℕ, 1 / ((k : ℝ) + 3) ^ p := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [hcongr, tsum_one_div_nat_add_two_pow hp] at hs
  linarith

private lemma tsum_one_div_nat_add_four_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, 1 / ((k : ℝ) + 4) ^ p) =
      (riemannZeta (p : ℂ)).re - 1 - 1 / (2 : ℝ) ^ p - 1 / (3 : ℝ) ^ p := by
  have hs := (summable_one_div_nat_add_pow (m := 3) (by omega) hp).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [CharP.cast_eq_zero, zero_add, Nat.cast_ofNat] at hs
  have hcongr : (∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 3) ^ p) =
      ∑' k : ℕ, 1 / ((k : ℝ) + 4) ^ p := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [hcongr, tsum_one_div_nat_add_three_pow hp] at hs
  linarith

/-! ### Lemma `ReIndexZetaLemma`: $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_3$ -/

/-- Summability of the shifted first subseries $k \mapsto \mathcal{S}_1(k + 1)$. -/
theorem summable_subseriesTerm1 : Summable (fun k : ℕ ↦ subseriesTerm1 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm1 (k + 1)) = fun k : ℕ ↦
      11 / 2 * (1 / ((k : ℝ) + 2) ^ 2) - 131 / 6 * (1 / ((k : ℝ) + 3) ^ 2) +
        11 * (1 / ((k : ℝ) + 4) ^ 2) := funext fun k ↦ by
    rw [subseriesTerm1_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  exact (((summable_one_div_nat_add_pow (m := 2) (by omega) le_rfl).mul_left (11 / 2)).sub
    ((summable_one_div_nat_add_pow (m := 3) (by omega) le_rfl).mul_left (131 / 6))).add
    ((summable_one_div_nat_add_pow (m := 4) (by omega) le_rfl).mul_left 11)

/-- Evaluation $\mathcal{S}_1 = \sum_{k=1}^\infty \left(\frac{11}{2(k+1)^2} -
\frac{131}{6(k+2)^2} + \frac{11}{(k+3)^2}\right) = \frac{491}{72} - \frac{16}{3}\mathrm{Re}\,
\zeta(2)$. -/
theorem tsum_subseriesTerm1 :
    (∑' k : ℕ, subseriesTerm1 (k + 1)) = 491 / 72 - 16 / 3 * (riemannZeta 2).re := by
  have h2 := (summable_one_div_nat_add_pow (m := 2) (by omega) le_rfl).mul_left (11 / 2)
  have h3 := (summable_one_div_nat_add_pow (m := 3) (by omega) le_rfl).mul_left (131 / 6)
  have h4 := (summable_one_div_nat_add_pow (m := 4) (by omega) le_rfl).mul_left 11
  simp only [Nat.cast_ofNat] at h2 h3 h4
  have heq : (fun k : ℕ ↦ subseriesTerm1 (k + 1)) = fun k : ℕ ↦
      11 / 2 * (1 / ((k : ℝ) + 2) ^ 2) - 131 / 6 * (1 / ((k : ℝ) + 3) ^ 2) +
        11 * (1 / ((k : ℝ) + 4) ^ 2) := funext fun k ↦ by
    rw [subseriesTerm1_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq, (h2.sub h3).tsum_add h4, h2.tsum_sub h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_one_div_nat_add_two_pow le_rfl, tsum_one_div_nat_add_three_pow le_rfl,
    tsum_one_div_nat_add_four_pow le_rfl]
  norm_num [Nat.cast_ofNat]
  ring

/-- Summability of the shifted second subseries $k \mapsto \mathcal{S}_2(k + 1)$. -/
theorem summable_subseriesTerm2 : Summable (fun k : ℕ ↦ subseriesTerm2 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm2 (k + 1)) = fun k : ℕ ↦
      (-5) * (1 / ((k : ℝ) + 2) ^ 3) + 109 / 8 * (1 / ((k : ℝ) + 3) ^ 3) -
        41 / 4 * (1 / ((k : ℝ) + 4) ^ 3) := funext fun k ↦ by
    rw [subseriesTerm2_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  exact (((summable_one_div_nat_add_pow (m := 2) (by omega) (by omega)).mul_left (-5)).add
    ((summable_one_div_nat_add_pow (m := 3) (by omega) (by omega)).mul_left (109 / 8))).sub
    ((summable_one_div_nat_add_pow (m := 4) (by omega) (by omega)).mul_left (41 / 4))

/-- Evaluation $\mathcal{S}_2 = \sum_{k=1}^\infty \left(-\frac{5}{(k+1)^3} +
\frac{109}{8(k+2)^3} - \frac{41}{4(k+3)^3}\right) = \frac{2735}{1728} - \frac{13}{8}\mathrm{Re}\,
\zeta(3)$. -/
theorem tsum_subseriesTerm2 :
    (∑' k : ℕ, subseriesTerm2 (k + 1)) = 2735 / 1728 - 13 / 8 * (riemannZeta 3).re := by
  have h2 :=
    (summable_one_div_nat_add_pow (m := 2) (p := 3) (by omega) (by decide)).mul_left (-5)
  have h3 :=
    (summable_one_div_nat_add_pow (m := 3) (p := 3) (by omega) (by decide)).mul_left (109 / 8)
  have h4 :=
    (summable_one_div_nat_add_pow (m := 4) (p := 3) (by omega) (by decide)).mul_left (41 / 4)
  simp only [Nat.cast_ofNat] at h2 h3 h4
  have heq : (fun k : ℕ ↦ subseriesTerm2 (k + 1)) = fun k : ℕ ↦
      (-5) * (1 / ((k : ℝ) + 2) ^ 3) + 109 / 8 * (1 / ((k : ℝ) + 3) ^ 3) -
        41 / 4 * (1 / ((k : ℝ) + 4) ^ 3) := funext fun k ↦ by
    rw [subseriesTerm2_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq, (h2.add h3).tsum_sub h4, h2.tsum_add h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_one_div_nat_add_two_pow (by decide), tsum_one_div_nat_add_three_pow (by decide),
    tsum_one_div_nat_add_four_pow (by decide)]
  norm_num [Nat.cast_ofNat]
  ring

/-- Summability of the shifted third subseries $k \mapsto \mathcal{S}_3(k + 1)$. -/
theorem summable_subseriesTerm3 : Summable (fun k : ℕ ↦ subseriesTerm3 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm3 (k + 1)) = fun k : ℕ ↦
      1 * (1 / ((k : ℝ) + 2) ^ 4) - 5 / 2 * (1 / ((k : ℝ) + 3) ^ 4) +
        11 / 6 * (1 / ((k : ℝ) + 4) ^ 4) := funext fun k ↦ by
    rw [subseriesTerm3_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  exact (((summable_one_div_nat_add_pow (m := 2) (by omega) (by decide)).mul_left 1).sub
    ((summable_one_div_nat_add_pow (m := 3) (by omega) (by decide)).mul_left (5 / 2))).add
    ((summable_one_div_nat_add_pow (m := 4) (by omega) (by decide)).mul_left (11 / 6))

/-- Evaluation $\mathcal{S}_3 = \sum_{k=1}^\infty \left(\frac{1}{(k+1)^4} -
\frac{5}{2(k+2)^4} + \frac{11}{6(k+3)^4}\right) = -\frac{611}{1944} + \frac{1}{3}\mathrm{Re}\,
\zeta(4)$. -/
theorem tsum_subseriesTerm3 :
    (∑' k : ℕ, subseriesTerm3 (k + 1)) = -611 / 1944 + 1 / 3 * (riemannZeta 4).re := by
  have h2 :=
    (summable_one_div_nat_add_pow (m := 2) (p := 4) (by omega) (by decide)).mul_left 1
  have h3 :=
    (summable_one_div_nat_add_pow (m := 3) (p := 4) (by omega) (by decide)).mul_left (5 / 2)
  have h4 :=
    (summable_one_div_nat_add_pow (m := 4) (p := 4) (by omega) (by decide)).mul_left (11 / 6)
  simp only [Nat.cast_ofNat] at h2 h3 h4
  have heq : (fun k : ℕ ↦ subseriesTerm3 (k + 1)) = fun k : ℕ ↦
      1 * (1 / ((k : ℝ) + 2) ^ 4) - 5 / 2 * (1 / ((k : ℝ) + 3) ^ 4) +
        11 / 6 * (1 / ((k : ℝ) + 4) ^ 4) := funext fun k ↦ by
    rw [subseriesTerm3_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq, (h2.sub h3).tsum_add h4, h2.tsum_sub h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_one_div_nat_add_two_pow (by decide), tsum_one_div_nat_add_three_pow (by decide),
    tsum_one_div_nat_add_four_pow (by decide)]
  norm_num [Nat.cast_ofNat]
  ring

/-! ### Telescoping Helpers and Lemma `TelescopingLemma`: $\mathcal{S}_4, \mathcal{S}_5,
$\mathcal{S}_6, \mathcal{S}_7$ -/

private lemma exists_harmonic_pow_le_rpow_half (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (harmonic (N + 1) : ℝ) ^ m ≤ C * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  let ε : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs_pos : 0 < 1 - ε := by linarith
  refine ⟨ε⁻¹ ^ m, by positivity, fun N ↦ ?_⟩
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1_ge : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hH_nn : 0 ≤ (harmonic (N + 1) : ℝ) := by
    rw [← Harmonic.genHarmonic_one]; exact Harmonic.genHarmonic_nonneg _ _
  have hH_le : (harmonic (N + 1) : ℝ) ≤ ε⁻¹ * ((N : ℝ) + 1) ^ ε := by
    rw [← Harmonic.genHarmonic_one]
    have h1 := Harmonic.genHarmonic_anti_right (N + 1) (by linarith : 1 - ε ≤ 1)
    have h2 := Harmonic.genHarmonic_le_rpow_div_one_sub (N + 1) (s := 1 - ε) hs_pos (by linarith)
    have hsub : 1 - (1 - ε) = ε := by ring
    rw [hsub, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm] at h2
    exact h1.trans h2
  calc (harmonic (N + 1) : ℝ) ^ m
      ≤ (ε⁻¹ * ((N : ℝ) + 1) ^ ε) ^ m := pow_le_pow_left₀ hH_nn hH_le m
    _ = ε⁻¹ ^ m * (((N : ℝ) + 1) ^ ε) ^ m := mul_pow _ _ _
    _ = ε⁻¹ ^ m * ((N : ℝ) + 1) ^ (ε * (m : ℝ)) := by
        rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ ε), ← Real.rpow_mul hN1_pos.le]
    _ ≤ ε⁻¹ ^ m * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN1_ge ?_) (by positivity)
        dsimp only [ε]
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma tendsto_harmonic_pow_div_pow (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun N : ℕ ↦ (harmonic (N + 1) : ℝ) ^ m / ((N : ℝ) + 1) ^ p) atTop (𝓝 0) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_harmonic_pow_le_rpow_half m
  have h_upper : ∀ N : ℕ, 0 ≤ (harmonic (N + 1) : ℝ) ^ m / ((N : ℝ) + 1) ^ p ∧
      (harmonic (N + 1) : ℝ) ^ m / ((N : ℝ) + 1) ^ p ≤
        C * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun N ↦ by
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1_ge : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hH_nn : 0 ≤ (harmonic (N + 1) : ℝ) ^ m := pow_nonneg
      (by rw [← Harmonic.genHarmonic_one]; exact Harmonic.genHarmonic_nonneg _ _) m
    have hden : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ p := by
      simpa only [pow_one] using pow_le_pow_right₀ hN1_ge hp
    refine ⟨div_nonneg hH_nn (by positivity), ?_⟩
    calc (harmonic (N + 1) : ℝ) ^ m / ((N : ℝ) + 1) ^ p
        ≤ (harmonic (N + 1) : ℝ) ^ m / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left hH_nn hN1_pos hden
      _ ≤ (C * ((N : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_right (hC N) hN1_pos.le
      _ = C * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN1_pos]
          congr 2; norm_num
  have hlim : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hadd : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (hbase.comp hadd).const_mul C
  exact squeeze_zero (fun N ↦ (h_upper N).1) (fun N ↦ (h_upper N).2) hlim

private lemma summable_norm_harmonic_pow_div_pow_sub_succ (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun k : ℕ ↦
      ‖(harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p -
        (harmonic (k + 2) : ℝ) ^ m / ((k : ℝ) + 2) ^ p‖) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_harmonic_pow_le_rpow_half m
  have hs_base : Summable (fun k : ℕ ↦ (C * (p : ℝ) + C * (m : ℝ)) *
      ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have hr : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
      refine h.congr fun n ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
    exact ((hr.comp_injective (add_left_injective 1)).congr fun k ↦ by
      simp).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs_base
  let x : ℝ := (harmonic (k + 1) : ℝ)
  let y : ℝ := (harmonic (k + 2) : ℝ)
  let a : ℝ := (k : ℝ) + 1
  let b : ℝ := (k : ℝ) + 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have ha_ge : 1 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hba : b - a = 1 := by dsimp only [a, b]; ring
  have hy_eq : y = x + 1 / b := by
    dsimp only [x, y, b]
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [show k + 2 = (k + 1) + 1 from rfl, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, one_div, hcast]
  have hx_nn : 0 ≤ x := by
    dsimp only [x]; rw [← Harmonic.genHarmonic_one]; exact Harmonic.genHarmonic_nonneg _ _
  have hy_nn : 0 ≤ y := by rw [hy_eq]; positivity
  have hxy : x ≤ y := by rw [hy_eq]; linarith [show (0 : ℝ) ≤ 1 / b by positivity]
  have h1 : |x ^ m / a ^ p - x ^ m / b ^ p| ≤
      (C * (p : ℝ)) * a ^ (-(3 / 2 : ℝ)) := by
    have hbp : a ^ p ≤ b ^ p := pow_le_pow_left₀ ha_pos.le hab p
    have hdiff_nn : 0 ≤ x ^ m / a ^ p - x ^ m / b ^ p :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left (pow_nonneg hx_nn m) (pow_pos ha_pos p) hbp)
    rw [abs_of_nonneg hdiff_nn]
    have hsub_eq : x ^ m / a ^ p - x ^ m / b ^ p =
        x ^ m * (b ^ p - a ^ p) / (a ^ p * b ^ p) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    have hbp_sub : b ^ p - a ^ p ≤ (p : ℝ) * b ^ (p - 1) := by
      have hgeom := geom_sum₂_mul b a p
      rw [hba, mul_one] at hgeom
      rw [← hgeom]
      have hterm : ∀ i ∈ range p, b ^ i * a ^ (p - 1 - i) ≤ b ^ (p - 1) := fun i hi ↦ by
        rw [mem_range] at hi
        calc b ^ i * a ^ (p - 1 - i)
            ≤ b ^ i * b ^ (p - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le hab _) (by positivity)
          _ = b ^ (i + (p - 1 - i)) := (pow_add b _ _).symm
          _ = b ^ (p - 1) := by congr 1; omega
      exact (sum_le_sum hterm).trans (by simp [nsmul_eq_mul])
    have hap_ge : a ^ 1 ≤ a ^ p := pow_le_pow_right₀ ha_ge hp
    have hden_ge : a ^ 2 * b ^ (p - 1) ≤ a ^ p * b ^ p := by
      have hbp_split : b ^ p = b ^ (p - 1) * b := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
      rw [hbp_split, sq]
      calc (a * a) * b ^ (p - 1)
          ≤ (a ^ p * b) * b ^ (p - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by simpa only [pow_one] using hap_ge) hab ha_pos.le (by positivity))
              (by positivity)
        _ = a ^ p * (b ^ (p - 1) * b) := by ring
    rw [hsub_eq]
    calc x ^ m * (b ^ p - a ^ p) / (a ^ p * b ^ p)
        ≤ (C * a ^ (1 / 2 : ℝ)) * ((p : ℝ) * b ^ (p - 1)) / (a ^ 2 * b ^ (p - 1)) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul (hC k) hbp_sub (sub_nonneg.mpr hbp) (by positivity))
            (by positivity) hden_ge
      _ = (C * (p : ℝ)) * (a ^ (1 / 2 : ℝ) / a ^ 2) := by
          have hb_ne : b ^ (p - 1) ≠ 0 := pow_ne_zero _ hb_pos.ne'
          field_simp [hb_ne]
      _ = (C * (p : ℝ)) * a ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, show a ^ (2 : ℕ) = a ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos]
          congr 2; norm_num
  have h2 : |x ^ m / b ^ p - y ^ m / b ^ p| ≤
      (C * (m : ℝ)) * a ^ (-(3 / 2 : ℝ)) := by
    have hym : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx_nn hxy m
    have hdiff_np : x ^ m / b ^ p - y ^ m / b ^ p ≤ 0 :=
      sub_nonpos.mpr (div_le_div_of_nonneg_right hym (by positivity))
    rw [abs_of_nonpos hdiff_np, neg_sub, ← sub_div]
    have hym_sub : y ^ m - x ^ m ≤ ((m : ℝ) * y ^ m) * (1 / b) := by
      have hgeom := geom_sum₂_mul y x m
      rw [hy_eq, add_sub_cancel_left] at hgeom
      rw [← hy_eq] at hgeom
      rw [← hgeom]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 1 / b)
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hy_ge : 1 ≤ y := by
          have hH1 : (1 : ℝ) ≤ (harmonic (k + 2) : ℝ) := by
            rw [← Harmonic.genHarmonic_one]
            exact (Harmonic.genHarmonic_one_left 1).symm.trans_le
              (Harmonic.genHarmonic_mono_left (Nat.succ_pos _) 1)
          exact hH1
        have hterm : ∀ i ∈ range m, y ^ i * x ^ (m - 1 - i) ≤ y ^ m := fun i hi ↦ by
          rw [mem_range] at hi
          calc y ^ i * x ^ (m - 1 - i)
              ≤ y ^ i * y ^ (m - 1 - i) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_nn hxy _) (by positivity)
            _ = y ^ (i + (m - 1 - i)) := (pow_add y _ _).symm
            _ ≤ y ^ m := pow_le_pow_right₀ hy_ge (by omega)
        exact (sum_le_sum hterm).trans (by simp [nsmul_eq_mul])
    have hbp_ge : b ^ 1 ≤ b ^ p := pow_le_pow_right₀ (by linarith) hp
    have hb2_le : b ^ 2 ≤ b * b ^ p := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hbp_ge) hb_pos.le
    have hr : (((m : ℝ) * y ^ m) * (1 / b)) / b ^ p = ((m : ℝ) * y ^ m) / (b * b ^ p) := by
      field_simp [hb_pos.ne']
    have hCy : y ^ m ≤ C * b ^ (1 / 2 : ℝ) := by
      have h := hC (k + 1)
      have hb_eq : ((k + 1 : ℕ) : ℝ) + 1 = b := by dsimp only [b]; push_cast; ring
      rwa [hb_eq] at h
    calc (y ^ m - x ^ m) / b ^ p
        ≤ (((m : ℝ) * y ^ m) * (1 / b)) / b ^ p :=
          div_le_div_of_nonneg_right hym_sub (by positivity)
      _ = ((m : ℝ) * y ^ m) / (b * b ^ p) := hr
      _ ≤ ((m : ℝ) * (C * b ^ (1 / 2 : ℝ))) / b ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hCy (Nat.cast_nonneg m)) (by positivity) hb2_le
      _ = (C * (m : ℝ)) * (b ^ (1 / 2 : ℝ) / b ^ 2) := by ring
      _ = (C * (m : ℝ)) * b ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, show b ^ (2 : ℕ) = b ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
          congr 2; norm_num
      _ ≤ (C * (m : ℝ)) * a ^ (-(3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.rpow_neg hb_pos.le, Real.rpow_neg ha_pos.le,
            inv_le_inv₀ (Real.rpow_pos_of_pos hb_pos _) (Real.rpow_pos_of_pos ha_pos _)]
          exact Real.rpow_le_rpow ha_pos.le hab (by norm_num)
  rw [Real.norm_eq_abs]
  have htri : |x ^ m / a ^ p - y ^ m / b ^ p| ≤
      |x ^ m / a ^ p - x ^ m / b ^ p| + |x ^ m / b ^ p - y ^ m / b ^ p| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x ^ m / a ^ p - x ^ m / b ^ p)
      (x ^ m / b ^ p - y ^ m / b ^ p)
  linarith

private lemma hasSum_harmonic_pow_div_pow_sub_succ (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    HasSum
      (fun k : ℕ ↦
        (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p -
          (harmonic (k + 2) : ℝ) ^ m / ((k : ℝ) + 2) ^ p)
      ((harmonic 1 : ℝ) ^ m / (1 : ℝ) ^ p) := by
  let f : ℕ → ℝ := fun k ↦ (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p
  have hf_lim : Tendsto f atTop (𝓝 0) := tendsto_harmonic_pow_div_pow m hp
  have hpart : (fun n : ℕ ↦ ∑ k ∈ range n, (f k - f (k + 1))) = fun n : ℕ ↦ f 0 - f n :=
    funext fun n ↦ sum_range_sub' f n
  have h0 : f 0 = (harmonic 1 : ℝ) ^ m / (1 : ℝ) ^ p := by
    dsimp only [f]; norm_num
  have hcongr : (fun k : ℕ ↦ f k - f (k + 1)) = fun k : ℕ ↦
      (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p -
        (harmonic (k + 2) : ℝ) ^ m / ((k : ℝ) + 2) ^ p := funext fun k ↦ by
    dsimp only [f]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
  have hsum_norm : Summable (fun k : ℕ ↦ ‖f k - f (k + 1)‖) := by
    refine (summable_norm_harmonic_pow_div_pow_sub_succ m hp).congr fun k ↦ ?_
    rw [congrFun hcongr k]
  rw [← hcongr, ← h0, hasSum_iff_tendsto_nat_of_summable_norm hsum_norm, hpart]
  simpa using tendsto_const_nhds (x := f 0).sub hf_lim

private lemma hasSum_harmonic_pow_div_pow_shift_sub (s m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    HasSum
      (fun k : ℕ ↦
        (harmonic (k + s + 1) : ℝ) ^ m / ((k : ℝ) + s + 1) ^ p -
          (harmonic (k + s + 2) : ℝ) ^ m / ((k : ℝ) + s + 2) ^ p)
      ((harmonic (s + 1) : ℝ) ^ m / ((s : ℝ) + 1) ^ p) := by
  let f : ℕ → ℝ := fun k ↦ (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p
  have hf_lim : Tendsto (fun k : ℕ ↦ f (k + s)) atTop (𝓝 0) :=
    (tendsto_harmonic_pow_div_pow m hp).comp (tendsto_add_atTop_nat s)
  have hsum_norm : Summable (fun k : ℕ ↦ ‖f (k + s) - f (k + s + 1)‖) := by
    refine ((summable_norm_harmonic_pow_div_pow_sub_succ m hp).comp_injective
      (add_left_injective s)).congr fun k ↦ ?_
    dsimp only [f, Function.comp_def]
    congr 1
    push_cast
    ring_nf
  have hpart : (fun n : ℕ ↦ ∑ k ∈ range n, (f (k + s) - f (k + s + 1))) =
      fun n : ℕ ↦ f s - f (n + s) := funext fun n ↦ by
    have h := sum_range_sub' (fun k ↦ f (k + s)) n
    simpa [Nat.add_right_comm] using h
  have hcongr : (fun k : ℕ ↦ f (k + s) - f (k + s + 1)) = fun k : ℕ ↦
      (harmonic (k + s + 1) : ℝ) ^ m / ((k : ℝ) + s + 1) ^ p -
        (harmonic (k + s + 2) : ℝ) ^ m / ((k : ℝ) + s + 2) ^ p := funext fun k ↦ by
    dsimp only [f]; push_cast; ring_nf
  have h0 : f s = (harmonic (s + 1) : ℝ) ^ m / ((s : ℝ) + 1) ^ p := rfl
  rw [← hcongr, ← h0, hasSum_iff_tendsto_nat_of_summable_norm hsum_norm, hpart]
  simpa using tendsto_const_nhds (x := f s).sub hf_lim

private lemma hasSum_harmonic_pow_div_pow_sub_three (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    HasSum
      (fun k : ℕ ↦
        (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p -
          (harmonic (k + 4) : ℝ) ^ m / ((k : ℝ) + 4) ^ p)
      ((harmonic 1 : ℝ) ^ m / (1 : ℝ) ^ p + (harmonic 2 : ℝ) ^ m / (2 : ℝ) ^ p +
        (harmonic 3 : ℝ) ^ m / (3 : ℝ) ^ p) := by
  have h0 := hasSum_harmonic_pow_div_pow_shift_sub 0 m hp
  have h1 := hasSum_harmonic_pow_div_pow_shift_sub 1 m hp
  have h2 := hasSum_harmonic_pow_div_pow_shift_sub 2 m hp
  have hall := (h0.add h1).add h2
  simp only [CharP.cast_eq_zero, add_zero] at hall
  have heq : (fun k : ℕ ↦
      (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p -
        (harmonic (k + 4) : ℝ) ^ m / ((k : ℝ) + 4) ^ p) =
    fun k : ℕ ↦
      (harmonic (k + 1) : ℝ) ^ m / ((k : ℝ) + 1) ^ p -
        (harmonic (k + 2) : ℝ) ^ m / ((k : ℝ) + 2) ^ p +
        ((harmonic (k + 1 + 1) : ℝ) ^ m / ((k : ℝ) + (1 : ℕ) + 1) ^ p -
          (harmonic (k + 1 + 2) : ℝ) ^ m / ((k : ℝ) + (1 : ℕ) + 2) ^ p) +
        ((harmonic (k + 2 + 1) : ℝ) ^ m / ((k : ℝ) + (2 : ℕ) + 1) ^ p -
          (harmonic (k + 2 + 2) : ℝ) ^ m / ((k : ℝ) + (2 : ℕ) + 2) ^ p) := funext fun k ↦ by
    have h1 : ((k : ℝ) + (1 : ℕ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    have h2 : ((k : ℝ) + (1 : ℕ) + 2) = (k : ℝ) + 3 := by push_cast; ring
    have h3 : ((k : ℝ) + (2 : ℕ) + 1) = (k : ℝ) + 3 := by push_cast; ring
    have h4 : ((k : ℝ) + (2 : ℕ) + 2) = (k : ℝ) + 4 := by push_cast; ring
    rw [h1, h2, h3, h4]
    ring
  have hval :
      ((harmonic (0 + 1) : ℝ) ^ m / (0 + 1) ^ p +
        (harmonic (1 + 1) : ℝ) ^ m / (((1 : ℕ) : ℝ) + 1) ^ p +
        (harmonic (2 + 1) : ℝ) ^ m / (((2 : ℕ) : ℝ) + 1) ^ p) =
      ((harmonic 1 : ℝ) ^ m / (1 : ℝ) ^ p + (harmonic 2 : ℝ) ^ m / (2 : ℝ) ^ p +
        (harmonic 3 : ℝ) ^ m / (3 : ℝ) ^ p) := by
    norm_num
  rw [heq, ← hval]
  exact hall

private lemma subseriesTerm4_succ_telescope (k : ℕ) :
    subseriesTerm4 (k + 1) =
      11 / 4 * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) - (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2)) -
        131 / 12 * ((harmonic (k + 1 + 1) : ℝ) / ((k : ℝ) + (1 : ℕ) + 1) -
          (harmonic (k + 1 + 2) : ℝ) / ((k : ℝ) + (1 : ℕ) + 2)) +
        11 / 2 * ((harmonic (k + 2 + 1) : ℝ) / ((k : ℝ) + (2 : ℕ) + 1) -
          (harmonic (k + 2 + 2) : ℝ) / ((k : ℝ) + (2 : ℕ) + 2)) := by
  rw [subseriesTerm4_eq]
  have h1 : ((k : ℝ) + (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((k : ℝ) + (1 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h3 : ((k : ℝ) + (2 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h4 : ((k : ℝ) + (2 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- Summability of the shifted fourth subseries $k \mapsto \mathcal{S}_4(k + 1)$. -/
theorem summable_subseriesTerm4 : Summable (fun k : ℕ ↦ subseriesTerm4 (k + 1)) := by
  have h0 := (hasSum_harmonic_pow_div_pow_shift_sub 0 1 le_rfl).summable.mul_left (11 / 4)
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 1 le_rfl).summable.mul_left (131 / 12)
  have h2 := (hasSum_harmonic_pow_div_pow_shift_sub 2 1 le_rfl).summable.mul_left (11 / 2)
  have hall := (h0.sub h1).add h2
  simp only [CharP.cast_eq_zero, add_zero, pow_one] at hall
  rw [funext subseriesTerm4_succ_telescope]
  exact hall

/-- Telescoping evaluation $\mathcal{S}_4 = -\frac{299}{144}$. -/
theorem tsum_subseriesTerm4 : (∑' k : ℕ, subseriesTerm4 (k + 1)) = -299 / 144 := by
  have h0 := (hasSum_harmonic_pow_div_pow_shift_sub 0 1 le_rfl).mul_left (11 / 4)
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 1 le_rfl).mul_left (131 / 12)
  have h2 := (hasSum_harmonic_pow_div_pow_shift_sub 2 1 le_rfl).mul_left (11 / 2)
  have hall := (h0.sub h1).add h2
  simp only [CharP.cast_eq_zero, add_zero, pow_one] at hall
  rw [funext subseriesTerm4_succ_telescope, hall.tsum_eq]
  norm_num [harmonic_succ]

private lemma subseriesTerm5_succ_telescope (k : ℕ) :
    subseriesTerm5 (k + 1) =
      73 / 24 * ((harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) -
          (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2)) -
        191 / 24 * ((harmonic (k + 1 + 1) : ℝ) ^ 2 / ((k : ℝ) + (1 : ℕ) + 1) -
          (harmonic (k + 1 + 2) : ℝ) ^ 2 / ((k : ℝ) + (1 : ℕ) + 2)) +
        25 / 6 * ((harmonic (k + 2 + 1) : ℝ) ^ 2 / ((k : ℝ) + (2 : ℕ) + 1) -
          (harmonic (k + 2 + 2) : ℝ) ^ 2 / ((k : ℝ) + (2 : ℕ) + 2)) := by
  rw [subseriesTerm5_eq]
  have h1 : ((k : ℝ) + (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((k : ℝ) + (1 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h3 : ((k : ℝ) + (2 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h4 : ((k : ℝ) + (2 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- Summability of the shifted fifth subseries $k \mapsto \mathcal{S}_5(k + 1)$. -/
theorem summable_subseriesTerm5 : Summable (fun k : ℕ ↦ subseriesTerm5 (k + 1)) := by
  have h0 := (hasSum_harmonic_pow_div_pow_shift_sub 0 2 le_rfl).summable.mul_left (73 / 24)
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 2 le_rfl).summable.mul_left (191 / 24)
  have h2 := (hasSum_harmonic_pow_div_pow_shift_sub 2 2 le_rfl).summable.mul_left (25 / 6)
  have hall := (h0.sub h1).add h2
  simp only [CharP.cast_eq_zero, add_zero, pow_one] at hall
  rw [funext subseriesTerm5_succ_telescope]
  exact hall

/-- Telescoping evaluation $\mathcal{S}_5 = -\frac{6445}{5184}$. -/
theorem tsum_subseriesTerm5 : (∑' k : ℕ, subseriesTerm5 (k + 1)) = -6445 / 5184 := by
  have h0 := (hasSum_harmonic_pow_div_pow_shift_sub 0 2 le_rfl).mul_left (73 / 24)
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 2 le_rfl).mul_left (191 / 24)
  have h2 := (hasSum_harmonic_pow_div_pow_shift_sub 2 2 le_rfl).mul_left (25 / 6)
  have hall := (h0.sub h1).add h2
  simp only [CharP.cast_eq_zero, add_zero, pow_one] at hall
  rw [funext subseriesTerm5_succ_telescope, hall.tsum_eq]
  norm_num [harmonic_succ]

private lemma subseriesTerm6_succ_telescope (k : ℕ) :
    subseriesTerm6 (k + 1) =
      1 / 3 * ((harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) -
          (harmonic (k + 4) : ℝ) ^ 3 / ((k : ℝ) + 4)) -
        ((harmonic (k + 1 + 1) : ℝ) ^ 3 / ((k : ℝ) + (1 : ℕ) + 1) -
          (harmonic (k + 1 + 2) : ℝ) ^ 3 / ((k : ℝ) + (1 : ℕ) + 2)) := by
  rw [subseriesTerm6_eq]
  have h1 : ((k : ℝ) + (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((k : ℝ) + (1 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [h1, h2]
  push_cast
  ring

/-- Summability of the shifted sixth subseries $k \mapsto \mathcal{S}_6(k + 1)$. -/
theorem summable_subseriesTerm6 : Summable (fun k : ℕ ↦ subseriesTerm6 (k + 1)) := by
  have h0 := (hasSum_harmonic_pow_div_pow_sub_three 3 le_rfl).summable.mul_left (1 / 3)
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 3 le_rfl).summable
  have hall := h0.sub h1
  simp only [pow_one] at hall
  rw [funext subseriesTerm6_succ_telescope]
  exact hall

/-- Telescoping evaluation $\mathcal{S}_6 = -\frac{26}{243}$. -/
theorem tsum_subseriesTerm6 : (∑' k : ℕ, subseriesTerm6 (k + 1)) = -26 / 243 := by
  have h0 := (hasSum_harmonic_pow_div_pow_sub_three 3 le_rfl).mul_left (1 / 3)
  have h1 := hasSum_harmonic_pow_div_pow_shift_sub 1 3 le_rfl
  have hall := h0.sub h1
  simp only [pow_one] at hall
  rw [funext subseriesTerm6_succ_telescope, hall.tsum_eq]
  norm_num [harmonic_succ]

private lemma subseriesTerm7_succ_telescope (k : ℕ) :
    subseriesTerm7 (k + 1) =
      1 / 3 * ((harmonic (k + 1) : ℝ) ^ 4 / ((k : ℝ) + 1) -
          (harmonic (k + 4) : ℝ) ^ 4 / ((k : ℝ) + 4)) -
        ((harmonic (k + 1 + 1) : ℝ) ^ 4 / ((k : ℝ) + (1 : ℕ) + 1) -
          (harmonic (k + 1 + 2) : ℝ) ^ 4 / ((k : ℝ) + (1 : ℕ) + 2)) := by
  rw [subseriesTerm7_eq]
  have h1 : ((k : ℝ) + (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((k : ℝ) + (1 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [h1, h2]
  push_cast
  ring

/-- Summability of the shifted seventh subseries $k \mapsto \mathcal{S}_7(k + 1)$. -/
theorem summable_subseriesTerm7 : Summable (fun k : ℕ ↦ subseriesTerm7 (k + 1)) := by
  have h0 := (hasSum_harmonic_pow_div_pow_sub_three 4 le_rfl).summable.mul_left (1 / 3)
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 4 le_rfl).summable
  have hall := h0.sub h1
  simp only [pow_one] at hall
  rw [funext subseriesTerm7_succ_telescope]
  exact hall

/-- Telescoping evaluation $\mathcal{S}_7 = -\frac{577}{5832}$. -/
theorem tsum_subseriesTerm7 : (∑' k : ℕ, subseriesTerm7 (k + 1)) = -577 / 5832 := by
  have h0 := (hasSum_harmonic_pow_div_pow_sub_three 4 le_rfl).mul_left (1 / 3)
  have h1 := hasSum_harmonic_pow_div_pow_shift_sub 1 4 le_rfl
  have hall := h0.sub h1
  simp only [pow_one] at hall
  rw [funext subseriesTerm7_succ_telescope, hall.tsum_eq]
  norm_num [harmonic_succ]

/-! ### Lemma `ReIndexEulerSummLemma`: $\mathcal{S}_8, \mathcal{S}_9, \mathcal{S}_{10},
$\mathcal{S}_{11}$ -/

private lemma summable_harmonic_add_one_div_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) ^ p) := by
  refine ((Harmonic.summable_linearEulerSum (n := 1) (m := p) le_rfl hp).congr fun k ↦ ?_)
  rw [Nat.cast_one, Harmonic.genHarmonic_one]

private lemma summable_harmonic_add_div_pow {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) :
    Summable (fun k : ℕ ↦ (harmonic (k + m) : ℝ) / ((k : ℝ) + m) ^ p) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ((summable_harmonic_add_one_div_pow hp).comp_injective
    (add_left_injective m')).congr fun k ↦ ?_
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma tsum_harmonic_add_two_div_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ p) =
      Harmonic.linearEulerSum 1 p - 1 := by
  have hs := (summable_harmonic_add_one_div_pow hp).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  have h0 : (harmonic (0 + 1) : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ p = 1 := by simp
  have hcongr : (∑' k : ℕ, (harmonic ((k + 1) + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ p) =
      ∑' k : ℕ, (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ p := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [h0, hcongr, Harmonic.tsum_harmonic_div_pow hp, ← Harmonic.linearEulerSum_one_eq hp] at hs
  linarith

private lemma tsum_harmonic_add_three_div_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ p) =
      Harmonic.linearEulerSum 1 p - 1 - (3 / 2 : ℝ) / (2 : ℝ) ^ p := by
  have hs := (summable_harmonic_add_div_pow (m := 2) (by omega) hp).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [Nat.cast_ofNat] at hs
  have h0 : (harmonic (0 + 2) : ℝ) / (((0 : ℕ) : ℝ) + 2) ^ p = (3 / 2 : ℝ) / (2 : ℝ) ^ p := by
    norm_num [harmonic_succ]
  have hcongr : (∑' k : ℕ, (harmonic ((k + 1) + 2) : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) ^ p) =
      ∑' k : ℕ, (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ p := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [h0, hcongr, tsum_harmonic_add_two_div_pow hp] at hs
  linarith

private lemma tsum_harmonic_add_four_div_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, (harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ p) =
      Harmonic.linearEulerSum 1 p - 1 - (3 / 2 : ℝ) / (2 : ℝ) ^ p -
        (11 / 6 : ℝ) / (3 : ℝ) ^ p := by
  have hs := (summable_harmonic_add_div_pow (m := 3) (by omega) hp).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [Nat.cast_ofNat] at hs
  have h0 : (harmonic (0 + 3) : ℝ) / (((0 : ℕ) : ℝ) + 3) ^ p = (11 / 6 : ℝ) / (3 : ℝ) ^ p := by
    norm_num [harmonic_succ]
  have hcongr : (∑' k : ℕ, (harmonic ((k + 1) + 3) : ℝ) / (((k + 1 : ℕ) : ℝ) + 3) ^ p) =
      ∑' k : ℕ, (harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ p := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [h0, hcongr, tsum_harmonic_add_three_div_pow hp] at hs
  linarith

private lemma linearEulerSum_one_four_eq :
    Harmonic.linearEulerSum 1 4 =
      3 * (riemannZeta 5).re - (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := Harmonic.linearEulerSum_one_eq (n := 4) (by omega)
  have hIcc : Icc (1 : ℕ) (4 - 2) = {1, 2} := by decide
  rw [hIcc, sum_insert (by decide), sum_singleton] at h
  norm_num [Nat.cast_ofNat] at h
  linarith

/-- Summability of the shifted eighth subseries $k \mapsto \mathcal{S}_8(k + 1)$. -/
theorem summable_subseriesTerm8 : Summable (fun k : ℕ ↦ subseriesTerm8 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm8 (k + 1)) = fun k : ℕ ↦
      9 / 2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2) -
        29 / 3 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 2) +
        91 / 18 * ((harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ 2) := funext fun k ↦ by
    rw [subseriesTerm8_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  exact (((summable_harmonic_add_div_pow (m := 2) (by omega) le_rfl).mul_left (9 / 2)).sub
    ((summable_harmonic_add_div_pow (m := 3) (by omega) le_rfl).mul_left (29 / 3))).add
    ((summable_harmonic_add_div_pow (m := 4) (by omega) le_rfl).mul_left (91 / 18))

/-- Evaluation $\mathcal{S}_8 = \frac{3151}{3888} - \frac{2}{9}\mathrm{Re}\,\zeta(3)$. -/
theorem tsum_subseriesTerm8 :
    (∑' k : ℕ, subseriesTerm8 (k + 1)) = 3151 / 3888 - 2 / 9 * (riemannZeta 3).re := by
  have h2 := (summable_harmonic_add_div_pow (m := 2) (by omega) le_rfl).mul_left (9 / 2)
  have h3 := (summable_harmonic_add_div_pow (m := 3) (by omega) le_rfl).mul_left (29 / 3)
  have h4 := (summable_harmonic_add_div_pow (m := 4) (by omega) le_rfl).mul_left (91 / 18)
  simp only [Nat.cast_ofNat] at h2 h3 h4
  have heq : (fun k : ℕ ↦ subseriesTerm8 (k + 1)) = fun k : ℕ ↦
      9 / 2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2) -
        29 / 3 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 2) +
        91 / 18 * ((harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ 2) := funext fun k ↦ by
    rw [subseriesTerm8_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq, (h2.sub h3).tsum_add h4, h2.tsum_sub h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_harmonic_add_two_div_pow le_rfl, tsum_harmonic_add_three_div_pow le_rfl,
    tsum_harmonic_add_four_div_pow le_rfl, Harmonic.linearEulerSum_one_two]
  norm_num
  ring

/-- Summability of the shifted ninth subseries $k \mapsto \mathcal{S}_9(k + 1)$. -/
theorem summable_subseriesTerm9 : Summable (fun k : ℕ ↦ subseriesTerm9 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm9 (k + 1)) = fun k : ℕ ↦
      (-2) * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 3) +
        13 / 2 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3) -
        4 * ((harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ 3) := funext fun k ↦ by
    rw [subseriesTerm9_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  exact (((summable_harmonic_add_div_pow (m := 2) (by omega) (by decide)).mul_left (-2)).add
    ((summable_harmonic_add_div_pow (m := 3) (by omega) (by decide)).mul_left (13 / 2))).sub
    ((summable_harmonic_add_div_pow (m := 4) (by omega) (by decide)).mul_left 4)

/-- Evaluation $\mathcal{S}_9 = -\frac{1807}{2592} + \frac{5}{8}\mathrm{Re}\,\zeta(4)$. -/
theorem tsum_subseriesTerm9 :
    (∑' k : ℕ, subseriesTerm9 (k + 1)) = -1807 / 2592 + 5 / 8 * (riemannZeta 4).re := by
  have h2 := (summable_harmonic_add_div_pow (m := 2) (p := 3) (by omega) (by decide)).mul_left (-2)
  have h3 :=
    (summable_harmonic_add_div_pow (m := 3) (p := 3) (by omega) (by decide)).mul_left (13 / 2)
  have h4 := (summable_harmonic_add_div_pow (m := 4) (p := 3) (by omega) (by decide)).mul_left 4
  simp only [Nat.cast_ofNat] at h2 h3 h4
  have heq : (fun k : ℕ ↦ subseriesTerm9 (k + 1)) = fun k : ℕ ↦
      (-2) * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 3) +
        13 / 2 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3) -
        4 * ((harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ 3) := funext fun k ↦ by
    rw [subseriesTerm9_def]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq, (h2.add h3).tsum_sub h4, h2.tsum_add h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_harmonic_add_two_div_pow (by decide), tsum_harmonic_add_three_div_pow (by decide),
    tsum_harmonic_add_four_div_pow (by decide), Harmonic.linearEulerSum_one_three]
  norm_num
  ring

/-- Summability of the shifted tenth subseries $k \mapsto \mathcal{S}_{10}(k + 1)$. -/
theorem summable_subseriesTerm10 : Summable (fun k : ℕ ↦ subseriesTerm10 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm10 (k + 1)) = fun k : ℕ ↦
      (harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ 4 := funext fun k ↦ by
    rw [subseriesTerm10_def]; push_cast; ring_nf
  rw [heq]
  exact summable_harmonic_add_div_pow (m := 4) (by omega) (by decide)

/-- Evaluation $\mathcal{S}_{10} = \sum_{k=1}^\infty \frac{H_{k+3}}{(k+3)^4} =
-\frac{8681}{7776} - \mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) + 3\,\mathrm{Re}\,\zeta(5)$. -/
theorem tsum_subseriesTerm10 :
    (∑' k : ℕ, subseriesTerm10 (k + 1)) =
      -8681 / 7776 - (riemannZeta 2).re * (riemannZeta 3).re + 3 * (riemannZeta 5).re := by
  have heq : (fun k : ℕ ↦ subseriesTerm10 (k + 1)) = fun k : ℕ ↦
      (harmonic (k + 4) : ℝ) / ((k : ℝ) + 4) ^ 4 := funext fun k ↦ by
    rw [subseriesTerm10_def]; push_cast; ring_nf
  rw [heq, tsum_harmonic_add_four_div_pow (by decide), linearEulerSum_one_four_eq]
  norm_num
  ring

private lemma summable_harmonic_add_sq_div_sq {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ (harmonic (k + m) : ℝ) ^ 2 / ((k : ℝ) + m) ^ 2) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : Summable (fun k : ℕ ↦ ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)) ^ 2) := by
    refine ((Harmonic.summable_quadraticEulerSum (p := 1) (q := 2) le_rfl le_rfl).congr
      fun k ↦ ?_)
    rw [Nat.cast_one, Harmonic.genHarmonic_one, div_pow]
  refine (h1.comp_injective (add_left_injective m')).congr fun k ↦ ?_
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, div_pow]
  ring_nf

private lemma tsum_harmonic_add_two_sq_div_sq :
    (∑' k : ℕ, (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2) =
      17 / 4 * (riemannZeta 4).re - 1 := by
  have h1 : Summable (fun k : ℕ ↦ ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)) ^ 2) := by
    refine ((Harmonic.summable_quadraticEulerSum (p := 1) (q := 2) le_rfl le_rfl).congr
      fun k ↦ ?_)
    rw [Nat.cast_one, Harmonic.genHarmonic_one, div_pow]
  have hs := h1.sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  have h0 : ((harmonic (0 + 1) : ℝ) / (((0 : ℕ) : ℝ) + 1)) ^ 2 = 1 := by simp
  have hcongr : (∑' k : ℕ, ((harmonic ((k + 1) + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2) =
      ∑' k : ℕ, (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2 := by
    refine tsum_congr fun k ↦ ?_; rw [div_pow]; push_cast; ring_nf
  rw [h0, hcongr, Harmonic.tsum_harmonic_div_sq] at hs
  linarith

private lemma tsum_harmonic_add_three_sq_div_sq :
    (∑' k : ℕ, (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2) =
      17 / 4 * (riemannZeta 4).re - 1 - 9 / 16 := by
  have hs := (summable_harmonic_add_sq_div_sq (m := 2) (by omega)).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [Nat.cast_ofNat] at hs
  have h0 : (harmonic (0 + 2) : ℝ) ^ 2 / (((0 : ℕ) : ℝ) + 2) ^ 2 = 9 / 16 := by
    norm_num [harmonic_succ]
  have hcongr : (∑' k : ℕ, (harmonic ((k + 1) + 2) : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + 2) ^ 2) =
      ∑' k : ℕ, (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2 := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [h0, hcongr, tsum_harmonic_add_two_sq_div_sq] at hs
  linarith

private lemma tsum_harmonic_add_four_sq_div_sq :
    (∑' k : ℕ, (harmonic (k + 4) : ℝ) ^ 2 / ((k : ℝ) + 4) ^ 2) =
      17 / 4 * (riemannZeta 4).re - 1 - 9 / 16 - 121 / 324 := by
  have hs := (summable_harmonic_add_sq_div_sq (m := 3) (by omega)).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [Nat.cast_ofNat] at hs
  have h0 : (harmonic (0 + 3) : ℝ) ^ 2 / (((0 : ℕ) : ℝ) + 3) ^ 2 = 121 / 324 := by
    norm_num [harmonic_succ]
  have hcongr : (∑' k : ℕ, (harmonic ((k + 1) + 3) : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + 3) ^ 2) =
      ∑' k : ℕ, (harmonic (k + 4) : ℝ) ^ 2 / ((k : ℝ) + 4) ^ 2 := by
    refine tsum_congr fun k ↦ ?_; push_cast; ring_nf
  rw [h0, hcongr, tsum_harmonic_add_three_sq_div_sq] at hs
  linarith

/-- Summability of the shifted eleventh subseries $k \mapsto \mathcal{S}_{11}(k + 1)$. -/
theorem summable_subseriesTerm11 : Summable (fun k : ℕ ↦ subseriesTerm11 (k + 1)) := by
  have heq : (fun k : ℕ ↦ subseriesTerm11 (k + 1)) = fun k : ℕ ↦
      9 * ((harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2) -
        15 * ((harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2) +
        7 * ((harmonic (k + 4) : ℝ) ^ 2 / ((k : ℝ) + 4) ^ 2) := funext fun k ↦ by
    rw [subseriesTerm11_def]; push_cast; ring
  rw [heq]
  exact (((summable_harmonic_add_sq_div_sq (m := 2) (by omega)).mul_left 9).sub
    ((summable_harmonic_add_sq_div_sq (m := 3) (by omega)).mul_left 15)).add
    ((summable_harmonic_add_sq_div_sq (m := 4) (by omega)).mul_left 7)

/-- Evaluation $\mathcal{S}_{11} = \frac{287}{324} + \frac{17}{4}\mathrm{Re}\,\zeta(4)$. -/
theorem tsum_subseriesTerm11 :
    (∑' k : ℕ, subseriesTerm11 (k + 1)) = 287 / 324 + 17 / 4 * (riemannZeta 4).re := by
  have h2 := (summable_harmonic_add_sq_div_sq (m := 2) (by omega)).mul_left 9
  have h3 := (summable_harmonic_add_sq_div_sq (m := 3) (by omega)).mul_left 15
  have h4 := (summable_harmonic_add_sq_div_sq (m := 4) (by omega)).mul_left 7
  simp only [Nat.cast_ofNat] at h2 h3 h4
  have heq : (fun k : ℕ ↦ subseriesTerm11 (k + 1)) = fun k : ℕ ↦
      9 * ((harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2) -
        15 * ((harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2) +
        7 * ((harmonic (k + 4) : ℝ) ^ 2 / ((k : ℝ) + 4) ^ 2) := funext fun k ↦ by
    rw [subseriesTerm11_def]; push_cast; ring
  rw [heq, (h2.sub h3).tsum_add h4, h2.tsum_sub h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_harmonic_add_two_sq_div_sq, tsum_harmonic_add_three_sq_div_sq,
    tsum_harmonic_add_four_sq_div_sq]
  ring

/-! ### Lemma `PowerEulerSumLemma`: $\mathcal{S}_{12}, \mathcal{S}_{13}$ -/

private lemma subseriesTerm12_succ_telescope (k : ℕ) :
    subseriesTerm12 (k + 1) =
      (harmonic (k + 2 + 1) : ℝ) ^ 2 / ((k : ℝ) + (2 : ℕ) + 1) ^ 3 -
        (harmonic (k + 2 + 2) : ℝ) ^ 2 / ((k : ℝ) + (2 : ℕ) + 2) ^ 3 := by
  rw [subseriesTerm12_def]
  have h1' : ((k : ℝ) + (2 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h2' : ((k : ℝ) + (2 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
  rw [h1', h2']

/-- Summability of the shifted twelfth subseries $k \mapsto \mathcal{S}_{12}(k + 1)$. -/
theorem summable_subseriesTerm12 : Summable (fun k : ℕ ↦ subseriesTerm12 (k + 1)) := by
  rw [funext subseriesTerm12_succ_telescope]
  exact (hasSum_harmonic_pow_div_pow_shift_sub 2 2 (p := 3) (by decide)).summable

/-- Telescoping evaluation $\mathcal{S}_{12} = \frac{121}{972}$. -/
theorem tsum_subseriesTerm12 : (∑' k : ℕ, subseriesTerm12 (k + 1)) = 121 / 972 := by
  have h1 := hasSum_harmonic_pow_div_pow_shift_sub 2 2 (p := 3) (by decide)
  rw [funext subseriesTerm12_succ_telescope, h1.tsum_eq]
  norm_num [harmonic_succ]

private lemma subseriesTerm13_succ_telescope (k : ℕ) :
    subseriesTerm13 (k + 1) =
      1 / 2 * ((harmonic (k + 1 + 1) : ℝ) ^ 3 / ((k : ℝ) + (1 : ℕ) + 1) ^ 2 -
          (harmonic (k + 1 + 2) : ℝ) ^ 3 / ((k : ℝ) + (1 : ℕ) + 2) ^ 2) -
        1 / 2 * ((harmonic (k + 2 + 1) : ℝ) ^ 3 / ((k : ℝ) + (2 : ℕ) + 1) ^ 2 -
          (harmonic (k + 2 + 2) : ℝ) ^ 3 / ((k : ℝ) + (2 : ℕ) + 2) ^ 2) := by
  rw [subseriesTerm13_eq]
  have h1' : ((k : ℝ) + (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2' : ((k : ℝ) + (1 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h3' : ((k : ℝ) + (2 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have h4' : ((k : ℝ) + (2 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
  rw [h1', h2', h3', h4']

/-- Summability of the shifted thirteenth subseries $k \mapsto \mathcal{S}_{13}(k + 1)$. -/
theorem summable_subseriesTerm13 : Summable (fun k : ℕ ↦ subseriesTerm13 (k + 1)) := by
  have h1 :=
    (hasSum_harmonic_pow_div_pow_shift_sub 1 3 (p := 2) (by decide)).summable.mul_left (1 / 2)
  have h2 :=
    (hasSum_harmonic_pow_div_pow_shift_sub 2 3 (p := 2) (by decide)).summable.mul_left (1 / 2)
  rw [funext subseriesTerm13_succ_telescope]
  exact h1.sub h2

/-- Telescoping evaluation $\mathcal{S}_{13} = \frac{1237}{15552}$. -/
theorem tsum_subseriesTerm13 : (∑' k : ℕ, subseriesTerm13 (k + 1)) = 1237 / 15552 := by
  have h1 := (hasSum_harmonic_pow_div_pow_shift_sub 1 3 (p := 2) (by decide)).mul_left (1 / 2)
  have h2 := (hasSum_harmonic_pow_div_pow_shift_sub 2 3 (p := 2) (by decide)).mul_left (1 / 2)
  have hall := h1.sub h2
  rw [funext subseriesTerm13_succ_telescope, hall.tsum_eq]
  norm_num [harmonic_succ]

/-! ### Equation `Consecutive3`: Three-Factor Consecutive Harmonic Product Series -/

private lemma hasSum_one_div_nat_add_two_sub_three {p : ℕ} (hp : 1 ≤ p) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ p - 1 / ((k : ℝ) + 3) ^ p) (1 / (2 : ℝ) ^ p) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) ^ p
  have hf_nn : ∀ k : ℕ, 0 ≤ f k - f (k + 1) := fun k ↦ by
    dsimp only [f]
    refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    have hb : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ (-(p : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (Nat.cast_pos.mpr hp)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hb.congr fun k ↦ ?_
    dsimp only [f]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  have hpart : (fun n : ℕ ↦ ∑ k ∈ range n, (f k - f (k + 1))) = fun n : ℕ ↦ f 0 - f n :=
    funext fun n ↦ sum_range_sub' f n
  have hcongr : (fun k : ℕ ↦ f k - f (k + 1)) = fun k : ℕ ↦
      1 / ((k : ℝ) + 2) ^ p - 1 / ((k : ℝ) + 3) ^ p := funext fun k ↦ by
    dsimp only [f]; push_cast; ring_nf
  have h0 : f 0 = 1 / (2 : ℝ) ^ p := by dsimp only [f]; norm_num
  rw [← hcongr, ← h0, hasSum_iff_tendsto_nat_of_nonneg (by simpa [hcongr] using hf_nn), hpart]
  simpa using tendsto_const_nhds (x := f 0).sub hf_lim

private lemma hasSum_threeConsecHarmonicTerm_succ :
    HasSum (fun k : ℕ ↦ threeConsecHarmonicTerm (k + 1))
      (-(1 / 2) * (riemannZeta 2).re + 5 / 4 * (riemannZeta 3).re +
        5 / 8 * (riemannZeta 4).re) := by
  have hs1 := (hasSum_one_div_nat_add_two_sub_three (p := 2) (by decide)).mul_left (3 / 4)
  have hs2 : HasSum (fun k : ℕ ↦ -(1 / 2) * (1 / ((k : ℝ) + 3) ^ 2))
      (-(1 / 2) * ((riemannZeta 2).re - 1 - 1 / 4)) := by
    have h := ((summable_one_div_nat_add_pow (m := 3) (by omega) le_rfl).hasSum).mul_left (-(1 / 2))
    simp only [Nat.cast_ofNat] at h
    rw [tsum_one_div_nat_add_three_pow le_rfl] at h
    norm_num at h ⊢
    exact h
  have hs3 := (hasSum_one_div_nat_add_two_sub_three (p := 3) (by decide)).mul_left (-(1 / 2))
  have hs4 : HasSum (fun k : ℕ ↦ 1 / 4 * (1 / ((k : ℝ) + 3) ^ 3))
      (1 / 4 * ((riemannZeta 3).re - 1 - 1 / 8)) := by
    have h :=
      ((summable_one_div_nat_add_pow (m := 3) (p := 3) (by omega) (by decide)).hasSum).mul_left
        (1 / 4)
    simp only [Nat.cast_ofNat] at h
    rw [tsum_one_div_nat_add_three_pow (by decide)] at h
    norm_num at h ⊢
    exact h
  have hs5 := (hasSum_harmonic_pow_div_pow_shift_sub 0 1 le_rfl).mul_left (3 / 4)
  have hs6 := (hasSum_harmonic_pow_div_pow_shift_sub 1 1 le_rfl).mul_left (5 / 4)
  have hs7 := (hasSum_harmonic_pow_div_pow_shift_sub 0 2 le_rfl).mul_left (5 / 4)
  have hs8 := (hasSum_harmonic_pow_div_pow_shift_sub 1 2 le_rfl).mul_left (5 / 4)
  have hs9 := (hasSum_harmonic_pow_div_pow_shift_sub 0 3 le_rfl).mul_left (1 / 2)
  have hs10 := (hasSum_harmonic_pow_div_pow_shift_sub 1 3 le_rfl).mul_left (1 / 2)
  have hs11 := (hasSum_harmonic_pow_div_pow_shift_sub 1 1 (p := 2) (by decide)).mul_left 2
  have hs12 : HasSum (fun k : ℕ ↦ 1 / 2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2))
      (1 / 2 * (2 * (riemannZeta 3).re - 1)) := by
    have h := ((summable_harmonic_add_div_pow (m := 2) (by omega) le_rfl).hasSum).mul_left (1 / 2)
    simp only [Nat.cast_ofNat] at h
    rw [tsum_harmonic_add_two_div_pow le_rfl, Harmonic.linearEulerSum_one_two] at h
    exact h
  have hs13 : HasSum (fun k : ℕ ↦ 1 / 2 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3))
      (1 / 2 * (5 / 4 * (riemannZeta 4).re - 1 - 3 / 16)) := by
    have h :=
      ((summable_harmonic_add_div_pow (m := 3) (p := 3) (by omega) (by decide)).hasSum).mul_left
        (1 / 2)
    simp only [Nat.cast_ofNat] at h
    rw [tsum_harmonic_add_three_div_pow (by decide), Harmonic.linearEulerSum_one_three] at h
    norm_num at h ⊢
    exact h
  have hs14 := hasSum_harmonic_pow_div_pow_shift_sub 1 2 (p := 2) (by decide)
  have hall :=
    (((((((hs1.add hs2).add (hs3.add hs4)).add (hs5.sub hs6)).add (hs7.sub hs8)).add
      (hs9.sub hs10)).add (hs11.add hs12)).add hs13).add hs14
  simp only [CharP.cast_eq_zero, add_zero, pow_one] at hall
  have heq : (fun k : ℕ ↦ threeConsecHarmonicTerm (k + 1)) = fun k : ℕ ↦
      3 / 4 * (1 / ((k : ℝ) + 2) ^ 2 - 1 / ((k : ℝ) + 3) ^ 2) +
        -(1 / 2) * (1 / ((k : ℝ) + 3) ^ 2) +
        (-(1 / 2) * (1 / ((k : ℝ) + 2) ^ 3 - 1 / ((k : ℝ) + 3) ^ 3) +
          1 / 4 * (1 / ((k : ℝ) + 3) ^ 3)) +
        (3 / 4 * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) - (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2)) -
          5 / 4 * ((harmonic (k + 1 + 1) : ℝ) / ((k : ℝ) + (1 : ℕ) + 1) -
            (harmonic (k + 1 + 2) : ℝ) / ((k : ℝ) + (1 : ℕ) + 2))) +
        (5 / 4 * ((harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2)) -
          5 / 4 * ((harmonic (k + 1 + 1) : ℝ) ^ 2 / ((k : ℝ) + (1 : ℕ) + 1) -
            (harmonic (k + 1 + 2) : ℝ) ^ 2 / ((k : ℝ) + (1 : ℕ) + 2))) +
        (1 / 2 * ((harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2)) -
          1 / 2 * ((harmonic (k + 1 + 1) : ℝ) ^ 3 / ((k : ℝ) + (1 : ℕ) + 1) -
            (harmonic (k + 1 + 2) : ℝ) ^ 3 / ((k : ℝ) + (1 : ℕ) + 2))) +
        (2 * ((harmonic (k + 1 + 1) : ℝ) / ((k : ℝ) + (1 : ℕ) + 1) ^ 2 -
            (harmonic (k + 1 + 2) : ℝ) / ((k : ℝ) + (1 : ℕ) + 2) ^ 2) +
          1 / 2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2)) +
        1 / 2 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3) +
        ((harmonic (k + 1 + 1) : ℝ) ^ 2 / ((k : ℝ) + (1 : ℕ) + 1) ^ 2 -
          (harmonic (k + 1 + 2) : ℝ) ^ 2 / ((k : ℝ) + (1 : ℕ) + 2) ^ 2) := funext fun k ↦ by
    rw [threeConsecHarmonicTerm_succ_eq]
    have h1' : ((k : ℝ) + (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h2' : ((k : ℝ) + (1 : ℕ) + 2) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [h1', h2']
    push_cast
    ring
  have hval :
      (3 / 4 * (1 / (2 : ℝ) ^ 2) + -(1 / 2) * ((riemannZeta 2).re - 1 - 1 / 4) +
        (-(1 / 2) * (1 / (2 : ℝ) ^ 3) + 1 / 4 * ((riemannZeta 3).re - 1 - 1 / 8)) +
        (3 / 4 * ((harmonic (0 + 1) : ℝ) / (0 + 1)) -
          5 / 4 * ((harmonic (1 + 1) : ℝ) / (((1 : ℕ) : ℝ) + 1))) +
        (5 / 4 * ((harmonic (0 + 1) : ℝ) ^ 2 / (0 + 1)) -
          5 / 4 * ((harmonic (1 + 1) : ℝ) ^ 2 / (((1 : ℕ) : ℝ) + 1))) +
        (1 / 2 * ((harmonic (0 + 1) : ℝ) ^ 3 / (0 + 1)) -
          1 / 2 * ((harmonic (1 + 1) : ℝ) ^ 3 / (((1 : ℕ) : ℝ) + 1))) +
        (2 * ((harmonic (1 + 1) : ℝ) / (((1 : ℕ) : ℝ) + 1) ^ 2) +
          1 / 2 * (2 * (riemannZeta 3).re - 1)) +
        1 / 2 * (5 / 4 * (riemannZeta 4).re - 1 - 3 / 16) +
        (harmonic (1 + 1) : ℝ) ^ 2 / (((1 : ℕ) : ℝ) + 1) ^ 2) =
      -(1 / 2) * (riemannZeta 2).re + 5 / 4 * (riemannZeta 3).re +
        5 / 8 * (riemannZeta 4).re := by
    norm_num [harmonic_succ]
    ring
  rw [heq, ← hval]
  exact hall

/-- Summability of the shifted three-factor consecutive harmonic product series
$k \mapsto \frac{H_{k+1} H_{k+2} H_{k+3}}{(k+1)(k+2)(k+3)}$. -/
theorem summable_threeConsecHarmonicTerm_succ :
    Summable (fun k : ℕ ↦ threeConsecHarmonicTerm (k + 1)) :=
  hasSum_threeConsecHarmonicTerm_succ.summable

/-- Summability of the three-factor consecutive harmonic product series over $\mathbb{N}$. -/
theorem summable_threeConsecHarmonicTerm : Summable threeConsecHarmonicTerm :=
  (summable_nat_add_iff 1).mp summable_threeConsecHarmonicTerm_succ

/-- Closed-form evaluation of the three-factor consecutive harmonic product series:
$\sum_{k=1}^\infty \frac{H_k H_{k+1} H_{k+2}}{k(k+1)(k+2)} =
-\frac{1}{2}\mathrm{Re}\,\zeta(2) + \frac{5}{4}\mathrm{Re}\,\zeta(3) +
\frac{5}{8}\mathrm{Re}\,\zeta(4)$. -/
theorem tsum_threeConsecHarmonicTerm_succ :
    (∑' k : ℕ, threeConsecHarmonicTerm (k + 1)) =
      -(1 / 2) * (riemannZeta 2).re + 5 / 4 * (riemannZeta 3).re +
        5 / 8 * (riemannZeta 4).re :=
  hasSum_threeConsecHarmonicTerm_succ.tsum_eq

/-- Closed-form evaluation of `threeConsecHarmonicTerm` summed over all $k \in \mathbb{N}$
(using `threeConsecHarmonicTerm 0 = 0`). -/
theorem tsum_threeConsecHarmonicTerm :
    (∑' k : ℕ, threeConsecHarmonicTerm k) =
      -(1 / 2) * (riemannZeta 2).re + 5 / 4 * (riemannZeta 3).re +
        5 / 8 * (riemannZeta 4).re := by
  rw [← (summable_threeConsecHarmonicTerm.sum_add_tsum_nat_add 1), Finset.sum_range_one,
    threeConsecHarmonicTerm_zero, zero_add, tsum_threeConsecHarmonicTerm_succ]

end Papers.arxiv_2507_19502
