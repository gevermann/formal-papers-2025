module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.AnalyticLinkExamples

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Monomial Links and Linear Combinations (`arXiv:2510.07250`, Section 2.3)

Formalization of Corollary `example:monomial` (`cor_monomial`) and Lemma
`lemma:linear-combination` (`lemma_linear_combination` and
`lemma_linear_combination_of_one_le`) from Section 2.3 and Appendix B.1 of Lou, Bresler, and
Pananjady (`arXiv:2510.07250`), together with re-export of `AnalyticLinkExamples`
(`cor_analytical`, `ex_nonlinear_links`).

## Main declarations

- `linkAssumptions_monomial`, `linkL_monomial_le_one`, `bddAbove_linkLTilde_monomial`,
  `linkLTilde_monomial_le_one`, `cor_monomial`: Corollary `example:monomial` for
  `f θ = θ ^ B` (`1 ≤ B`) with `cLink = 2 * B + 1` and `cTildeLink = 4 * Real.exp 1 * B`.
- `lemma_linear_combination`: repaired `lemma:linear-combination` for `0 < ∑ k, |c k|` using
  `cTildeLink = max 1 (∑ k, |c k|) * Finset.univ.sup' Finset.univ_nonempty cTilde`.
- `lemma_linear_combination_of_one_le`: original `cTildeLink = (∑ k, |c k|) * max_k cTilde_k`
  form under `1 ≤ ∑ k, |c k|`.

## Source correspondence

- `concrete-reduction.tex`
- `proofs/proof-thm-2.tex` lines 400--456
- `appendix.tex` lines 129--153

## Implementation notes

- `concrete-reduction.tex:428` states `τ^2 ≥ C_B log^{8(B+1)}(C_B/ε) + 4 sup θ^2` whereas
  `thm_gaussian_mean_nonlinear_part2` requires `constCThm2 * sSup ((fun θ ↦ θ^2) '' Θ)` as the
  domain term; `cor_monomial` states `cB * (Real.log (cB / ε)) ^ (8 * (B + 1)) +
  constCThm2 * sSup ((fun θ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2`.
- In `concrete-reduction.tex:442`, `cTildeLink = (∑ |c_k|) * max_k cTilde_k` fails when
  `∑ |c_k| < 1` (yielding `cTildeLink = 0` when `c = 0`, and breaking the scaling
  `cTildeLink^j ≥ cTilde_k^j` for `j ≥ 2` when `0 < ∑ |c_k| < 1`). In `appendix.tex:137`, the
  intermediate weights `(|c_k| / ∑ |c_l|)^n` should be `|c_k| / ∑ |c_l|` by Jensen's inequality.
  `lemma_linear_combination` formalizes the repaired statement for `0 < ∑ |c_k|` with
  `max 1 (∑ |c_k|) * max_k cTilde_k`, and `lemma_linear_combination_of_one_le` formalizes the
  original formula under `1 ≤ ∑ |c_k|`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Corollary `example:monomial`: helper derivative and factorial bounds -/

private lemma descFactorial_le_pow (B : ℕ) : ∀ j : ℕ, B.descFactorial j ≤ B ^ j
  | 0 => by simp
  | j + 1 => by
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le B j) (descFactorial_le_pow B j)

private lemma doubleFactorial_two_mul_sub_one_le_factorial : ∀ m : ℕ, (2 * m - 1)‼ ≤ (2 * m)!
  | 0 => by norm_num
  | m + 1 => by
      have hnat : (2 * (m + 1))! = (2 * (m + 1))‼ * (2 * (m + 1) - 1)‼ := by
        simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
      simpa [← hnat] using
        Nat.mul_le_mul_right ((2 * (m + 1) - 1)‼) (Nat.doubleFactorial_pos (2 * (m + 1)))

private lemma two_add_factorial_pred_le_factorial {k : ℕ} (hk : 3 ≤ k) :
    2 + (k - 1)! ≤ k ! := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 3 := ⟨k - 3, by omega⟩
  have hfac2 : 2 ≤ (r + 2)! := by simpa using Nat.factorial_le (by omega : 2 ≤ r + 2)
  have hmul : 3 * (r + 2)! ≤ (r + 3) * (r + 2)! := Nat.mul_le_mul_right _ (by omega)
  have hstep : (r + 3)! = (r + 3) * (r + 2)! := by
    simpa only [show r + 2 + 1 = r + 3 by omega] using Nat.factorial_succ (r + 2)
  rw [show r + 3 - 1 = r + 2 by rfl, hstep]; omega

private lemma monomial_term_div_le {B : ℕ} (hB : 1 ≤ B) {j : ℕ} (u : ℝ) :
    |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) u| / ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ)) ≤
      (4 * Real.exp 1)⁻¹ ^ j * (max 1 |u|) ^ B := by
  rw [iteratedDeriv_pow B j, abs_mul, abs_pow, Nat.abs_cast]
  by_cases hjB : j ≤ B
  · have hdesc : (B.descFactorial j : ℝ) ≤ (B : ℝ) ^ j := by exact_mod_cast descFactorial_le_pow B j
    have hfac : (1 : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hpow : |u| ^ (B - j) ≤ (max 1 |u|) ^ B :=
      (pow_le_pow_left₀ (abs_nonneg u) (le_max_right 1 |u|) (B - j)).trans
        (pow_le_pow_right₀ (le_max_left 1 |u|) (Nat.sub_le B j))
    calc (B.descFactorial j : ℝ) * |u| ^ (B - j) / ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ))
        ≤ ((B : ℝ) ^ j * (max 1 |u|) ^ B) / ((4 * Real.exp 1 * (B : ℝ)) ^ j * 1) := by gcongr
      _ = (4 * Real.exp 1)⁻¹ ^ j * (max 1 |u|) ^ B := by
          rw [mul_one, mul_pow, inv_pow]; field_simp [hB_pos.ne']
  · simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : B < j), Nat.cast_zero, zero_mul,
      zero_div]
    positivity

private lemma geom_Icc_four_exp_le_inv_two_exp (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j ≤ (2 * Real.exp 1)⁻¹ := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (4 * Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div, inv_le_inv₀ (by positivity) two_pos]; linarith
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (4 * Real.exp 1)⁻¹ ^ j ≤ (4 * Real.exp 1)⁻¹ * (1 / 2 : ℝ) ^ (j - 1) := fun j hj ↦ by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩
    rw [pow_succ', Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h8 m) (by positivity)
  have hsum2 : ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (j - 1) ≤ 2 := by
    rw [show Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩,
      Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hm := mul_geom_sum (1 / 2 : ℝ) n
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  calc ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j
      ≤ ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ * (1 / 2 : ℝ) ^ (j - 1) :=
        Finset.sum_le_sum hterm
    _ = (4 * Real.exp 1)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (j - 1) := by rw [← Finset.mul_sum]
    _ ≤ (4 * Real.exp 1)⁻¹ * 2 := by gcongr
    _ = (2 * Real.exp 1)⁻¹ := by field_simp; norm_num

private lemma geom_Icc_four_exp_le_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j ≤ 1 :=
  (geom_Icc_four_exp_le_inv_two_exp n).trans
    (inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))

private lemma monomial_sum_le_abs_pow {B : ℕ} (hB : 1 ≤ B) (n : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) x| / ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ)) ≤
      |x| ^ B := by
  calc ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) x| / ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j * (max 1 |x|) ^ B :=
        Finset.sum_le_sum fun j _ ↦ monomial_term_div_le hB x
    _ = (∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j) * |x| ^ B := by
        rw [max_eq_right hx, Finset.sum_mul]
    _ ≤ 1 * |x| ^ B := mul_le_mul_of_nonneg_right (geom_Icc_four_exp_le_one n) (by positivity)
    _ = |x| ^ B := one_mul _

private lemma gaussian_two_add_pow_two_mul (m : ℕ) :
    Integrable (fun x : ℝ ↦ (2 + x ^ (2 * m)) *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) volume ∧
      (∫ x : ℝ, (2 + x ^ (2 * m)) *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) =
        2 + (((2 * m - 1)‼ : ℕ) : ℝ) := by
  have h1 : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (gaussianReal 0 1) := integrable_const 2
  have h2 : Integrable (fun x : ℝ ↦ x ^ (2 * m)) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 (2 * m)
  have hcongr : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • (2 + x ^ (2 * m))) =
      fun x : ℝ ↦ (2 + x ^ (2 * m)) * (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) :=
    funext fun x ↦ by
      rw [smul_eq_mul, ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]; ring
  refine ⟨?_, ?_⟩
  · have hiff := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ 2 + x ^ (2 * m))).mp (h1.add h2)
    rwa [hcongr] at hiff
  · have hmom : (∫ x : ℝ, (2 + x ^ (2 * m)) ∂gaussianReal 0 1) =
        2 + (((2 * m - 1)‼ : ℕ) : ℝ) := by
      have hint2 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
      simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at hint2
      rw [integral_add h1 h2, show (∫ _ : ℝ, (2 : ℝ) ∂gaussianReal 0 1) = 2 by simp, hint2]
    rw [← hmom, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
      one_ne_zero, hcongr]

/-! ### Corollary `example:monomial` -/

/-- Verification of `LinkAssumptions (fun θ ↦ θ ^ B) (2 * B + 1) (4 * Real.exp 1 * B)` for
`1 ≤ B`. -/
theorem linkAssumptions_monomial {B : ℕ} (hB : 1 ≤ B) :
    LinkAssumptions (fun θ : ℝ ↦ θ ^ B) (2 * B + 1) (4 * Real.exp 1 * (B : ℝ)) := by
  let f : ℝ → ℝ := fun θ ↦ θ ^ B
  let cTilde : ℝ := 4 * Real.exp 1 * (B : ℝ)
  have hsmooth : ContDiff ℝ ⊤ f := contDiff_id.pow B
  have hpt : ∀ (n : ℕ) (θ τ : ℝ), 2 * Real.sqrt 2 * max 1 |θ| ≤ τ → ∀ x : ℝ,
      (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ))) ^ n ≤
        (2 + x ^ (2 * ((B * n + 1) / 2))) := by
    intro n θ τ hτ x
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (le_max_left 1 |θ|) (by positivity)).trans hτ)
    have h2θ : 2 * |θ| ≤ τ := by
      have h1 : 2 * Real.sqrt 2 * |θ| ≤ τ :=
        (mul_le_mul_of_nonneg_left (le_max_right 1 |θ|) (by positivity)).trans hτ
      nlinarith [abs_nonneg θ]
    have h2rt2 : 2 * Real.sqrt 2 ≤ τ := by
      simpa using (mul_le_mul_of_nonneg_left (le_max_left 1 |θ|) (by positivity)).trans hτ
    have harg : |(θ + Real.sqrt 2 * x) / τ| ≤ max 1 |x| := by
      rw [abs_div, abs_of_pos hτ_pos, div_le_iff₀ hτ_pos]
      calc |θ + Real.sqrt 2 * x| ≤ |θ| + Real.sqrt 2 * |x| := by
            simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] using abs_add_le θ (Real.sqrt 2 * x)
        _ ≤ (1 / 2) * τ + (1 / 2) * τ * |x| := by nlinarith [abs_nonneg x]
        _ ≤ (1 / 2) * τ * max 1 |x| + (1 / 2) * τ * max 1 |x| :=
            add_le_add (le_mul_of_one_le_right (by positivity) (le_max_left 1 |x|))
              (mul_le_mul_of_nonneg_left (le_max_right 1 |x|) (by positivity))
        _ = max 1 |x| * τ := by ring
    have hmax_pow : (max 1 |x|) ^ B ≤ 1 + |x| ^ B := by
      rcases le_total |x| 1 with hx | hx
      · rw [max_eq_left hx, one_pow]; exact le_add_of_nonneg_right (by positivity)
      · rw [max_eq_right hx]; exact le_add_of_nonneg_left zero_le_one
    have hsum_x : ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ)) ≤
        (2 * Real.exp 1)⁻¹ * (1 + |x| ^ B) := by
      have hp : (max 1 |(θ + Real.sqrt 2 * x) / τ|) ^ B ≤ 1 + |x| ^ B :=
        (pow_le_pow_left₀ (by positivity) (max_le (le_max_left 1 |x|) harg) B).trans hmax_pow
      refine (Finset.sum_le_sum fun j _ ↦ (monomial_term_div_le hB _).trans
        (mul_le_mul_of_nonneg_left hp (by positivity))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (geom_Icc_four_exp_le_inv_two_exp n) (by positivity)
    have hhalf_pow : ((1 + |x| ^ B) / 2) ^ n ≤ (1 + |x| ^ (B * n)) / 2 := by
      have h := (convexOn_pow (𝕜 := ℝ) n).2 (by simp : (1 : ℝ) ∈ Set.Ici (0 : ℝ))
        (by simp [pow_nonneg (abs_nonneg x) B] : |x| ^ B ∈ Set.Ici (0 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, one_pow, mul_one, ← pow_mul] at h
      linarith [show ((1 + |x| ^ B) / 2) ^ n = ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * |x| ^ B) ^ n by
        ring_nf]
    let m : ℕ := (B * n + 1) / 2
    have hpow_even : |x| ^ (B * n) ≤ 1 + x ^ (2 * m) := by
      have h1 : |x| ^ (B * n) ≤ 1 + |x| ^ (2 * m) := by
        rcases le_total |x| 1 with hx | hx
        · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
        · exact (pow_le_pow_right₀ hx (by dsimp [m]; omega)).trans
            (le_add_of_nonneg_left zero_le_one)
      simpa [pow_mul, sq_abs] using h1
    have he_inv : (Real.exp 1)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    calc (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ))) ^ n
        ≤ ((2 * Real.exp 1)⁻¹ * (1 + |x| ^ B)) ^ n :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_x n
      _ = (Real.exp 1)⁻¹ ^ n * ((1 + |x| ^ B) / 2) ^ n := by rw [← mul_pow]; congr 1; ring
      _ ≤ 1 * ((1 + |x| ^ (B * n)) / 2) := mul_le_mul he_inv hhalf_pow (by positivity) zero_le_one
      _ ≤ 1 + |x| ^ (B * n) := by linarith [pow_nonneg (abs_nonneg x) (B * n)]
      _ ≤ 2 + x ^ (2 * m) := by linarith
  have hint_n : ∀ (n : ℕ) (θ τ : ℝ), 1 ≤ n → 2 * Real.sqrt 2 * max 1 |θ| ≤ τ →
      Integrable (fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) volume := fun n θ τ _ hτ ↦ by
    have harg : Continuous fun x : ℝ ↦ (θ + Real.sqrt 2 * x) / τ := by fun_prop
    have hd : ∀ j : ℕ, Continuous fun x : ℝ ↦
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ)) :=
      fun j ↦ (((hsmooth.continuous_iteratedDeriv j (by simp)).comp harg).abs).div_const _
    have hcont : Continuous fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by fun_prop
    exact (gaussian_two_add_pow_two_mul ((B * n + 1) / 2)).1.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) n) (by positivity))]
        exact mul_le_mul_of_nonneg_right (hpt n θ τ hτ x) (by positivity))
  refine ⟨by positivity, hsmooth, hint_n, fun n θ τ hn hτ ↦ ?_⟩
  let m : ℕ := (B * n + 1) / 2
  have hbound_nat : 2 + (2 * m - 1)‼ ≤ ((2 * B + 1) * n)! := by
    have hm_le : 2 * m ≤ (2 * B + 1) * n - 1 := by
      have : B * n + 2 ≤ (2 * B + 1) * n := by nlinarith
      dsimp [m]; omega
    exact (Nat.add_le_add_left ((doubleFactorial_two_mul_sub_one_le_factorial m).trans
      (Nat.factorial_le hm_le)) 2).trans (two_add_factorial_pred_le_factorial (by nlinarith))
  calc (∫ x : ℝ, (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTilde ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)))
      ≤ ∫ x : ℝ, (2 + x ^ (2 * m)) * (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) :=
        integral_mono (hint_n n θ τ hn hτ) (gaussian_two_add_pow_two_mul m).1 fun x ↦
          mul_le_mul_of_nonneg_right (hpt n θ τ hτ x) (by positivity)
    _ = 2 + (((2 * m - 1)‼ : ℕ) : ℝ) := (gaussian_two_add_pow_two_mul m).2
    _ ≤ (((2 * B + 1) * n)! : ℝ) := by exact_mod_cast hbound_nat

/-- Local derivative supremum bound `linkL (fun θ ↦ θ ^ B) (4 * Real.exp 1 * B) n ≤ 1` for
`1 ≤ B`. -/
theorem linkL_monomial_le_one {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    linkL (fun θ : ℝ ↦ θ ^ B) (4 * Real.exp 1 * (B : ℝ)) n ≤ 1 := by
  rw [linkL_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨x, hx, rfl⟩
  calc ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) x| / ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j * (max 1 |x|) ^ B :=
        Finset.sum_le_sum fun j _ ↦ monomial_term_div_le hB x
    _ = ∑ j ∈ Finset.Icc 1 n, (4 * Real.exp 1)⁻¹ ^ j := by simp [max_eq_left (abs_le.mpr hx)]
    _ ≤ 1 := geom_Icc_four_exp_le_one n

/-- Boundedness from above of the defining image of `linkLTilde (fun θ ↦ θ ^ B) (4 * exp 1 * B)`
for `1 ≤ B` and `0 < τ`. -/
theorem bddAbove_linkLTilde_monomial {B : ℕ} (hB : 1 ≤ B) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) x| / ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, by rintro _ ⟨x, _, rfl⟩; simp⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let a : ℝ := τ ^ 2 / (8 * (n : ℝ))
    have ha : 0 < a := by positivity
    refine ⟨(B ! : ℝ) / (a / 2) ^ B * Real.exp a, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← Finset.sum_mul]
    calc (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) x| /
              ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ))) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))
        ≤ |x| ^ B * Real.exp (-a * |x| ^ 2) := by
          rw [sq_abs, show -(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))) = -a * x ^ 2 by dsimp [a]; ring]
          exact mul_le_mul_of_nonneg_right (monomial_sum_le_abs_pow hB n hx) (Real.exp_pos _).le
      _ ≤ (1 + |x|) ^ B * Real.exp (-a * |x| ^ 2) := by gcongr; linarith
      _ ≤ (B ! : ℝ) / (a / 2) ^ B * Real.exp a :=
          TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha B

/-- Tail weighted derivative supremum bound `linkLTilde (fun θ ↦ θ ^ B) (4 * exp 1 * B) n τ ≤ 1`
for `1 ≤ B` and `8 * n * B ≤ τ ^ 2`. -/
theorem linkLTilde_monomial_le_one {B : ℕ} (hB : 1 ≤ B) (n : ℕ) {τ : ℝ}
    (hτ : 8 * (n : ℝ) * (B : ℝ) ≤ τ ^ 2) :
    linkLTilde (fun θ : ℝ ↦ θ ^ B) (4 * Real.exp 1 * (B : ℝ)) n τ ≤ 1 := by
  rw [linkLTilde_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  by_cases hn : n = 0
  · subst hn; simp
  · have hexp_arg : -(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))) ≤ -(B : ℝ) * x ^ 2 := by
      have hB_le : (B : ℝ) ≤ τ ^ 2 / (8 * (n : ℝ)) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))).mpr (by linarith)
      linarith [show (B : ℝ) * x ^ 2 ≤ τ ^ 2 * x ^ 2 / (8 * (n : ℝ)) by
        simpa [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hB_le (sq_nonneg x)]
    have hpow_exp : |x| ^ B ≤ Real.exp ((B : ℝ) * x ^ 2) := by
      have hx_sq : |x| ≤ x ^ 2 := by
        simpa [sq, sq_abs, mul_one] using mul_le_mul_of_nonneg_left hx (abs_nonneg x)
      have hx_exp : |x| ≤ Real.exp (x ^ 2) :=
        (by linarith [Real.add_one_le_exp (|x| - 1)] : |x| ≤ Real.exp (|x| - 1)).trans
          (Real.exp_le_exp.mpr (by linarith))
      exact (pow_le_pow_left₀ (abs_nonneg x) hx_exp B).trans_eq (Real.exp_nat_mul _ _).symm
    rw [← Finset.sum_mul]
    refine (mul_le_mul ((monomial_sum_le_abs_pow hB n hx).trans hpow_exp)
      (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; simp

/-- **Corollary `example:monomial`** (Monomial link function `f θ = θ ^ B`, `1 ≤ B`):
(a) `LinkAssumptions (fun θ ↦ θ ^ B) (2 * B + 1) (4 * Real.exp 1 * B)` holds;
(b) `linkL ≤ 1` for all `n : ℕ`, `bddAbove_linkLTilde_monomial` holds for all `n : ℕ` and `τ > 0`,
    and `linkLTilde ≤ 1` whenever `8 * n * B ≤ τ ^ 2`;
(c) there exists `cB ≥ 1` depending only on `B` such that for any `Θ` with bounded `θ ↦ θ ^ 2`,
    `ε ∈ (0, 1)`, and `τ > 0` satisfying
    `cB * (Real.log (cB / ε)) ^ (8 * (B + 1)) + constCThm2 * sSup ((fun θ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2`,
    `nonlinearReductionKernel (fun θ ↦ θ ^ B) τ N T` with
    `T = Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))` achieves uniform TV error
    at most `ε` over `Θ`. -/
theorem cor_monomial {B : ℕ} (hB : 1 ≤ B) :
    LinkAssumptions (fun θ : ℝ ↦ θ ^ B) (2 * B + 1) (4 * Real.exp 1 * (B : ℝ)) ∧
    (∀ n : ℕ, linkL (fun θ : ℝ ↦ θ ^ B) (4 * Real.exp 1 * (B : ℝ)) n ≤ 1) ∧
    (∀ (n : ℕ) {τ : ℝ}, 0 < τ →
      BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ B) x| /
          ((4 * Real.exp 1 * (B : ℝ)) ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) ∧
    (∀ (n : ℕ) {τ : ℝ}, 8 * (n : ℝ) * (B : ℝ) ≤ τ ^ 2 →
      linkLTilde (fun θ : ℝ ↦ θ ^ B) (4 * Real.exp 1 * (B : ℝ)) n τ ≤ 1) ∧
    ∃ cB : ℝ, 1 ≤ cB ∧
      ∀ {Θ : Set ℝ} {ε τ : ℝ}, BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) →
        0 < ε → ε < 1 → 0 < τ →
        cB * (Real.log (cB / ε)) ^ (8 * (B + 1)) +
          constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 →
        ∃ N : ℕ, 1 ≤ N ∧
          let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
          sSup ((fun θ : ℝ ↦ probTvDist
            ((gaussianSourceMeasure 1 θ).bind
              (nonlinearReductionKernel (fun θ : ℝ ↦ θ ^ B) τ N T))
            (nonlinearTargetMeasure (fun θ : ℝ ↦ θ ^ B) τ θ)) '' Θ) ≤ ε := by
  let f : ℝ → ℝ := fun θ ↦ θ ^ B
  let cLink : ℕ := 2 * B + 1
  let cTilde : ℝ := 4 * Real.exp 1 * (B : ℝ)
  have hLink := linkAssumptions_monomial hB
  refine ⟨hLink, linkL_monomial_le_one hB, fun n _ hτ ↦ bddAbove_linkLTilde_monomial hB n hτ,
    fun n _ hτ ↦ linkLTilde_monomial_le_one hB n hτ, ?_⟩
  let B₀ : ℝ := constCLinkB cLink
  let C₁ : ℝ := max (4 * B₀) (Real.exp B₀)
  let kB : ℝ := (2 * Real.exp 1) ^ (4 * (B + 1)) + 1
  let cB : ℝ := max C₁ (constCThm2 * cTilde ^ 4 * kB ^ 2)
  have hB₀_1000 : 1000 ≤ B₀ := constCLinkB_ge_thousand cLink
  have hcB_ge : 4000 ≤ cB :=
    ((by linarith : (4000 : ℝ) ≤ 4 * B₀).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨cB, by linarith, fun {Θ ε τ} hΘ_bdd hε0 hε1 hτ_pos hτ_ge ↦ ?_⟩
  let L : ℝ := Real.log (cB / ε)
  have hcB_pos : 0 < cB := by linarith
  have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self hcB_pos.le hε0 hε1.le))
  have hL_ge_1 : 1 ≤ L := by linarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcTilde_ge8 : 8 ≤ cTilde := by nlinarith [(by exact_mod_cast hB : (1 : ℝ) ≤ (B : ℝ))]
  have hcTilde_max : cTilde ⊔ 1 = cTilde := max_eq_left (by linarith)
  let N : ℕ := Nat.ceil ((2 * Real.exp 1 * L) ^ (4 * (B + 1)))
  have h2eL_ge1 : 1 ≤ 2 * Real.exp 1 * L := by nlinarith
  have hpow_ge_L : L ≤ (2 * Real.exp 1 * L) ^ (4 * (B + 1)) :=
    (by nlinarith : L ≤ 2 * Real.exp 1 * L).trans (le_self_pow₀ h2eL_ge1 (by omega))
  have hN_ge_real : (2 * Real.exp 1 * L) ^ (4 * (B + 1)) ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by
    exact_mod_cast (lt_of_lt_of_le (by linarith) (hpow_ge_L.trans hN_ge_real) : (0 : ℝ) < (N : ℝ)))
  have hN_ge : constCLinkB cLink ≤ 2 * (N : ℝ) + 1 := by
    change B₀ ≤ 2 * (N : ℝ) + 1
    linarith [hL_ge_B₀.trans (hpow_ge_L.trans hN_ge_real)]
  have hN_eps : (2 * Real.exp 1 * Real.log (4 * constCLinkB cLink / ε)) ^ (2 * (1 + cLink)) ≤
      2 * (N : ℝ) + 1 := by
    have hlog_pos : 0 < Real.log (4 * B₀ / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hlog_le : Real.log (4 * B₀ / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)
    rw [show 2 * (1 + cLink) = 4 * (B + 1) by dsimp [cLink]; omega]
    exact (pow_le_pow_left₀ (by positivity) (by gcongr) _).trans (hN_ge_real.trans (by linarith))
  have hsSup_nn : 0 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
    by_cases hne : Θ.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      exact (sq_nonneg θ₀).trans (le_csSup hΘ_bdd ⟨θ₀, hθ₀, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  have hN_ub : (N : ℝ) ≤ kB * L ^ (4 * (B + 1)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * Real.exp 1 * L) ^ (4 * (B + 1)))
    have hLpow1 : 1 ≤ L ^ (4 * (B + 1)) := one_le_pow₀ hL_ge_1
    have hmp := mul_pow (2 * Real.exp 1) L (4 * (B + 1))
    dsimp [kB]
    nlinarith
  have hmain_le : constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) ≤ cB * L ^ (8 * (B + 1)) := by
    rw [hcTilde_max]
    have hN2 : (N : ℝ) ^ 2 ≤ kB ^ 2 * L ^ (8 * (B + 1)) := by
      simpa [mul_pow, ← pow_mul, show 4 * (B + 1) * 2 = 8 * (B + 1) by omega] using
        pow_le_pow_left₀ (Nat.cast_nonneg N) hN_ub 2
    calc constCThm2 * (cTilde ^ 4 * (N : ℝ) ^ 2)
        ≤ constCThm2 * (cTilde ^ 4 * (kB ^ 2 * L ^ (8 * (B + 1)))) := by
          gcongr; exact constCThm2_pos.le
      _ ≤ cB * L ^ (8 * (B + 1)) := by
          rw [show constCThm2 * (cTilde ^ 4 * (kB ^ 2 * L ^ (8 * (B + 1)))) =
            (constCThm2 * cTilde ^ 4 * kB ^ 2) * L ^ (8 * (B + 1)) by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hτ_8nB : 8 * ((2 * N : ℕ) : ℝ) * (B : ℝ) ≤ τ ^ 2 := by
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hN1) (by decide : 2 ≠ 0)
    have hB_pow4 : (B : ℝ) ≤ (cTilde ⊔ 1) ^ 4 := by
      rw [hcTilde_max]
      have hB_cT : (B : ℝ) ≤ cTilde := by
        dsimp [cTilde]; nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))]
      exact hB_cT.trans (le_self_pow₀ (by linarith) (by decide : 4 ≠ 0))
    have h16 : (16 : ℝ) ≤ constCThm2 := by rw [constCThm2_def]; norm_num
    have h8_le_main : 8 * ((2 * N : ℕ) : ℝ) * (B : ℝ) ≤
        constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) := by
      push_cast
      calc 8 * (2 * (N : ℝ)) * (B : ℝ) = 16 * (B : ℝ) * (N : ℝ) := by ring
        _ ≤ constCThm2 * (cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2 := by gcongr
        _ = constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) := by ring
    exact h8_le_main.trans (hmain_le.trans ((le_add_of_nonneg_right
      (mul_nonneg constCThm2_pos.le hsSup_nn)).trans hτ_ge))
  have hML : linkL f cTilde (2 * N) ⊔ linkLTilde f cTilde (2 * N) τ ⊔ 1 = 1 :=
    sup_eq_right.mpr (sup_le (linkL_monomial_le_one hB (2 * N))
      (linkLTilde_monomial_le_one hB (2 * N) hτ_8nB))
  have hτ_thm : constCThm2 * max ((cTilde ⊔ 1) ^ 4 *
      (linkL f cTilde (2 * N) ⊔ linkLTilde f cTilde (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2)
      (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    rw [hML, one_pow, mul_one]
    calc constCThm2 * max ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
        ≤ constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2 + sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) :=
          mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right hsSup_nn)
            (le_add_of_nonneg_left (by positivity))) constCThm2_pos.le
      _ ≤ cB * L ^ (8 * (B + 1)) + constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
          rw [mul_add]; gcongr
      _ ≤ τ ^ 2 := hτ_ge
  have hτ_eps : max (64 * (Real.log (96 / ε)) ^ 2)
      (8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    have hlog96 : Real.log (96 / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [hcB_ge]) hε0.le)
    have hlog120 : Real.log (120 / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [hcB_ge]) hε0.le)
    have hL2 : L ^ 2 ≤ L ^ (8 * (B + 1)) := pow_le_pow_right₀ hL_ge_1 (by omega)
    have hL1 : L ≤ L ^ (8 * (B + 1)) := le_self_pow₀ hL_ge_1 (by omega)
    have h64 : 64 * (Real.log (96 / ε)) ^ 2 ≤ cB * L ^ (8 * (B + 1)) := by
      have h96 : 0 ≤ Real.log (96 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
      have hsq : (Real.log (96 / ε)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h96 hlog96 2
      nlinarith [sq_nonneg L]
    have h8 : 8 * Real.log (120 / ε) ≤ cB * L ^ (8 * (B + 1)) := by
      have : 0 ≤ L ^ (8 * (B + 1)) := pow_nonneg (zero_le_one.trans hL_ge_1) _
      nlinarith
    have h4s : 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤
        constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by rw [constCThm2_def]; nlinarith
    exact max_le
      (h64.trans ((le_add_of_nonneg_right (mul_nonneg constCThm2_pos.le hsSup_nn)).trans hτ_ge))
      ((add_le_add h8 h4s).trans hτ_ge)
  exact ⟨N, hN1, thm_gaussian_mean_nonlinear_part2 hLink hτ_pos hε0 hε1 hN_ge hN_eps hΘ_bdd
    (bddAbove_linkLTilde_monomial hB (2 * N) hτ_pos) hτ_thm hτ_eps⟩

/-- **Corollary `example:monomial` (`B = 0` boundary case)**: for constant link
`f θ = θ ^ 0 = 1`, `LinkAssumptions f 0 1` holds (with `cTildeLink = 1` replacing `4e · 0 = 0`),
`linkL = 0 ≤ 1`, `linkLTilde = 0 ≤ 1`, and `nonlinearReductionKernel` achieves uniform TV error
at most `ε` over bounded `Θ` under `C * (log (C / ε)) ^ 8 + constCThm2 * sup θ^2 ≤ τ^2`. -/
theorem cor_monomial_zero :
    LinkAssumptions (fun θ : ℝ ↦ θ ^ 0) 0 1 ∧
    (∀ n : ℕ, linkL (fun θ : ℝ ↦ θ ^ 0) 1 n ≤ 1) ∧
    (∀ (n : ℕ) {τ : ℝ}, 0 < τ →
      BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) x| / ((1 : ℝ) ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) ∧
    (∀ (n : ℕ) {τ : ℝ}, linkLTilde (fun θ : ℝ ↦ θ ^ 0) 1 n τ ≤ 1) ∧
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {Θ : Set ℝ} {ε τ : ℝ}, BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) →
        0 < ε → ε < 1 → 0 < τ →
        c₀ * (Real.log (c₀ / ε)) ^ 8 +
          constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 →
        ∃ N : ℕ, 1 ≤ N ∧
          let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
          sSup ((fun θ : ℝ ↦ probTvDist
            ((gaussianSourceMeasure 1 θ).bind
              (nonlinearReductionKernel (fun θ : ℝ ↦ θ ^ 0) τ N T))
            (nonlinearTargetMeasure (fun θ : ℝ ↦ θ ^ 0) τ θ)) '' Θ) ≤ ε := by
  have hzero : (fun θ : ℝ ↦ θ ^ 0) = fun _ : ℝ ↦ (1 : ℝ) := funext fun _ ↦ pow_zero _
  have hc0 : (constCLinkB 0 : ℝ) ≥ 1000 := constCLinkB_ge_thousand 0
  have hsmooth : ContDiff ℝ ⊤ (fun θ : ℝ ↦ θ ^ 0) := by rw [hzero]; exact contDiff_const
  have hderiv : ∀ j : ℕ, 1 ≤ j → ∀ u : ℝ, iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) u = 0 := by
    intro j hj u
    rw [hzero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [iteratedDeriv_succ']
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
      volume := by
    simpa [div_eq_mul_inv, neg_div, mul_comm] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).div_const
        (Real.sqrt (2 * Real.pi))
  have hLink : LinkAssumptions (fun θ : ℝ ↦ θ ^ 0) 0 1 := by
    refine ⟨one_pos, hsmooth, fun n θ τ hn _ ↦ ?_, fun n θ τ hn _ ↦ ?_⟩
    · have : (fun x : ℝ ↦ (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) ((θ + Real.sqrt 2 * x) / τ)| /
              ((1 : ℝ) ^ j * (j ! : ℝ))) ^ n *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) = 0 := by
        ext x
        have hs0 : ∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) ((θ + Real.sqrt 2 * x) / τ)| /
              ((1 : ℝ) ^ j * (j ! : ℝ)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hderiv j (Finset.mem_Icc.mp hj).1, abs_zero, zero_div]
        rw [hs0, zero_pow (by omega), zero_mul]; rfl
      rw [this]; exact integrable_zero _ _ _
    · have : (fun x : ℝ ↦ (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) ((θ + Real.sqrt 2 * x) / τ)| /
              ((1 : ℝ) ^ j * (j ! : ℝ))) ^ n *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) = 0 := by
        ext x
        have hs0 : ∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) ((θ + Real.sqrt 2 * x) / τ)| /
              ((1 : ℝ) ^ j * (j ! : ℝ)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hderiv j (Finset.mem_Icc.mp hj).1, abs_zero, zero_div]
        rw [hs0, zero_pow (by omega), zero_mul]; rfl
      rw [this]; simp
  have hL : ∀ n : ℕ, linkL (fun θ : ℝ ↦ θ ^ 0) 1 n ≤ 1 := fun n ↦ by
    rw [linkL_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    have hs0 : ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) x| / ((1 : ℝ) ^ j * (j ! : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hderiv j (Finset.mem_Icc.mp hj).1, abs_zero, zero_div]
    rw [hs0]; exact zero_le_one
  have hLTilde_pt : ∀ (n : ℕ) (τ x : ℝ),
      ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) x| / ((1 : ℝ) ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ)))) = 0 := fun n τ x ↦
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hderiv j (Finset.mem_Icc.mp hj).1, abs_zero, zero_div, zero_mul]
  have hBdd : ∀ (n : ℕ) {τ : ℝ}, 0 < τ →
      BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) x| / ((1 : ℝ) ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) := by
    intro n τ _
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact (hLTilde_pt n τ x).le
  have hLTilde : ∀ (n : ℕ) {τ : ℝ}, linkLTilde (fun θ : ℝ ↦ θ ^ 0) 1 n τ ≤ 1 := fun n τ ↦ by
    rw [linkLTilde_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    rw [← Finset.sum_mul]
    have hs0 : ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (fun θ : ℝ ↦ θ ^ 0) x| / ((1 : ℝ) ^ j * (j ! : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hderiv j (Finset.mem_Icc.mp hj).1, abs_zero, zero_div]
    rw [hs0, zero_mul]; exact zero_le_one
  refine ⟨hLink, hL, hBdd, hLTilde, ?_⟩
  let B₀ : ℝ := constCLinkB 0
  let C₁ : ℝ := max (4 * B₀) (Real.exp B₀)
  let k₀ : ℝ := (2 * Real.exp 1) ^ 4 + 1
  let c₀ : ℝ := max C₁ (constCThm2 * k₀ ^ 2)
  have hc₀_ge : 4000 ≤ c₀ :=
    ((by linarith : (4000 : ℝ) ≤ 4 * B₀).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨c₀, by linarith, fun {Θ ε τ} hΘ_bdd hε0 hε1 hτ_pos hτ_ge ↦ ?_⟩
  let L : ℝ := Real.log (c₀ / ε)
  have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self (by linarith) hε0 hε1.le))
  have hL_ge_1 : 1 ≤ L := by linarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  let N : ℕ := Nat.ceil ((2 * Real.exp 1 * L) ^ 4)
  have h2eL_ge1 : 1 ≤ 2 * Real.exp 1 * L := by nlinarith
  have hpow_ge_L : L ≤ (2 * Real.exp 1 * L) ^ 4 :=
    (by nlinarith : L ≤ 2 * Real.exp 1 * L).trans (le_self_pow₀ h2eL_ge1 (by omega))
  have hN_ge_real : (2 * Real.exp 1 * L) ^ 4 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by
    exact_mod_cast (lt_of_lt_of_le (by linarith) (hpow_ge_L.trans hN_ge_real) : (0 : ℝ) < (N : ℝ)))
  have hN_ge : constCLinkB 0 ≤ 2 * (N : ℝ) + 1 := by
    change B₀ ≤ 2 * (N : ℝ) + 1; linarith [hL_ge_B₀.trans (hpow_ge_L.trans hN_ge_real)]
  have hN_eps : (2 * Real.exp 1 * Real.log (4 * constCLinkB 0 / ε)) ^ (2 * (1 + 0)) ≤
      2 * (N : ℝ) + 1 := by
    have hlog_pos : 0 < Real.log (4 * B₀ / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hlog_le : Real.log (4 * B₀ / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)
    have hpow2 : (2 * Real.exp 1 * L) ^ 2 ≤ (2 * Real.exp 1 * L) ^ 4 :=
      pow_le_pow_right₀ h2eL_ge1 (by omega)
    exact (pow_le_pow_left₀ (by positivity) (by gcongr) 2).trans (hpow2.trans (by linarith))
  have hsSup_nn : 0 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
    by_cases hne : Θ.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      exact (sq_nonneg θ₀).trans (le_csSup hΘ_bdd ⟨θ₀, hθ₀, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  have hN_ub : (N : ℝ) ≤ k₀ * L ^ 4 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * Real.exp 1 * L) ^ 4)
    have hLpow1 : 1 ≤ L ^ 4 := one_le_pow₀ hL_ge_1
    have hmp := mul_pow (2 * Real.exp 1) L 4
    dsimp [k₀]; nlinarith
  have hmain_le : constCThm2 * ((1 : ℝ) ⊔ 1) ^ 4 * (N : ℝ) ^ 2 ≤ c₀ * L ^ 8 := by
    have hN2 : (N : ℝ) ^ 2 ≤ k₀ ^ 2 * L ^ 8 := by
      simpa [mul_pow, ← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg N) hN_ub 2
    rw [max_self, one_pow, mul_one]
    calc constCThm2 * (N : ℝ) ^ 2 ≤ constCThm2 * (k₀ ^ 2 * L ^ 8) := by
          gcongr; exact constCThm2_pos.le
      _ = (constCThm2 * k₀ ^ 2) * L ^ 8 := by ring
      _ ≤ c₀ * L ^ 8 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hML : linkL (fun θ : ℝ ↦ θ ^ 0) 1 (2 * N) ⊔ linkLTilde (fun θ : ℝ ↦ θ ^ 0) 1 (2 * N) τ ⊔
      1 = 1 := sup_eq_right.mpr (sup_le (hL (2 * N)) (hLTilde (2 * N)))
  have hτ_thm : constCThm2 * max (((1 : ℝ) ⊔ 1) ^ 4 *
      (linkL (fun θ : ℝ ↦ θ ^ 0) 1 (2 * N) ⊔ linkLTilde (fun θ : ℝ ↦ θ ^ 0) 1 (2 * N) τ ⊔ 1) ^ 2 *
        (N : ℝ) ^ 2)
      (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    rw [hML, one_pow, mul_one]
    calc constCThm2 * max (((1 : ℝ) ⊔ 1) ^ 4 * (N : ℝ) ^ 2) (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
        ≤ constCThm2 * (((1 : ℝ) ⊔ 1) ^ 4 * (N : ℝ) ^ 2 + sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) :=
          mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right hsSup_nn)
            (le_add_of_nonneg_left (by positivity))) constCThm2_pos.le
      _ ≤ c₀ * L ^ 8 + constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
          rw [mul_add, ← mul_assoc]; gcongr
      _ ≤ τ ^ 2 := hτ_ge
  have hτ_eps : max (64 * (Real.log (96 / ε)) ^ 2)
      (8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    have hlog96 : Real.log (96 / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [hc₀_ge]) hε0.le)
    have hlog120 : Real.log (120 / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [hc₀_ge]) hε0.le)
    have hL2 : L ^ 2 ≤ L ^ 8 := pow_le_pow_right₀ hL_ge_1 (by omega)
    have hL1 : L ≤ L ^ 8 := le_self_pow₀ hL_ge_1 (by omega)
    have h64 : 64 * (Real.log (96 / ε)) ^ 2 ≤ c₀ * L ^ 8 := by
      have h96 : 0 ≤ Real.log (96 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
      have hsq : (Real.log (96 / ε)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h96 hlog96 2
      nlinarith [sq_nonneg L]
    have h8 : 8 * Real.log (120 / ε) ≤ c₀ * L ^ 8 := by
      have : 0 ≤ L ^ 8 := pow_nonneg (zero_le_one.trans hL_ge_1) _
      nlinarith
    have h4s : 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤
        constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by rw [constCThm2_def]; nlinarith
    exact max_le
      (h64.trans ((le_add_of_nonneg_right (mul_nonneg constCThm2_pos.le hsSup_nn)).trans hτ_ge))
      ((add_le_add h8 h4s).trans hτ_ge)
  exact ⟨N, hN1, thm_gaussian_mean_nonlinear_part2 hLink hτ_pos hε0 hε1 hN_ge hN_eps hΘ_bdd
    (hBdd (2 * N) hτ_pos) hτ_thm hτ_eps⟩

/-! ### Lemma `lemma:linear-combination` (repaired and original `1 ≤ ∑ |c|` forms) -/

private lemma abs_mul_div_cTildeLink_le {K : ℕ} [NeZero K] {cTilde c : Fin K → ℝ}
    (hcT_pos : ∀ k : Fin K, 0 < cTilde k) (hc_pos : 0 < ∑ k : Fin K, |c k|)
    {j : ℕ} (hj : 1 ≤ j) (k : Fin K) :
    |c k| / (max 1 (∑ l : Fin K, |c l|) * Finset.univ.sup' Finset.univ_nonempty cTilde) ^ j ≤
      (|c k| / (∑ l : Fin K, |c l|)) / (cTilde k) ^ j := by
  let S : ℝ := ∑ l : Fin K, |c l|
  let cTMax : ℝ := Finset.univ.sup' Finset.univ_nonempty cTilde
  have hk_le : cTilde k ≤ cTMax := Finset.le_sup' cTilde (Finset.mem_univ k)
  have hcT_k : 0 < cTilde k := hcT_pos k
  by_cases hS1 : S ≤ 1
  · have hmax : max 1 S = 1 := max_eq_left hS1
    have hpow_le : (cTilde k) ^ j ≤ (max 1 S * cTMax) ^ j := by
      rw [hmax, one_mul]; exact pow_le_pow_left₀ hcT_k.le hk_le j
    have hc_le : |c k| ≤ |c k| / S := le_div_self (abs_nonneg (c k)) hc_pos hS1
    exact by gcongr
  · have hS1' : 1 < S := lt_of_not_ge hS1
    have hmax : max 1 S = S := max_eq_right hS1'.le
    have hS_pow : S ≤ S ^ j := le_self_pow₀ hS1'.le (by omega : j ≠ 0)
    have hpow_le : S * (cTilde k) ^ j ≤ (max 1 S * cTMax) ^ j := by
      rw [hmax, mul_pow]
      exact mul_le_mul hS_pow (pow_le_pow_left₀ hcT_k.le hk_le j) (by positivity) (by positivity)
    calc |c k| / (max 1 S * cTMax) ^ j ≤ |c k| / (S * (cTilde k) ^ j) := by gcongr
      _ = (|c k| / S) / (cTilde k) ^ j := (div_div _ _ _).symm

/-- **Lemma `lemma:linear-combination`** (repaired for `0 < ∑ k, |c k|`):
for linear combination `f(x) = ∑ k, c k * g k x` with `0 < ∑ k, |c k|`, setting
`cLinkMax = max_k cLink k` and `cTildeLink = max 1 (∑ k, |c k|) * max_k cTilde k` guarantees
`LinkAssumptions f cLinkMax cTildeLink` as well as the weighted `linkL` and `linkLTilde`
bounds. -/
theorem lemma_linear_combination {K : ℕ} [NeZero K] {g : Fin K → ℝ → ℝ} {cLink : Fin K → ℕ}
    {cTilde c : Fin K → ℝ} (hLink : ∀ k : Fin K, LinkAssumptions (g k) (cLink k) (cTilde k))
    (hc : 0 < ∑ k : Fin K, |c k|) :
    let f : ℝ → ℝ := fun x ↦ ∑ k : Fin K, c k * g k x
    let cLinkMax : ℕ := Finset.univ.sup' Finset.univ_nonempty cLink
    let cTildeLink : ℝ :=
      max 1 (∑ k : Fin K, |c k|) * Finset.univ.sup' Finset.univ_nonempty cTilde
    LinkAssumptions f cLinkMax cTildeLink ∧
      (∀ n : ℕ, linkL f cTildeLink n ≤
        (∑ k : Fin K, |c k| * linkL (g k) (cTilde k) n) / (∑ l : Fin K, |c l|)) ∧
      (∀ (n : ℕ) (τ : ℝ),
        (∀ k : Fin K, BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (g k) x| / (cTilde k ^ j * (j ! : ℝ)) *
            Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) →
        BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
            Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) ∧
        linkLTilde f cTildeLink n τ ≤
          (∑ k : Fin K, |c k| * linkLTilde (g k) (cTilde k) n τ) / (∑ l : Fin K, |c l|)) := by
  intro f cLinkMax cTildeLink
  let S : ℝ := ∑ l : Fin K, |c l|
  let cTMax : ℝ := Finset.univ.sup' Finset.univ_nonempty cTilde
  have hcT_pos : ∀ k : Fin K, 0 < cTilde k := fun k ↦ (hLink k).cTildePos
  have hcTLink_pos : 0 < cTildeLink := by
    obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
    have hcTMax_pos : 0 < cTMax :=
      lt_of_lt_of_le (hcT_pos k₀) (Finset.le_sup' cTilde (Finset.mem_univ k₀))
    dsimp [cTildeLink]
    exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 S)) hcTMax_pos
  have hsmooth : ContDiff ℝ ⊤ f := ContDiff.sum fun k _ ↦ contDiff_const.mul (hLink k).smooth
  have hderiv_eq : ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j f t = ∑ k : Fin K, c k * iteratedDeriv j (g k) t := fun j t ↦ by
    have hcd : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        ContDiffAt ℝ j (fun x : ℝ ↦ c k * g k x) t := fun k _ ↦
      ((contDiff_const.mul (hLink k).smooth).of_le le_top).contDiffAt
    rw [show f = fun x ↦ ∑ k ∈ (Finset.univ : Finset (Fin K)), c k * g k x from rfl,
      iteratedDeriv_fun_sum hcd]
    exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_const_mul_field (c k) (g k)
  have hsum_pt : ∀ (n : ℕ) (t : ℝ),
      ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f t| / (cTildeLink ^ j * (j ! : ℝ)) ≤
        ∑ k : Fin K, (|c k| / S) *
          (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (g k) t| / (cTilde k ^ j * (j ! : ℝ))) := by
    intro n t
    calc ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f t| / (cTildeLink ^ j * (j ! : ℝ))
        ≤ ∑ j ∈ Finset.Icc 1 n,
            (∑ k : Fin K, |c k| * |iteratedDeriv j (g k) t|) / (cTildeLink ^ j * (j ! : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ by
            gcongr; rw [hderiv_eq]
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
      _ = ∑ j ∈ Finset.Icc 1 n, ∑ k : Fin K,
            (|c k| / cTildeLink ^ j) * (|iteratedDeriv j (g k) t| / (j ! : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 n, ∑ k : Fin K,
            (|c k| / S / cTilde k ^ j) * (|iteratedDeriv j (g k) t| / (j ! : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right
              (abs_mul_div_cTildeLink_le hcT_pos hc (Finset.mem_Icc.mp hj).1 k) (by positivity)
      _ = ∑ k : Fin K, (|c k| / S) *
            (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (g k) t| / (cTilde k ^ j * (j ! : ℝ))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hw_nn : ∀ k : Fin K, 0 ≤ |c k| / S := fun k ↦ by positivity
  have hw_sum : ∑ k : Fin K, |c k| / S = 1 := by rw [← Finset.sum_div, div_self hc.ne']
  have hconv_pt : ∀ (n : ℕ) (θ τ x : ℝ),
      (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) ≤
      ∑ k : Fin K, (|c k| / S) *
        ((∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| / (cTilde k ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) := fun n θ τ x ↦ by
    have hpow_le : (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n ≤
        (∑ k : Fin K, (|c k| / S) * (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| / (cTilde k ^ j * (j ! : ℝ)))) ^ n :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hsum_pt n ((θ + Real.sqrt 2 * x) / τ)) n
    have hjensen := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
      (p := fun k ↦ ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| / (cTilde k ^ j * (j ! : ℝ)))
      (fun k _ ↦ hw_nn k) hw_sum fun k _ ↦ by
        have := hcT_pos k
        simp only [Set.mem_Ici]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [smul_eq_mul] at hjensen
    calc (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| /
            (cTildeLink ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
        ≤ (∑ k : Fin K, (|c k| / S) * (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| /
              (cTilde k ^ j * (j ! : ℝ))) ^ n) *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right (hpow_le.trans hjensen) (by positivity)
      _ = ∑ k : Fin K, (|c k| / S) * ((∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| /
              (cTilde k ^ j * (j ! : ℝ))) ^ n *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ (n : ℕ) (θ τ : ℝ), 1 ≤ n → 2 * Real.sqrt 2 * max 1 |θ| ≤ τ →
      ∀ k ∈ (Finset.univ : Finset (Fin K)), Integrable (fun x : ℝ ↦ (|c k| / S) *
        ((∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| /
            (cTilde k ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)))) volume := fun n θ τ hn hτ k _ ↦
    ((hLink k).derivIntegrable n θ τ hn hτ).const_mul (|c k| / S)
  have hint_f : ∀ (n : ℕ) (θ τ : ℝ), 1 ≤ n → 2 * Real.sqrt 2 * max 1 |θ| ≤ τ →
      Integrable (fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) volume := fun n θ τ hn hτ ↦ by
    have harg : Continuous fun x : ℝ ↦ (θ + Real.sqrt 2 * x) / τ := by fun_prop
    have hd : ∀ j : ℕ, Continuous fun x : ℝ ↦
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ)) :=
      fun j ↦ (((hsmooth.continuous_iteratedDeriv j (by simp)).comp harg).abs).div_const _
    have hcont : Continuous fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by fun_prop
    exact (integrable_finsetSum _ (hint_k n θ τ hn hτ)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) n) (by positivity))]
        exact hconv_pt n θ τ x)
  refine ⟨⟨hcTLink_pos, hsmooth, hint_f, fun n θ τ hn hτ ↦ ?_⟩, ?_, ?_⟩
  · calc (∫ x : ℝ, (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)))
        ≤ ∫ x : ℝ, ∑ k : Fin K, (|c k| / S) * ((∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| /
              (cTilde k ^ j * (j ! : ℝ))) ^ n *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) :=
          integral_mono (hint_f n θ τ hn hτ) (integrable_finsetSum _ (hint_k n θ τ hn hτ))
            (hconv_pt n θ τ)
      _ = ∑ k : Fin K, (|c k| / S) * ∫ x : ℝ, ((∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j (g k) ((θ + Real.sqrt 2 * x) / τ)| /
              (cTilde k ^ j * (j ! : ℝ))) ^ n *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) := by
          rw [integral_finsetSum _ (hint_k n θ τ hn hτ)]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ∑ k : Fin K, (|c k| / S) * ((cLinkMax * n)! : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (((hLink k).derivBound n θ τ hn hτ).trans (Nat.cast_le.mpr (Nat.factorial_le
              (Nat.mul_le_mul_right n (Finset.le_sup' cLink (Finset.mem_univ k)))))) (hw_nn k)
      _ = ((cLinkMax * n)! : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
  · intro n
    rw [linkL_def]
    refine Real.sSup_le ?_ (div_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (abs_nonneg _) (linkL_nonneg (g k) (hcT_pos k).le n)) hc.le)
    rintro _ ⟨x, hx, rfl⟩
    calc ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))
        ≤ ∑ k : Fin K, (|c k| / S) * linkL (g k) (cTilde k) n :=
          (hsum_pt n x).trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (sum_iteratedDeriv_div_le_linkL (hLink k).smooth (cTilde k) n (abs_le.mpr hx))
            (hw_nn k))
      _ = (∑ k : Fin K, |c k| * linkL (g k) (cTilde k) n) / S := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · intro n τ hbdd
    have hpt_lt : ∀ x : ℝ, 1 ≤ |x| → ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ)))) ≤
        (∑ k : Fin K, |c k| * linkLTilde (g k) (cTilde k) n τ) / S := fun x hx ↦ by
      rw [← Finset.sum_mul]
      calc (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))) *
            Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))
          ≤ ∑ k : Fin K, (|c k| / S) * ((∑ j ∈ Finset.Icc 1 n,
              |iteratedDeriv j (g k) x| / (cTilde k ^ j * (j ! : ℝ))) *
              Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) := by
            refine (mul_le_mul_of_nonneg_right (hsum_pt n x) (Real.exp_pos _).le).trans_eq ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ k : Fin K, (|c k| / S) * linkLTilde (g k) (cTilde k) n τ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (sum_iteratedDeriv_mul_exp_le_linkLTilde (g k) (cTilde k) n τ hx (hbdd k)) (hw_nn k)
        _ = (∑ k : Fin K, |c k| * linkLTilde (g k) (cTilde k) n τ) / S := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    refine ⟨⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hpt_lt x hx⟩, ?_⟩
    rw [linkLTilde_def]
    refine Real.sSup_le ?_ (div_nonneg (Finset.sum_nonneg
      fun k _ ↦ mul_nonneg (abs_nonneg _) (linkLTilde_nonneg (g k) (hcT_pos k).le n τ)) hc.le)
    rintro _ ⟨x, hx, rfl⟩
    exact hpt_lt x hx

/-- Original `lemma:linear-combination` statement with `cTildeLink = (∑ k, |c k|) * max_k cTilde k`
under the normalization condition `1 ≤ ∑ k, |c k|`. -/
theorem lemma_linear_combination_of_one_le {K : ℕ} [NeZero K] {g : Fin K → ℝ → ℝ}
    {cLink : Fin K → ℕ} {cTilde c : Fin K → ℝ}
    (hLink : ∀ k : Fin K, LinkAssumptions (g k) (cLink k) (cTilde k))
    (hc : 1 ≤ ∑ k : Fin K, |c k|) :
    let f : ℝ → ℝ := fun x ↦ ∑ k : Fin K, c k * g k x
    let cLinkMax : ℕ := Finset.univ.sup' Finset.univ_nonempty cLink
    let cTildeLink : ℝ :=
      (∑ k : Fin K, |c k|) * Finset.univ.sup' Finset.univ_nonempty cTilde
    LinkAssumptions f cLinkMax cTildeLink ∧
      (∀ n : ℕ, linkL f cTildeLink n ≤
        (∑ k : Fin K, |c k| * linkL (g k) (cTilde k) n) / (∑ l : Fin K, |c l|)) ∧
      (∀ (n : ℕ) (τ : ℝ),
        (∀ k : Fin K, BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (g k) x| / (cTilde k ^ j * (j ! : ℝ)) *
            Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) →
        BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
            Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) ∧
        linkLTilde f cTildeLink n τ ≤
          (∑ k : Fin K, |c k| * linkLTilde (g k) (cTilde k) n τ) / (∑ l : Fin K, |c l|)) := by
  have h := lemma_linear_combination hLink (by linarith : 0 < ∑ k : Fin K, |c k|)
  simpa only [max_eq_right hc] using h

end Papers.arxiv_2510_07250
