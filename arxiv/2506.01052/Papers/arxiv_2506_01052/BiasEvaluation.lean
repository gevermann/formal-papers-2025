module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01052.BiasBound
public import Papers.arxiv_2506_01052.CrossTerms

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Evaluation of Bias and Variance Sums Under Iterate Bounds

Evaluates the bias sum (`BiasBound.lean`, Appendix F) and the variance bound
sequence (`BiasVariance.lean`, Appendix F) assuming an inductive bound
$\mathbb{E}[\|\theta_m\|_2^2] \le \rho_c^2 \max\{r_\infty^2/\phi_\infty^2, \|\theta^*\|_2^2\}$
for $m < t$, providing the inductive step for Appendix G (`\label{appendix:bounded_iterates}`,
`arxiv.tex`, lines 1562–1640) in Lee and Orabona
(`arXiv:2506.01052v3`).

## Main declarations

* `two_mul_integral_biasSum_le_of_iter`: evaluation of twice the Markovian bias inner-product
  sum under the induction hypothesis on iterates $m < t$.
* `varianceBoundSeq_le_of_iter`: evaluation of $B_{t-1}$ under the induction hypothesis on
  iterates $m < t$.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* Appendix G (`\label{appendix:bounded_iterates}`,
  `arxiv.tex:1562-1640`): `two_mul_integral_biasSum_le_of_iter`, `varianceBoundSeq_le_of_iter`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace Topology ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

private lemma rat_lt_log_three : (1098 / 1000 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 27182818286 / 10000000000 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hb := Real.exp_bound (x := 98 / 1000) (n := 4) (by norm_num) (by norm_num)
  have habs := (abs_sub_le_iff.mp hb).1
  have hsum : (∑ m ∈ range 4, (98 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(98 / 1000 : ℝ)| ^ 4 * ((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * 4) <
      1103 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsplit : (1098 / 1000 : ℝ) = 1 + 98 / 1000 := by norm_num
  rw [hsplit, Real.exp_add]
  have he2 : Real.exp (98 / 1000) < 1103 / 1000 := by linarith
  have he2_nn : 0 ≤ Real.exp (98 / 1000) := (Real.exp_pos _).le
  nlinarith

private lemma rat_lt_log_four : (4 / 3 : ℝ) < Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num; linarith [Real.log_two_gt_d9]

section BiasAndVarianceEval

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ}

private lemma sum_inv_sqrt_range_le (n : ℕ) :
    ∑ k ∈ range n, 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hterm : ∀ k ∈ range n,
      1 / Real.sqrt ((k : ℝ) + 1) ≤
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ)) - 2 * Real.sqrt (k : ℝ) := by
    intro k _; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
      calc _ = Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
        _ = ((k : ℝ) + 1) - (k : ℝ) := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hk_nn]
        _ = 1 := by ring
    push_cast; rw [div_le_iff₀ hs1]; nlinarith
  calc _ ≤ ∑ k ∈ range n, (2 * Real.sqrt (((k + 1 : ℕ) : ℝ)) - 2 * Real.sqrt (k : ℝ)) :=
        sum_le_sum hterm
    _ = 2 * Real.sqrt (n : ℝ) := by
        rw [sum_range_sub (fun m : ℕ ↦ 2 * Real.sqrt (m : ℝ)) n]; simp

private lemma sum_inv_log_sqrt_Icc_le (k : ℕ) :
    ∑ i ∈ Icc 1 k, 1 / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ≤
      2 * Real.sqrt ((k : ℝ) + 1) / Real.log 3 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hreindex :
      ∑ i ∈ Icc 1 k, 1 / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) =
      ∑ j ∈ range k,
        1 / (Real.log (((j + 1 : ℕ) : ℝ) + 2) * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
    sum_nbij' (fun i ↦ i - 1) (fun j ↦ j + 1)
      (fun i hi ↦ by rw [mem_Icc] at hi; rw [mem_range]; omega)
      (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega)
      (fun i hi ↦ by rw [mem_Icc] at hi; omega) (fun _ _ ↦ by omega)
      (fun i hi ↦ by rw [mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1])
  rw [hreindex]
  have hterm : ∀ j ∈ range k,
      1 / (Real.log (((j + 1 : ℕ) : ℝ) + 2) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
      (1 / Real.log 3) * (1 / Real.sqrt ((j : ℝ) + 1)) := by
    intro j _; have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, one_div_mul_one_div]
    exact div_le_div_of_nonneg_left zero_le_one
      (mul_pos hlog3_pos (Real.sqrt_pos.mpr (by linarith)))
      (mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) (by linarith))
        (Real.sqrt_nonneg _))
  calc _ ≤ ∑ j ∈ range k, (1 / Real.log 3) * (1 / Real.sqrt ((j : ℝ) + 1)) := sum_le_sum hterm
    _ = (1 / Real.log 3) * ∑ j ∈ range k, 1 / Real.sqrt ((j : ℝ) + 1) := (mul_sum ..).symm
    _ ≤ (1 / Real.log 3) * (2 * Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          ((sum_inv_sqrt_range_le k).trans
            (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by norm_num)))
          (one_div_nonneg.mpr hlog3_pos.le)
    _ = 2 * Real.sqrt ((k : ℝ) + 1) / Real.log 3 := by ring

private lemma integral_double_sum_inner_pair_le
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {rInf ϕInf c : ℝ} (T : ℕ) (S_k : Finset ℕ) (S_i : ℕ → Finset ℕ)
    (u : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (B : ℝ)
    (hw_nn : ∀ k ∈ S_k, ∀ i ∈ S_i k, 0 ≤ w k i)
    (hpair : ∀ k ∈ S_k, ∀ i ∈ S_i k,
      let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
      let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
      let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
      ∫ ω, (ell ω k * ell ω (i - 1) +
        2 * (ϕInf ^ 2 * ‖θ ω (u k) - θStar‖ * ell ω (i - 1))) ∂μ₀ ≤ B) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
    ∫ ω, ∑ k ∈ S_k, ∑ i ∈ S_i k,
        w k i * (ell ω k * ell ω (i - 1) +
          2 * (ϕInf ^ 2 * ‖θ ω (u k) - θStar‖ * ell ω (i - 1))) ∂μ₀ ≤
      B * ∑ k ∈ S_k, ∑ i ∈ S_i k, w k i := by
  intro μ₀ θ ell
  have hint_i : ∀ k i : ℕ, Integrable (fun ω ↦
      w k i * (ell ω k * ell ω (i - 1) +
        2 * (ϕInf ^ 2 * ‖θ ω (u k) - θStar‖ * ell ω (i - 1)))) μ₀ :=
    fun k i ↦ ((integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k (i - 1)
      (fun x y ↦ tdGradBoundSeq rInf ϕInf x * tdGradBoundSeq rInf ϕInf y)).add
      ((integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T (u k) (i - 1)
        (fun x y ↦ ϕInf ^ 2 * ‖x - θStar‖ * tdGradBoundSeq rInf ϕInf y)).const_mul 2)).const_mul _
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hint_i k i]
  calc ∑ k ∈ S_k, ∫ ω, ∑ i ∈ S_i k, _ ∂μ₀
      = ∑ k ∈ S_k, ∑ i ∈ S_i k, w k i * ∫ ω, _ ∂μ₀ :=
        sum_congr rfl fun k _ ↦ by
          rw [integral_finsetSum _ fun i _ ↦ hint_i k i]
          exact sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ ∑ k ∈ S_k, ∑ i ∈ S_i k, w k i * B :=
        sum_le_sum fun k hk ↦ sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hpair k hk i hi) (hw_nn k hk i hi)
    _ = B * ∑ k ∈ S_k, ∑ i ∈ S_i k, w k i := by
        rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma horizon_log_bounds {T : ℕ} (hT_ge2 : 2 ≤ T) :
    (1098 / 1000 : ℝ) < Real.log 3 ∧ 0 < Real.log 3 ∧
      (4 / 3 : ℝ) < Real.log 4 ∧ 0 < Real.log 4 ∧
      (2 / 3 : ℝ) < Real.log (T : ℝ) ∧ 0 < Real.log (T : ℝ) := by
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
  have hlog3_gt : (1098 / 1000 : ℝ) < Real.log 3 := rat_lt_log_three
  have hlog4_gt : (4 / 3 : ℝ) < Real.log 4 := rat_lt_log_four
  have hlogT_gt : (2 / 3 : ℝ) < Real.log (T : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hT_ge2_r)
  exact ⟨hlog3_gt, by linarith, hlog4_gt, by linarith, hlogT_gt, by linarith⟩

private lemma biasSum_term1_le
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {rInf ϕInf α c : ℝ} (hr_nn : 0 ≤ rInf) (hϕ_pos : 0 < ϕInf) (hc_pos : 0 < c)
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) {T t : ℕ} (hT : IsValidHorizon T α)
    (ht1 : 1 ≤ t) (htT : t ≤ T)
    {R : ℝ} (hR_nn : 0 ≤ R) (hr_le : rInf ≤ R * ϕInf) (hd0_le : ‖θStar‖ ≤ R) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let ut : ℕ := delayHorizon α t
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    2 * (8 * ∫ ω, ‖θ ω 0 - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω 0) *
        Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀) ≤
      (16 / c) * R ^ 2 := by
  intro μ₀ ut θ
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith [one_le_log_of_isValidHorizon hα0 hα1 hT]
  have hut_sqrt : Real.sqrt ((ut : ℝ) + 1) ≤ Real.log (T : ℝ) :=
    (delayHorizon_bounds hα0 hα1 hT ht1 htT).2.1
  have hconst :
      ∫ ω, ‖θ ω 0 - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω 0) *
          Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀ =
        (‖θStar‖ * (rInf * ϕInf)) *
          (Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ))) := by
    simp_rw [θ, tdIterate_zero, zero_sub, norm_neg, tdGradBoundSeq_apply,
      norm_zero, mul_zero, add_zero]
    rw [integral_const, probReal_univ, one_smul]
    ring
  rw [hconst]
  have hprod_le : ‖θStar‖ * (rInf * ϕInf) ≤ R ^ 2 * ϕInf ^ 2 := by
    have h1 : ‖θStar‖ * rInf ≤ R * (R * ϕInf) := mul_le_mul hd0_le hr_le hr_nn hR_nn
    calc ‖θStar‖ * (rInf * ϕInf) = (‖θStar‖ * rInf) * ϕInf := by ring
      _ ≤ (R * (R * ϕInf)) * ϕInf := mul_le_mul_of_nonneg_right h1 hϕ_pos.le
      _ = R ^ 2 * ϕInf ^ 2 := by ring
  have hfrac_le : Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ)) ≤
    1 / (c * ϕInf ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.sqrt ((ut : ℝ) + 1) * (c * ϕInf ^ 2)
        ≤ Real.log (T : ℝ) * (c * ϕInf ^ 2) := mul_le_mul_of_nonneg_right hut_sqrt (by positivity)
      _ = 1 * (c * ϕInf ^ 2 * Real.log (T : ℝ)) := by ring
  have hfrac_nn : 0 ≤ Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ)) := by
    positivity
  calc 2 * (8 * ((‖θStar‖ * (rInf * ϕInf)) *
          (Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ)))))
      = 16 * ((‖θStar‖ * (rInf * ϕInf)) *
          (Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ)))) := by ring
    _ ≤ 16 * ((R ^ 2 * ϕInf ^ 2) * (1 / (c * ϕInf ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hprod_le hfrac_le hfrac_nn (by positivity))
          (by norm_num)
    _ = (16 / c) * R ^ 2 := by field_simp [hc_pos.ne', hϕ_pos.ne']

private lemma biasSum_term2_le
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {rInf ϕInf α c : ℝ} (hϕ_pos : 0 < ϕInf) (hc_pos : 0 < c)
    (hρ_nn : 0 ≤ rhoConst c) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1)
    {T t : ℕ} (hT : IsValidHorizon T α) {R : ℝ}
    (hcross2 : ∀ k' k : ℕ, k' < t → k < t →
      ∫ ω, ϕInf ^ 2 * ‖tdIterate mdp μ ϕ c ϕInf T ω k' - θStar‖ *
        tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k)
        ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) ≤
      R ^ 2 * ϕInf ^ 4 * (1 + 3 * rhoConst c + (5 / 2 : ℝ) * rhoConst c ^ 2)) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let δ : ℝ := c * ϕInf ^ 2
    let ut : ℕ := delayHorizon α t
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    2 * (4 * ∫ ω, ∑ k ∈ Ico (ut + 1) t,
        (‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut))) /
          (δ * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) *
            Real.sqrt (t : ℝ)) ∂μ₀) ≤
      ((12 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c) * R ^ 2 := by
  intro μ₀ δ ut θ
  have hδ_pos : 0 < δ := mul_pos hc_pos (sq_pos_of_pos hϕ_pos)
  have hT_ge2 : 2 ≤ T := two_le_of_isValidHorizon hα0 hα1 hT
  have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := one_le_log_of_isValidHorizon hα0 hα1 hT
  obtain ⟨_, _, hlog4_gt, hlog4_pos, _, hlogT_pos⟩ := horizon_log_bounds hT_ge2
  by_cases hut_lt : ut < t
  · rw [integral_finsetSum _ fun k _ ↦
      integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T (k - ut) (k - ut)
        (fun x y ↦ (‖x - θStar‖ * tdGradBoundSeq rInf ϕInf y) /
          (δ * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) *
            Real.sqrt (t : ℝ)))]
    let B2 : ℝ := R ^ 2 * ϕInf ^ 2 * (1 + 3 * rhoConst c + (5 / 2 : ℝ) * rhoConst c ^ 2)
    have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
    have hterm : ∀ k ∈ Ico (ut + 1) t,
        ∫ ω, (‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut))) /
          (δ * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) *
            Real.sqrt (t : ℝ)) ∂μ₀ ≤
        B2 * (1 / (δ * Real.log (T : ℝ))) *
          (1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ))) := by
      intro k hk; rw [mem_Ico] at hk; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : Real.log ((k : ℝ) + 3) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have h2 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have h3 : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
      have hden_pos : 0 < δ * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
          Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ) := by
        have : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith)
        have : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        positivity
      rw [integral_div, div_le_iff₀ hden_pos]
      have hc2 := hcross2 (k - ut) (k - ut) (by omega) (by omega)
      have hpull :
          ∫ ω, ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut)) ∂μ₀ =
          ϕInf ^ 2 * ∫ ω,
            ‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut)) ∂μ₀ := by
        rw [← integral_const_mul]; congr 1; ext ω; ring
      rw [hpull] at hc2
      have hint_le :
          ∫ ω, ‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut)) ∂μ₀ ≤ B2 :=
        le_of_mul_le_mul_left (hc2.trans_eq (by dsimp [B2]; ring)) (sq_pos_of_pos hϕ_pos)
      calc ∫ ω, ‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut)) ∂μ₀
          ≤ B2 := hint_le
        _ = _ := by field_simp [hδ_pos.ne', hlogT_pos.ne', h1, h2, h3]
    have hid2 : 12 * (B2 / δ) =
        ((12 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c) * R ^ 2 := by
      dsimp [B2, δ]; field_simp [hc_pos.ne', hϕ_pos.ne']; ring
    have hsum_le :
        ∑ k ∈ Ico (ut + 1) t,
          1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ≤
          2 / Real.log 4 :=
      (sum_inv_log_sqrt_le hut_lt).trans (div_le_div_of_nonneg_left (by norm_num)
        hlog4_pos (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ut])))
    have hsum2 :
        ∑ k ∈ Ico (ut + 1) t,
          ∫ ω, (‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut))) /
            (δ * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) *
              Real.sqrt (t : ℝ)) ∂μ₀ ≤
          B2 * (1 / (δ * Real.log (T : ℝ))) * (2 / Real.log 4) :=
      (sum_le_sum hterm).trans
        ((mul_sum ..).symm.trans_le (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
    have h16_4 : 16 / (Real.log (T : ℝ) * Real.log 4) ≤ 12 := by
      rw [div_le_iff₀ (mul_pos hlogT_pos hlog4_pos)]
      nlinarith
    have hfinal := mul_le_mul_of_nonneg_right h16_4 (by positivity : 0 ≤ B2 / δ)
    calc 2 * (4 * ∑ k ∈ Ico (ut + 1) t,
            ∫ ω, (‖θ ω (k - ut) - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω (k - ut))) /
              (δ * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) *
                Real.sqrt (t : ℝ)) ∂μ₀)
        ≤ 2 * (4 * (B2 * (1 / (δ * Real.log (T : ℝ))) * (2 / Real.log 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 (by norm_num)) (by norm_num)
      _ = (16 / (Real.log (T : ℝ) * Real.log 4)) * (B2 / δ) := by ring
      _ ≤ 12 * (B2 / δ) := hfinal
      _ = ((12 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c) * R ^ 2 := hid2
  · push Not at hut_lt
    rw [Ico_eq_empty (by omega)]; simp only [sum_empty, integral_zero, mul_zero]; positivity

private lemma biasSum_term3_le
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {rInf ϕInf α c : ℝ} (hϕ_pos : 0 < ϕInf) (hc_pos : 0 < c)
    {T t : ℕ} (ht1 : 1 ≤ t) (B34 : ℝ) (hB34_nn : 0 ≤ B34)
    (hinner_pair : ∀ (u k i : ℕ), u < t → k < t → i - 1 < t →
      let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
      let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
      let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
      ∫ ω, (ell ω k * ell ω (i - 1) +
        2 * (ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1))) ∂μ₀ ≤ B34) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let δ : ℝ := c * ϕInf ^ 2
    let ut : ℕ := delayHorizon α t
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
    2 * ((2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
      ∫ ω, ∑ k ∈ range (min t (ut + 1)),
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
          (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀) ≤
    (3 * (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2)) * (B34 / δ ^ 2) := by
  intro μ₀ δ ut θ ell
  have hδ_pos : 0 < δ := mul_pos hc_pos (sq_pos_of_pos hϕ_pos)
  have hlog3_gt : (1098 / 1000 : ℝ) < Real.log 3 := rat_lt_log_three
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hsplit_t3 : ∀ ω : ℕ → S,
      ∑ k ∈ range (min t (ut + 1)),
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
          (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) =
      ∑ k ∈ Ico 1 (min t (ut + 1)),
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
          (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) := by
    intro ω
    by_cases hmt : 1 ≤ min t (ut + 1)
    · rw [← sum_range_add_sum_Ico _ hmt, sum_range_one]
      simp
    · have hm0 : min t (ut + 1) = 0 := by omega
      rw [hm0, range_zero, Ico_eq_empty (by omega)]
  simp_rw [hsplit_t3]
  let w3 : ℕ → ℕ → ℝ := fun k i ↦
    1 / (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3) *
      Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ))
  simp_rw [show ∀ ω : ℕ → S,
      ∑ k ∈ Ico 1 (min t (ut + 1)),
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
          (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) =
      ∑ k ∈ Ico 1 (min t (ut + 1)), ∑ i ∈ Icc 1 k,
        w3 k i * (ell ω k * ell ω (i - 1) +
          2 * (ϕInf ^ 2 * ‖θ ω 0 - θStar‖ * ell ω (i - 1))) from
    fun ω ↦ sum_congr rfl fun k _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [w3]; ring]
  have hds := integral_double_sum_inner_pair_le hP s₀ θStar T (Ico 1 (min t (ut + 1)))
    (fun k ↦ Icc 1 k) (fun _ ↦ 0) w3 B34
    (fun k hk i hi ↦ by
      rw [mem_Ico] at hk; rw [mem_Icc] at hi
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log ((i : ℝ) + 2) := Real.log_nonneg (by linarith); dsimp [w3]; positivity)
    (fun k hk i hi ↦ by
      rw [mem_Ico] at hk; rw [mem_Icc] at hi
      exact hinner_pair 0 k i (by omega) (by omega) (by omega))
  have hw_sum : ∑ k ∈ Ico 1 (min t (ut + 1)), ∑ i ∈ Icc 1 k, w3 k i ≤
      (ut : ℝ) * (2 / Real.log 3 ^ 2) := by
    calc _ ≤ ∑ k ∈ Ico 1 (min t (ut + 1)),
            (1 / (Real.sqrt ((k : ℝ) + 1) * Real.log 3)) *
              ∑ i ∈ Icc 1 k, 1 / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) :=
          sum_le_sum fun k _ ↦ by
            rw [mul_sum]; refine sum_le_sum fun i hi ↦ ?_
            rw [mem_Icc] at hi; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
            have hsqk : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
            have hsqi : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hi.1)
            have hlogi : 0 < Real.log ((i : ℝ) + 2) := Real.log_pos (by linarith)
            dsimp [w3]; rw [one_div_mul_one_div]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have h1 := mul_le_mul_of_nonneg_left
              (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ (k : ℝ) + 3))
              hsqk.le
            calc Real.sqrt ((k : ℝ) + 1) * Real.log 3 *
                    (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ))
                ≤ Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3) *
                    (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = _ := by ring
      _ ≤ ∑ _k ∈ Ico 1 (min t (ut + 1)), (2 / Real.log 3 ^ 2) :=
          sum_le_sum fun k _ ↦ by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hsqk : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
            calc _ ≤ (1 / (Real.sqrt ((k : ℝ) + 1) * Real.log 3)) *
                    (2 * Real.sqrt ((k : ℝ) + 1) / Real.log 3) :=
                  mul_le_mul_of_nonneg_left (sum_inv_log_sqrt_Icc_le k) (by positivity)
              _ = 2 / Real.log 3 ^ 2 := by field_simp [hsqk.ne', hlog3_pos.ne']
      _ = (((Ico 1 (min t (ut + 1))).card : ℕ) : ℝ) * (2 / Real.log 3 ^ 2) := by
          simp only [sum_const, nsmul_eq_mul]
      _ ≤ (ut : ℝ) * (2 / Real.log 3 ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast (by omega : min t (ut + 1) - 1 ≤ ut)
  have hc3 : 8 / Real.log 3 ^ 2 ≤ 20 / 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hlog3_pos)]; nlinarith
  have hu_nn : (0 : ℝ) ≤ (ut : ℝ) := Nat.cast_nonneg ut
  have hu32_le : (20 / 3 : ℝ) * (ut : ℝ) ≤ 3 * ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    have hsq_rhs : (3 * ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2)) ^ 2 = 9 * ((ut : ℝ) + 1) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by linarith)]
      norm_num
    have hpoly : (400 / 9 : ℝ) * (ut : ℝ) ^ 2 ≤ 9 * ((ut : ℝ) + 1) ^ 3 := by
      have hid : 9 * ((ut : ℝ) + 1) ^ 3 - (400 / 9 : ℝ) * (ut : ℝ) ^ 2 =
          ((ut : ℝ) * (9 * (ut : ℝ) - 9) ^ 2 + 5 * (ut : ℝ) ^ 2 + 162 * (ut : ℝ) + 81) / 9 := by
        ring
      have hpos : 0 ≤ ((ut : ℝ) * (9 * (ut : ℝ) - 9) ^ 2 + 5 * (ut : ℝ) ^ 2 +
          162 * (ut : ℝ) + 81) / 9 := by positivity
      linarith
    have hsq_le : ((20 / 3 : ℝ) * (ut : ℝ)) ^ 2 ≤ (3 * ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [hsq_rhs]; linarith
    have hrhs_nn : 0 ≤ 3 * ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  have hlog_ut_le : (8 / Real.log 3 ^ 2) * (ut : ℝ) ≤ 3 * ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right hc3 hu_nn).trans hu32_le
  have hδ_sq_eq : c ^ 2 * ϕInf ^ 4 = δ ^ 2 := by dsimp [δ]; ring
  rw [hδ_sq_eq]
  calc 2 * ((2 / (δ ^ 2 * Real.log (T : ℝ) ^ 2)) *
        ∫ ω, ∑ k ∈ Ico 1 (min t (ut + 1)), ∑ i ∈ Icc 1 k,
          w3 k i * (ell ω k * ell ω (i - 1) +
            2 * (ϕInf ^ 2 * ‖θ ω 0 - θStar‖ * ell ω (i - 1))) ∂μ₀)
      ≤ 2 * ((2 / (δ ^ 2 * Real.log (T : ℝ) ^ 2)) * (B34 * ((ut : ℝ) * (2 / Real.log 3 ^ 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (hds.trans (mul_le_mul_of_nonneg_left hw_sum hB34_nn)) (by positivity))
          (by norm_num)
    _ = (((8 / Real.log 3 ^ 2) * (ut : ℝ)) / Real.log (T : ℝ) ^ 2) * (B34 / δ ^ 2) := by ring
    _ ≤ (3 * (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2)) * (B34 / δ ^ 2) := by
        have hdiv : ((8 / Real.log 3 ^ 2) * (ut : ℝ)) / Real.log (T : ℝ) ^ 2 ≤
            3 * (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2) := by
          calc ((8 / Real.log 3 ^ 2) * (ut : ℝ)) / Real.log (T : ℝ) ^ 2
              ≤ (3 * ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2)) / Real.log (T : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hlog_ut_le (sq_nonneg _)
            _ = 3 * (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2) := by ring
        exact mul_le_mul_of_nonneg_right hdiv (div_nonneg hB34_nn (sq_nonneg _))

private lemma biasSum_term4_le
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {rInf ϕInf α c : ℝ} (hϕ_pos : 0 < ϕInf) (hc_pos : 0 < c)
    {T t : ℕ} (B34 : ℝ) (hB34_nn : 0 ≤ B34)
    (hinner_pair : ∀ (u k i : ℕ), u < t → k < t → i - 1 < t →
      let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
      let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
      let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
      ∫ ω, (ell ω k * ell ω (i - 1) +
        2 * (ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1))) ∂μ₀ ≤ B34) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let δ : ℝ := c * ϕInf ^ 2
    let ut : ℕ := delayHorizon α t
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
    2 * ((2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
      ∫ ω, ∑ k ∈ Ico (ut + 1) t,
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖) /
          (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
        ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) ∂μ₀) ≤
    (8 * (((ut : ℝ) + 1) / Real.log (T : ℝ) ^ 2)) * (B34 / δ ^ 2) := by
  intro μ₀ δ ut θ ell
  have hδ_pos : 0 < δ := mul_pos hc_pos (sq_pos_of_pos hϕ_pos)
  have hδ_sq_eq : c ^ 2 * ϕInf ^ 4 = δ ^ 2 := by dsimp [δ]; ring
  rw [hδ_sq_eq]
  by_cases hut_lt : ut < t
  · let w4 : ℕ → ℕ → ℝ := fun k i ↦
      1 / (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
        Real.sqrt ((k : ℝ) + 1) * Real.sqrt (i : ℝ))
    simp_rw [show ∀ ω : ℕ → S,
        ∑ k ∈ Ico (ut + 1) t,
          ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖) /
            (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
          ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) =
        ∑ k ∈ Ico (ut + 1) t, ∑ i ∈ Icc (k - ut + 1) k,
          w4 k i * (ell ω k * ell ω (i - 1) +
            2 * (ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖ * ell ω (i - 1))) from
      fun ω ↦ sum_congr rfl fun k _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [w4]; ring]
    have hds := integral_double_sum_inner_pair_le hP s₀ θStar T (Ico (ut + 1) t)
      (fun k ↦ Icc (k - ut + 1) k) (fun k ↦ k - ut) w4 B34
      (fun k hk i _ ↦ by
        rw [mem_Ico] at hk; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have : (0 : ℝ) ≤ ((k - ut : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
        have : 0 ≤ Real.log ((k - ut : ℕ) + 3) := Real.log_nonneg (by linarith)
        dsimp [w4]; positivity)
      (fun k hk i hi ↦ by
        rw [mem_Ico] at hk; rw [mem_Icc] at hi
        exact hinner_pair (k - ut) k i (by omega) hk.2 (by omega))
    have hw_sum : ∑ k ∈ Ico (ut + 1) t, ∑ i ∈ Icc (k - ut + 1) k, w4 k i ≤
        (ut : ℝ) * (2 / Real.log 3) := by
      calc _ ≤ ∑ k ∈ Ico (ut + 1) t, (ut : ℝ) *
              (1 / (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
                Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k - ut : ℕ) + 1))) :=
            sum_le_sum fun k hk ↦ by
              rw [mem_Ico] at hk; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hku_nn : (0 : ℝ) ≤ ((k - ut : ℕ) : ℝ) := Nat.cast_nonneg _
              have : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith)
              have : 0 < Real.log ((k - ut : ℕ) + 3) := Real.log_pos (by linarith)
              have : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
              have : 0 < Real.sqrt ((k - ut : ℕ) + 1) := Real.sqrt_pos.mpr (by linarith)
              have hcard : (((Icc (k - ut + 1) k).card : ℕ) : ℝ) ≤ (ut : ℝ) := by
                rw [Nat.card_Icc]; exact_mod_cast (show k + 1 - (k - ut + 1) ≤ ut by omega)
              calc _ ≤ ∑ _i ∈ Icc (k - ut + 1) k,
                      1 / (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
                        Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k - ut : ℕ) + 1)) :=
                    sum_le_sum fun i hi ↦ by
                      rw [mem_Icc] at hi
                      have hi_ge : ((k - ut : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi.1
                      dsimp [w4]; exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi_ge) (by positivity))
                _ = (((Icc (k - ut + 1) k).card : ℕ) : ℝ) * _ := by simp [nsmul_eq_mul]
                _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (ut : ℝ) * ∑ k ∈ Ico (ut + 1) t,
              1 / (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
                Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k - ut : ℕ) + 1)) := (mul_sum ..).symm
        _ ≤ (ut : ℝ) * (2 / Real.log 3) :=
            mul_le_mul_of_nonneg_left (sum_inv_log_sq_sqrt_le hut_lt) (by positivity)
    have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by linarith [rat_lt_log_three]
    have hc4 : 8 / Real.log 3 ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hu_le : (ut : ℝ) ≤ (ut : ℝ) + 1 := by linarith
    have hcoeff_le : (8 / Real.log 3) * ((ut : ℝ) / Real.log (T : ℝ) ^ 2) ≤
        8 * (((ut : ℝ) + 1) / Real.log (T : ℝ) ^ 2) :=
      mul_le_mul hc4 (div_le_div_of_nonneg_right hu_le (sq_nonneg _)) (by positivity) (by norm_num)
    calc 2 * ((2 / (δ ^ 2 * Real.log (T : ℝ) ^ 2)) *
          ∫ ω, ∑ k ∈ Ico (ut + 1) t, ∑ i ∈ Icc (k - ut + 1) k,
            w4 k i * (ell ω k * ell ω (i - 1) +
              2 * (ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖ * ell ω (i - 1))) ∂μ₀)
        ≤ 2 * ((2 / (δ ^ 2 * Real.log (T : ℝ) ^ 2)) * (B34 * ((ut : ℝ) * (2 / Real.log 3)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (hds.trans (mul_le_mul_of_nonneg_left hw_sum hB34_nn)) (by positivity))
            (by norm_num)
      _ = ((8 / Real.log 3) * ((ut : ℝ) / Real.log (T : ℝ) ^ 2)) * (B34 / δ ^ 2) := by ring
      _ ≤ (8 * (((ut : ℝ) + 1) / Real.log (T : ℝ) ^ 2)) * (B34 / δ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_le (div_nonneg hB34_nn (sq_nonneg _))
  · push Not at hut_lt
    rw [Ico_eq_empty (by omega)]; simp only [sum_empty, integral_zero, mul_zero]; positivity

/-- Evaluation of twice the Markovian bias inner-product sum under the inductive second-moment
bound on iterates $m < t$ (`arxiv.tex`, lines 1584–1625).
-/
lemma two_mul_integral_biasSum_le_of_iter
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hc : 15 + 18 * Real.sqrt 2 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    (θStar : EuclideanSpace ℝ (Fin d)) {T t : ℕ} (hT : IsValidHorizon T α)
    (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hiter : ∀ m < t, ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω m‖ ^ 2
      ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) ≤
      rhoConst c ^ 2 * max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    2 * ∫ ω, ∑ k ∈ range t,
        tdStepsize c ϕInf T k *
          inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω)
            (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) ∂μ₀ ≤
      ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
        (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) *
        max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := by
  intro μ₀
  let δ : ℝ := c * ϕInf ^ 2
  let ut : ℕ := delayHorizon α t
  let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
  let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hα0_pos : 0 < α := by linarith
  have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
  have hδ_pos : 0 < δ := mul_pos hc_pos (sq_pos_of_pos hϕ_pos)
  have hT_ge2 : 2 ≤ T := two_le_of_isValidHorizon hα0 hα1 hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith [one_le_log_of_isValidHorizon hα0 hα1 hT]
  have hub := delayHorizon_bounds hα0 hα1 hT ht1 htT
  have hr_nn : 0 ≤ rInf := (isRewardBounded_def mdp μ rInf ▸ hr).1
  obtain ⟨hM_nn, hr_le, hd0_le⟩ := scale_bounds hϕ_pos θStar
  set M : ℝ := max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)
  set R : ℝ := Real.sqrt M
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg M
  have hR_sq : R ^ 2 = M := Real.sq_sqrt hM_nn
  have hm_norm : ∀ m < t, ∫ ω, ‖θ ω m‖ ∂μ₀ ≤ rhoConst c * R :=
    fun m hm ↦ integral_norm_le_rho_sqrt mdp μ hP s₀ ϕ c ϕInf T m hρ_pos.le hM_nn (hiter m hm)
  have hm_sq : ∀ m < t, ∫ ω, ‖θ ω m‖ ^ 2 ∂μ₀ ≤ rhoConst c ^ 2 * R ^ 2 :=
    fun m hm ↦ by rw [hR_sq]; exact hiter m hm
  have hcross2 : ∀ k' k : ℕ, k' < t → k < t →
      ∫ ω, ϕInf ^ 2 * ‖θ ω k' - θStar‖ * ell ω k ∂μ₀ ≤
      R ^ 2 * ϕInf ^ 4 * (1 + 3 * rhoConst c + (5 / 2 : ℝ) * rhoConst c ^ 2) := by
    intro k' k hk' hk
    have h := integral_distStar_mul_tdGradBoundSeq_le mdp μ hP s₀ ϕ θStar rInf ϕInf c T k' k
    dsimp only [μ₀, ell, θ] at h ⊢
    have h1 : (ϕInf ^ 4 * ‖θStar‖ ^ 2 + rInf ^ 2 * ϕInf ^ 2) / 2 ≤ R ^ 2 * ϕInf ^ 4 := by
      have := sq_le_sq' (by linarith [norm_nonneg θStar]) hd0_le
      have := sq_le_sq' (by linarith [mul_nonneg hR_nn hϕ_pos.le]) hr_le
      nlinarith [sq_nonneg ϕInf, sq_nonneg (ϕInf ^ 2)]
    have h2 : 2 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ ≤
        2 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity))
        (hm_norm k hk) (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have h3 : 2 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ ≤
        2 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (hm_sq k hk) (by positivity)
    have h4 : ϕInf ^ 4 * ‖θStar‖ * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k'‖ ∂μ₀ ≤
        ϕInf ^ 4 * R * (rhoConst c * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd0_le (by positivity))
        (hm_norm k' hk') (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have h5 : (ϕInf ^ 4 / 2) * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k'‖ ^ 2 ∂μ₀ ≤
        (ϕInf ^ 4 / 2) * (rhoConst c ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (hm_sq k' hk') (by positivity)
    have hid : R ^ 2 * ϕInf ^ 4 + 2 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) +
        2 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) + ϕInf ^ 4 * R * (rhoConst c * R) +
        (ϕInf ^ 4 / 2) * (rhoConst c ^ 2 * R ^ 2) =
        R ^ 2 * ϕInf ^ 4 * (1 + 3 * rhoConst c + (5 / 2 : ℝ) * rhoConst c ^ 2) := by ring
    linarith
  let B34 : ℝ := R ^ 2 * ϕInf ^ 4 * (3 + 10 * rhoConst c + 9 * rhoConst c ^ 2)
  have hB34_nn : 0 ≤ B34 := by dsimp [B34]; positivity
  have hinner_pair : ∀ (u k i : ℕ), u < t → k < t → i - 1 < t →
      ∫ ω, (ell ω k * ell ω (i - 1) + 2 * (ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1))) ∂μ₀ ≤
        B34 := by
    intro u k i hu hk hi1
    have hint_a := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k (i - 1)
      (fun x y ↦ tdGradBoundSeq rInf ϕInf x * tdGradBoundSeq rInf ϕInf y)
    have hint_b := (integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T u (i - 1)
      (fun x y ↦ ϕInf ^ 2 * ‖x - θStar‖ * tdGradBoundSeq rInf ϕInf y)).const_mul 2
    have hadd_int :
        ∫ ω, (ell ω k * ell ω (i - 1) + 2 * (ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1))) ∂μ₀ =
        ∫ ω, ell ω k * ell ω (i - 1) ∂μ₀ +
          2 * ∫ ω, ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1) ∂μ₀ := by
      calc ∫ ω, (ell ω k * ell ω (i - 1) +
              2 * (ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1))) ∂μ₀
          = ∫ ω, ell ω k * ell ω (i - 1) ∂μ₀ +
              ∫ ω, 2 * (ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1)) ∂μ₀ :=
            integral_add hint_a hint_b
        _ = ∫ ω, ell ω k * ell ω (i - 1) ∂μ₀ +
              2 * ∫ ω, ϕInf ^ 2 * ‖θ ω u - θStar‖ * ell ω (i - 1) ∂μ₀ := by
            rw [integral_const_mul]
    rw [hadd_int]
    have hc1 := integral_tdGradBoundSeq_mul_le mdp μ hP s₀ ϕ rInf ϕInf c T k (i - 1)
    dsimp only [μ₀, ell, θ] at hc1 ⊢
    have h1 : rInf ^ 2 * ϕInf ^ 2 ≤ R ^ 2 * ϕInf ^ 4 := by
      have := sq_le_sq' (by linarith [mul_nonneg hR_nn hϕ_pos.le]) hr_le; nlinarith [sq_nonneg ϕInf]
    have h2 : 2 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω (i - 1)‖ ∂μ₀ ≤
        2 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity))
        (hm_norm (i - 1) hi1) (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have h3 : 2 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ ≤
        2 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity))
        (hm_norm k hk) (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have h4 : 2 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω (i - 1)‖ ^ 2 ∂μ₀ ≤
        2 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (hm_sq (i - 1) hi1) (by positivity)
    have h5 : 2 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ ≤
        2 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (hm_sq k hk) (by positivity)
    have hc2 := hcross2 u (i - 1) hu hi1
    dsimp only [μ₀, ell, θ] at hc2
    have hid : R ^ 2 * ϕInf ^ 4 + 2 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) +
        2 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) +
        2 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) + 2 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) +
        2 * (R ^ 2 * ϕInf ^ 4 * (1 + 3 * rhoConst c + (5 / 2 : ℝ) * rhoConst c ^ 2)) =
        B34 := by dsimp [B34]; ring
    linarith
  have hbias := integral_biasSum_le hmdp hP s₀ hπ_prob hr hϕ_pos hϕ_bd hC hα0_pos hα1 hc_pos
    hmix θStar hT_ge2 (t := t)
  dsimp only at hbias
  have ht1_bd := biasSum_term1_le hP s₀ (ϕ := ϕ) θStar hr_nn hϕ_pos hc_pos hα0 hα1 hT
    ht1 htT hR_nn hr_le hd0_le
  have ht2_bd := biasSum_term2_le hP s₀ (ϕ := ϕ) θStar hϕ_pos hc_pos hρ_pos.le hα0 hα1 hT
    hcross2
  have ht3_bd := biasSum_term3_le hP s₀ (ϕ := ϕ) θStar hϕ_pos hc_pos ht1
    (α := α) B34 hB34_nn hinner_pair
  have ht4_bd := biasSum_term4_le hP s₀ (ϕ := ϕ) θStar hϕ_pos hc_pos
    (α := α) B34 hB34_nn hinner_pair
  dsimp only [μ₀, δ, ut, θ, ell] at ht1_bd ht2_bd ht3_bd ht4_bd
  have hlogT_sq_pos : 0 < Real.log (T : ℝ) ^ 2 := sq_pos_of_pos hlogT_pos
  have hratio32 : ((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2 ≤ 1 :=
    (div_le_one hlogT_sq_pos).mpr hub.1
  have hratio1 : ((ut : ℝ) + 1) / Real.log (T : ℝ) ^ 2 ≤ 1 :=
    (div_le_one hlogT_sq_pos).mpr hub.2.2.1
  have hB3_eq : 3 * (B34 / (c * ϕInf ^ 2) ^ 2) =
      ((9 + 30 * rhoConst c + 27 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by
    dsimp [B34]; field_simp [hc_pos.ne', hϕ_pos.ne']; ring
  have hB4_eq : 8 * (B34 / (c * ϕInf ^ 2) ^ 2) =
      ((24 + 80 * rhoConst c + 72 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by
    dsimp [B34]; field_simp [hc_pos.ne', hϕ_pos.ne']; ring
  have ht3_final :
      (3 * (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2)) *
          (B34 / (c * ϕInf ^ 2) ^ 2) ≤
        ((9 + 30 * rhoConst c + 27 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by
    calc (3 * (((ut : ℝ) + 1) ^ ((3 : ℝ) / 2) / Real.log (T : ℝ) ^ 2)) *
          (B34 / (c * ϕInf ^ 2) ^ 2)
        ≤ (3 * 1) * (B34 / (c * ϕInf ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio32 (by norm_num))
            (by positivity)
      _ = ((9 + 30 * rhoConst c + 27 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by
          rw [mul_one, hB3_eq]
  have ht4_final :
      (8 * (((ut : ℝ) + 1) / Real.log (T : ℝ) ^ 2)) * (B34 / (c * ϕInf ^ 2) ^ 2) ≤
        ((24 + 80 * rhoConst c + 72 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by
    calc (8 * (((ut : ℝ) + 1) / Real.log (T : ℝ) ^ 2)) * (B34 / (c * ϕInf ^ 2) ^ 2)
        ≤ (8 * 1) * (B34 / (c * ϕInf ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio1 (by norm_num))
            (by positivity)
      _ = ((24 + 80 * rhoConst c + 72 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by
          rw [mul_one, hB4_eq]
  have h12 : (16 / c) * R ^ 2 + ((12 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c) * R ^ 2 =
      ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c) * R ^ 2 := by ring
  have h34 : ((9 + 30 * rhoConst c + 27 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 +
      ((24 + 80 * rhoConst c + 72 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 =
      ((33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) * R ^ 2 := by ring
  rw [← hR_sq]
  linarith

/-- Evaluation of the variance envelope $B_{t-1}$ under the inductive second-moment bound on
iterates $m < t$ (`arxiv.tex`,
lines 1587, 1615, 1623). -/
lemma varianceBoundSeq_le_of_iter
    {mdp : DiscountedMDP S A}
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {rInf ϕInf c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (hϕ_pos : 0 < ϕInf)
    (hc : 15 + 18 * Real.sqrt 2 < c)
    (θStar : EuclideanSpace ℝ (Fin d)) {T t : ℕ} (hT : 2 ≤ T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hiter : ∀ m < t, ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω m‖ ^ 2
      ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) ≤
      rhoConst c ^ 2 * max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)) :
    varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t ≤
      ((8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2) *
        max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := by
  let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
  have hr_nn : 0 ≤ rInf := (isRewardBounded_def mdp μ rInf ▸ hr).1
  obtain ⟨hM_nn, hr_le, _⟩ := scale_bounds hϕ_pos θStar
  set M : ℝ := max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)
  set R : ℝ := Real.sqrt M
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg M
  have hR_sq : R ^ 2 = M := Real.sq_sqrt hM_nn
  let Bnum : ℝ := R ^ 2 * ϕInf ^ 4 * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2)
  have hterm : ∀ k ∈ range t,
      (rInf ^ 2 * ϕInf ^ 2 + 4 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ +
        4 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀) /
      (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) ≤
      Bnum * (1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) := by
    intro k hk; rw [mem_range] at hk; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlogk_pos : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith)
    have hn1 := integral_norm_le_rho_sqrt mdp μ hP s₀ ϕ c ϕInf T k hρ_pos.le hM_nn (hiter k hk)
    have hn2 : ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ ≤ rhoConst c ^ 2 * R ^ 2 := by
      rw [hR_sq]; exact hiter k hk
    have ha : rInf ^ 2 * ϕInf ^ 2 ≤ R ^ 2 * ϕInf ^ 4 := by
      have := sq_le_sq' (by linarith [mul_nonneg hR_nn hϕ_pos.le]) hr_le
      nlinarith [sq_nonneg ϕInf]
    have hb : 4 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ ≤
        4 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity))
        hn1 (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have hc2 : 4 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ ≤
        4 * ϕInf ^ 4 * (rhoConst c ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    rw [mul_one_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp [Bnum]
    linarith [show 4 * (R * ϕInf) * ϕInf ^ 3 * (rhoConst c * R) =
        4 * R ^ 2 * ϕInf ^ 4 * rhoConst c by ring]
  have hsum_nn :
      0 ≤ ∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) :=
    sum_nonneg fun k _ ↦ by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
      positivity
  have hinv_le :
      (∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) /
        Real.log (T : ℝ) ^ 2 ≤ 8 / 3 := by
    rcases eq_or_lt_of_le hT with hT2 | hT_lt
    · have hT2r : (T : ℝ) = 2 := by exact_mod_cast hT2.symm
      have hlog2_sq : (4 / 9 : ℝ) ≤ Real.log (T : ℝ) ^ 2 := by
        rw [hT2r]
        nlinarith [(by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) < Real.log 2)]
      have hterm_nn : ∀ k ∈ range 2,
          0 ≤ 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) := fun k _ ↦ by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
        positivity
      have hsub :
          ∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) ≤
            ∑ k ∈ range 2, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k hk _ ↦ hterm_nn k hk
      have h2sum :
          ∑ k ∈ range 2, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) =
            1 / Real.log 3 ^ 2 + 1 / (Real.log 4 ^ 2 * 2) := by
        rw [sum_range_succ, sum_range_one]
        norm_num
      have h0 : 1 / Real.log 3 ^ 2 ≤ 1 / (1098 / 1000 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (sq_le_sq' (by linarith [rat_lt_log_three]) rat_lt_log_three.le)
      have h1 : 1 / (Real.log 4 ^ 2 * 2) ≤ 1 / ((4 / 3 : ℝ) ^ 2 * 2) :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [rat_lt_log_four]) rat_lt_log_four.le) (by norm_num))
      have hsum_num :
          ∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) ≤
            1 / (1098 / 1000 : ℝ) ^ 2 + 1 / ((4 / 3 : ℝ) ^ 2 * 2) := by
        linarith
      calc (∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) /
            Real.log (T : ℝ) ^ 2
          ≤ (1 / (1098 / 1000 : ℝ) ^ 2 + 1 / ((4 / 3 : ℝ) ^ 2 * 2)) / (4 / 9 : ℝ) :=
            div_le_div₀ (by positivity) hsum_num (by norm_num) hlog2_sq
        _ ≤ 8 / 3 := by norm_num
    · have hT_ge3_r : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_lt
      have hlogT_gt1 : 1 < Real.log (T : ℝ) :=
        lt_trans (by norm_num : (1 : ℝ) < 1098 / 1000)
          (rat_lt_log_three.trans_le (Real.log_le_log (by norm_num) hT_ge3_r))
      have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) ^ 2 := by nlinarith
      have hsum_le :
          ∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) ≤ 8 / 3 := by
        obtain ⟨h1, h2, h3⟩ := sum_inv_log_sq_mul_le ht1; linarith
      calc (∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) /
            Real.log (T : ℝ) ^ 2
          ≤ (8 / 3) / 1 := div_le_div₀ (by positivity) hsum_le (by norm_num) hlogT_ge1
        _ = 8 / 3 := by norm_num
  rw [varianceBoundSeq_def]
  dsimp only
  calc (1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2)) * ∑ k ∈ range t, _
      ≤ (1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2)) *
          (Bnum * ∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum hterm).trans_eq (mul_sum ..).symm) (by positivity)
    _ = (1 / (c * ϕInf ^ 2) ^ 2) *
          (Bnum * ((∑ k ∈ range t, 1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) /
            Real.log (T : ℝ) ^ 2)) := by ring
    _ ≤ (1 / (c * ϕInf ^ 2) ^ 2) * (Bnum * (8 / 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv_le (by dsimp [Bnum]; positivity)) (by positivity)
    _ = ((8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2) * M := by
        dsimp [Bnum]; rw [← hR_sq]; field_simp [hc_pos.ne', hϕ_pos.ne']

end BiasAndVarianceEval

end Papers.arxiv_2506_01052
