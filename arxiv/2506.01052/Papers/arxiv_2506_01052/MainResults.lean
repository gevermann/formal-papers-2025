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

public import Papers.arxiv_2506_01052.BiasEvaluation
public import Papers.arxiv_2506_01052.Curvature

import Mathlib.Analysis.Convex.Combination

/-!
# Bounded Iterates and $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Convergence of Projection-Free TD(0)

Completes the formalization of Lee and Orabona (`arXiv:2506.01052v3`) under standard Lean axioms:
* Non-asymptotic iterate boundedness $\mathbb{E}[\|\theta_t\|_2^2] \le
  \rho_c^2 \max\{r_\infty^2/\phi_\infty^2, \|\theta^*\|_2^2\}$ for all $t \le T$
  (`arxiv.tex`), building on
  `CrossTerms.lean`, `BiasEvaluation.lean`, and `TechnicalLemmas.lean`
  (which exports `strictAntiOn_rhoConst`, `tendsto_rhoConst_atTop`, `tendsto_rhoConst_nhdsGT`,
  and `rhoConst_isBigO_inv_sub`).
* Non-asymptotic bias and variance sum bounds under iterate boundedness (`arxiv.tex`).
* Explicit $\widetilde{\mathcal{O}}(c \rho_c^2 \max\{r_\infty^2, \phi_\infty^2 \|\theta^*\|_2^2\}
  / \sqrt{T})$ potential convergence rate for $\bar{\theta}_T$ (`arxiv.tex`).

## Main declarations

* `integral_tdIterate_sq_le`: `\label{thm:stability}` and `\label{thm:bounded_iterates_formal}`.
* `integral_biasSum_bounded_le`, `integral_sq_sums_bounded_le`: bias and variance sum bounds.
* `integral_tdPotential_tdAvgIterate_le`, `integral_tdPotential_tdAvgIterate_le_rhoSq`:
  `\label{cor:rate}`.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* `\label{thm:stability}` (`arxiv.tex:467-476`), `\label{thm:bounded_iterates_formal}`
  (`arxiv.tex:1565-1676`): `integral_tdIterate_sq_le`, `integral_biasSum_bounded_le`,
  `integral_sq_sums_bounded_le`.
* `\label{cor:rate}` (`arxiv.tex:479, 854-874, 900-920`): `integral_tdPotential_tdAvgIterate_le`,
  `integral_tdPotential_tdAvgIterate_le_rhoSq`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Bounded Iterates (`thm:stability`) and Convergence (`cor:rate`) -/

section BoundedIteratesAndConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ}

private lemma integral_distStar_sq_add_two_pot_sum_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    (s₀ : S) {π : S → ℝ} (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    (ϕ : S → EuclideanSpace ℝ (Fin d))
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    {c ϕInf : ℝ} (hc : 0 < c) (hϕ_pos : 0 < ϕInf) {T : ℕ} (hT : 2 ≤ T) (t : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) (isStochasticMatrix_inducedMatrix hmdp hμ) s₀
    let θ := fun ω k ↦ tdIterate mdp μ ϕ c ϕInf T ω k
    ∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀ +
      2 * ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ ≤
    ‖θStar‖ ^ 2 +
      2 * ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ +
      ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ := by
  intro μ₀ θ
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hstep : ∀ (k : ℕ) (ω : ℕ → S),
      (‖θ ω (k + 1) - θStar‖ ^ 2 - ‖θ ω k - θStar‖ ^ 2) +
        2 * (tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k)) =
      2 * (tdStepsize c ϕInf T k *
          inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω) (θ ω k - θStar)) +
        2 * (tdStepsize c ϕInf T k * inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar)) +
        tdStepsize c ϕInf T k ^ 2 * ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 := by
    intro k ω
    have hsucc : θ ω (k + 1) - θStar =
        (θ ω k - θStar) +
          tdStepsize c ϕInf T k • tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) := by
      dsimp [θ]; rw [tdIterate_succ]; abel
    have hgs := gradient_splitting hP hπ_stat ϕ hθStar (θ ω k)
    rw [tdPotential_self, sub_zero, inner_neg_left] at hgs
    have hη_ne : tdStepsize c ϕInf T k ≠ 0 := by
      rw [tdStepsize_apply]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
      have : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith); positivity
    have hg_split := smul_right_injective _ hη_ne
      (add_left_cancel ((tdIterate_succ mdp μ ϕ c ϕInf T ω k).symm.trans
        (tdIterate_succ_decomp mdp μ π ϕ c ϕInf T k ω)))
    have hinner : inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))) (θ ω k - θStar) =
        inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω) (θ ω k - θStar) +
          inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) -
          tdPotential mdp μ π ϕ θStar (θ ω k) := by
      rw [hg_split, inner_add_left, inner_add_left]; linarith
    have hns : ‖tdStepsize c ϕInf T k • tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 =
        tdStepsize c ϕInf T k ^ 2 * ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsucc, norm_add_sq_real, inner_smul_right, hns, real_inner_comm _ (θ ω k - θStar), hinner]
    ring
  have hsum_ω : ∀ ω : ℕ → S,
      (‖θ ω t - θStar‖ ^ 2 - ‖θStar‖ ^ 2) +
        2 * ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) =
      2 * martingaleSum mdp μ ϕ θStar c ϕInf T t ω +
        2 * ∑ k ∈ range t, tdStepsize c ϕInf T k *
          inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) +
        ∑ k ∈ range t,
          tdStepsize c ϕInf T k ^ 2 * ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 := by
    intro ω
    have htele : ∑ k ∈ range t, (‖θ ω (k + 1) - θStar‖ ^ 2 - ‖θ ω k - θStar‖ ^ 2) =
        ‖θ ω t - θStar‖ ^ 2 - ‖θStar‖ ^ 2 := by
      rw [sum_range_sub (fun m ↦ ‖θ ω m - θStar‖ ^ 2) t]; simp [θ]
    rw [← htele, mul_sum, ← sum_add_distrib]
    simp_rw [hstep, sum_add_distrib, ← mul_sum, martingaleSum_apply]
    dsimp [θ]
  have hint_dt := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T t t (fun x _ ↦ ‖x - θStar‖ ^ 2)
  have hint_pot : Integrable (fun ω ↦
      ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k)) μ₀ :=
    integrable_finsetSum _ fun k _ ↦
      integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k k
        (fun x _ ↦ tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar x)
  have hp_cast : ∀ (k : ℕ) (ω : ℕ → S),
      (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
    fun _ _ ↦ by ext i; simp
  have hint_mart : Integrable (martingaleSum mdp μ ϕ θStar c ϕInf T t) μ₀ := by
    rw [show martingaleSum mdp μ ϕ θStar c ϕInf T t = fun ω ↦ ∑ k ∈ range t,
        tdStepsize c ϕInf T k * inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω) (θ ω k - θStar) from
      funext fun ω ↦ by simp [θ]]
    refine integrable_finsetSum _ fun k _ ↦ integrable_traj_fn hP s₀ (k := k + 1)
      (fun w ↦ let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
        tdStepsize c ϕInf T k * inner ℝ (tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc,
          w (Fin.last (k + 1))) - condSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc)) (θk - θStar)) _
      fun ω ↦ by
        dsimp [θ]; rw [tdMartingaleDiff_apply, tdIterate_eq_tdIteratePrefix, hp_cast]; simp
  have hint_bias : Integrable (fun ω ↦ ∑ k ∈ range t,
      tdStepsize c ϕInf T k * inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar)) μ₀ :=
    integrable_finsetSum _ fun k _ ↦ integrable_traj_fn hP s₀ (k := k)
      (fun w ↦ let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k w
        tdStepsize c ϕInf T k * inner ℝ (condSemiGrad mdp μ ϕ θk (w (Fin.last k)) -
          stationarySemiGrad mdp μ π ϕ θk) (θk - θStar)) _
      fun ω ↦ by dsimp [θ]; rw [tdBiasVec_apply, tdIterate_eq_tdIteratePrefix]; simp
  have hint_g : Integrable (fun ω ↦ ∑ k ∈ range t,
      tdStepsize c ϕInf T k ^ 2 * ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2) μ₀ :=
    integrable_finsetSum _ fun k _ ↦ integrable_traj_fn hP s₀ (k := k + 1)
      (fun w ↦ let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
        tdStepsize c ϕInf T k ^ 2 * ‖tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc,
          w (Fin.last (k + 1)))‖ ^ 2) _
      fun ω ↦ by dsimp [θ]; rw [tdIterate_eq_tdIteratePrefix, hp_cast]; simp
  have hlhs_eq : ∫ ω, ((‖θ ω t - θStar‖ ^ 2 - ‖θStar‖ ^ 2) +
      2 * ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k)) ∂μ₀ =
    (∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀ - ‖θStar‖ ^ 2) +
      2 * ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ := by
    calc ∫ ω, ((‖θ ω t - θStar‖ ^ 2 - ‖θStar‖ ^ 2) +
          2 * ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k)) ∂μ₀
        = ∫ ω, (‖θ ω t - θStar‖ ^ 2 - ‖θStar‖ ^ 2) ∂μ₀ +
            ∫ ω, 2 * ∑ k ∈ range t,
              tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ :=
          integral_add (hint_dt.sub (integrable_const _)) (hint_pot.const_mul 2)
      _ = (∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀ - ∫ _, (‖θStar‖ ^ 2 : ℝ) ∂μ₀) +
            2 * ∫ ω, ∑ k ∈ range t,
              tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ := by
          rw [integral_sub hint_dt (integrable_const _), integral_const_mul]
      _ = (∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀ - ‖θStar‖ ^ 2) +
            2 * ∫ ω, ∑ k ∈ range t,
              tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ := by
          rw [integral_const, probReal_univ, one_smul]
  have hrhs_eq : ∫ ω, (2 * martingaleSum mdp μ ϕ θStar c ϕInf T t ω +
      2 * ∑ k ∈ range t, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) +
      ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2) ∂μ₀ =
    2 * ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ +
      ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ := by
    calc ∫ ω, (2 * martingaleSum mdp μ ϕ θStar c ϕInf T t ω +
          2 * ∑ k ∈ range t, tdStepsize c ϕInf T k *
            inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) +
          ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
            ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2) ∂μ₀
        = ∫ ω, (2 * martingaleSum mdp μ ϕ θStar c ϕInf T t ω +
            2 * ∑ k ∈ range t, tdStepsize c ϕInf T k *
              inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar)) ∂μ₀ +
          ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
            ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ :=
          integral_add ((hint_mart.const_mul 2).add (hint_bias.const_mul 2)) hint_g
      _ = (∫ ω, 2 * martingaleSum mdp μ ϕ θStar c ϕInf T t ω ∂μ₀ +
            ∫ ω, 2 * ∑ k ∈ range t, tdStepsize c ϕInf T k *
              inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀) +
          ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
            ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ := by
          rw [integral_add (hint_mart.const_mul 2) (hint_bias.const_mul 2)]
      _ = 2 * ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k *
            inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ +
          ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
            ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ := by
          rw [integral_const_mul, integral_const_mul, integral_martingaleSum_eq_zero,
            mul_zero, zero_add]
  have hint_eq : ∫ ω, ((‖θ ω t - θStar‖ ^ 2 - ‖θStar‖ ^ 2) +
      2 * ∑ k ∈ range t, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k)) ∂μ₀ =
    ∫ ω, (2 * martingaleSum mdp μ ϕ θStar c ϕInf T t ω +
      2 * ∑ k ∈ range t, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) +
      ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1))‖ ^ 2) ∂μ₀ := congrArg _ (funext hsum_ω)
  rw [hlhs_eq, hrhs_eq] at hint_eq
  linarith

private lemma cConv_le_rhoConst_sq {c : ℝ} (hc : 15 + 18 * Real.sqrt 2 < c) :
    1 + ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
        (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) +
      (8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2 ≤
    rhoConst c ^ 2 := by
  obtain ⟨hρ_gt2, hfp⟩ := rhoConst_gt_two_and_fixedPoint hc
  have hρ_pos : 0 < rhoConst c := by linarith
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  let K0 : ℝ := 1 + (28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
    (114 + 434 * rhoConst c + 423 * rhoConst c ^ 2) / c ^ 2
  have hK0_nn : 0 ≤ K0 := by dsimp [K0]; positivity
  have hle_K0 :
      1 + ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
          (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) +
        (8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2 ≤ K0 := by
    have hnum : (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) +
        (8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) ≤
        114 + 434 * rhoConst c + 423 * rhoConst c ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg c)
    dsimp only [K0]
    linarith [add_div (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2)
      ((8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2)) (c ^ 2)]
  have hsqrt_le : Real.sqrt K0 ≤ rhoConst c - 1 := by dsimp only [K0]; linarith
  have hK0_le_sq : K0 ≤ (rhoConst c - 1) ^ 2 := by
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg K0]) hsqrt_le
    rwa [Real.sq_sqrt hK0_nn] at hsq
  nlinarith

/-- Non-asymptotic iterate boundedness (`arxiv.tex`): for $c > 15 + 18\sqrt{2}$, a valid horizon
$T$ with
$\alpha \in [1/2, 1)$ and $C \le 2$, and every $t \le T$,
$\mathbb{E}[\|\theta_t\|_2^2] \le \rho_c^2 \max\{r_\infty^2/\phi_\infty^2, \|\theta^*\|_2^2\}$. -/
theorem integral_tdIterate_sq_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hc : 15 + 18 * Real.sqrt 2 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    {T t : ℕ} (hT : IsValidHorizon T α) (ht : t ≤ T) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) (isStochasticMatrix_inducedMatrix hmdp hμ) s₀
    ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω t‖ ^ 2 ∂μ₀ ≤
      rhoConst c ^ 2 * max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := by
  intro μ₀
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      simp only [tdIterate_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      exact mul_nonneg (sq_nonneg _) (le_trans (sq_nonneg _) (le_max_right _ _))
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hT_ge2 : 2 ≤ T := two_le_of_isValidHorizon hα0 hα1 hT
    have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
    have hiter : ∀ m < t, ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω m‖ ^ 2 ∂μ₀ ≤
        rhoConst c ^ 2 * max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := fun m hm ↦ ih m hm (by omega)
    let θ := fun ω k ↦ tdIterate mdp μ ϕ c ϕInf T ω k
    have htel := integral_distStar_sq_add_two_pot_sum_le hmdp hμ s₀ hπ_stat ϕ hθStar
      hc_pos hϕ_pos hT_ge2 t
    have hpot_nn : 0 ≤ 2 * ∫ ω, ∑ k ∈ range t,
        tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ := by
      refine mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ sum_nonneg fun k _ ↦ ?_)
      have hη : 0 ≤ tdStepsize c ϕInf T k := by
        rw [tdStepsize_apply]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have : 0 ≤ Real.log (T : ℝ) := Real.log_natCast_nonneg T
        have : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith); positivity
      exact mul_nonneg hη (tdPotential_nonneg hmdp hμ hπ_prob.nonneg ϕ θStar _)
    have hb_bd := two_mul_integral_biasSum_le_of_iter hmdp hP s₀ hπ_prob hr hϕ_pos hϕ_bd
      hC hα0 hα1 hc hmix θStar hT ht1 ht hiter
    have hvg := integral_tdSemiGrad_sq_sum_le hmdp hP s₀ hr hc_pos.ne' hϕ_pos hϕ_bd hT_ge2 t
    have hvb := varianceBoundSeq_le_of_iter hP s₀ hr ϕ hϕ_pos hc θStar hT_ge2 ht1 ht hiter
    obtain ⟨hM_nn, _, hd0_le_R⟩ := scale_bounds hϕ_pos θStar
    set M : ℝ := max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)
    set R : ℝ := Real.sqrt M
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg M
    have hR_sq : R ^ 2 = M := Real.sq_sqrt hM_nn
    have hd0_le_M : ‖θStar‖ ^ 2 ≤ M := le_max_right _ _
    let K : ℝ := 1 + (28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
      (105 + 398 * rhoConst c + 387 * rhoConst c ^ 2) / c ^ 2
    have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hdt_le : ∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀ ≤ K * M := by
      have hv_le : varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t ≤
          ((72 + 288 * rhoConst c + 288 * rhoConst c ^ 2) / c ^ 2) * M :=
        hvb.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg c)) hM_nn)
      dsimp only [μ₀, θ] at htel hpot_nn hb_bd hvg
      have hK_eq : M + ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
            (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) * M +
            ((72 + 288 * rhoConst c + 288 * rhoConst c ^ 2) / c ^ 2) * M = K * M := by
        dsimp only [K]; ring
      linarith
    have hint_dt := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T t t (fun x _ ↦ ‖x - θStar‖ ^ 2)
    have hint_dt1 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T t t (fun x _ ↦ ‖x - θStar‖)
    have hdt1_le : ∫ ω, ‖θ ω t - θStar‖ ∂μ₀ ≤ Real.sqrt K * R := by
      have hcs := sq_integral_le_integral_sq hint_dt1 hint_dt
      have hnn : 0 ≤ ∫ ω, ‖θ ω t - θStar‖ ∂μ₀ := integral_nonneg fun _ ↦ norm_nonneg _
      have hrhs : K * M = (Real.sqrt K * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK_nn, hR_sq]
      nlinarith [mul_nonneg (Real.sqrt_nonneg K) hR_nn]
    have htri_sq : ∀ ω : ℕ → S,
        ‖θ ω t‖ ^ 2 ≤ ‖θ ω t - θStar‖ ^ 2 + 2 * ‖θStar‖ * ‖θ ω t - θStar‖ + ‖θStar‖ ^ 2 := by
      intro ω
      have htri : ‖θ ω t‖ ≤ ‖θ ω t - θStar‖ + ‖θStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (θ ω t - θStar) θStar
      have hsq := sq_le_sq' (by linarith [norm_nonneg (θ ω t)]) htri
      linarith [show (‖θ ω t - θStar‖ + ‖θStar‖) ^ 2 =
        ‖θ ω t - θStar‖ ^ 2 + 2 * ‖θStar‖ * ‖θ ω t - θStar‖ + ‖θStar‖ ^ 2 by ring]
    have hθt_bd : ∫ ω, ‖θ ω t‖ ^ 2 ∂μ₀ ≤
        (∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀) + 2 * ‖θStar‖ * (∫ ω, ‖θ ω t - θStar‖ ∂μ₀) +
          ‖θStar‖ ^ 2 := by
      refine (integral_mono
        (integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T t t (fun x _ ↦ ‖x‖ ^ 2))
        ((hint_dt.add (hint_dt1.const_mul (2 * ‖θStar‖))).add (integrable_const _))
        htri_sq).trans_eq ?_
      calc ∫ ω, (‖θ ω t - θStar‖ ^ 2 + 2 * ‖θStar‖ * ‖θ ω t - θStar‖ + ‖θStar‖ ^ 2) ∂μ₀
          = ∫ ω, (‖θ ω t - θStar‖ ^ 2 + 2 * ‖θStar‖ * ‖θ ω t - θStar‖) ∂μ₀ +
              ∫ _, (‖θStar‖ ^ 2 : ℝ) ∂μ₀ :=
            integral_add (hint_dt.add (hint_dt1.const_mul _)) (integrable_const _)
        _ = (∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀ +
              ∫ ω, 2 * ‖θStar‖ * ‖θ ω t - θStar‖ ∂μ₀) +
              ∫ _, (‖θStar‖ ^ 2 : ℝ) ∂μ₀ := by
            rw [integral_add hint_dt (hint_dt1.const_mul _)]
        _ = (∫ ω, ‖θ ω t - θStar‖ ^ 2 ∂μ₀) + 2 * ‖θStar‖ * (∫ ω, ‖θ ω t - θStar‖ ∂μ₀) +
              ‖θStar‖ ^ 2 := by
            rw [integral_const_mul, integral_const, probReal_univ, one_smul]
    have hK_le : K ≤ 1 + (28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
        (114 + 434 * rhoConst c + 423 * rhoConst c ^ 2) / c ^ 2 := by
      dsimp only [K]
      have hnum : 105 + 398 * rhoConst c + 387 * rhoConst c ^ 2 ≤
          114 + 434 * rhoConst c + 423 * rhoConst c ^ 2 := by nlinarith
      linarith [div_le_div_of_nonneg_right hnum (sq_nonneg c)]
    have h1_sqrt_le : 1 + Real.sqrt K ≤ rhoConst c := by
      linarith [Real.sqrt_le_sqrt hK_le, (rhoConst_gt_two_and_fixedPoint hc).2]
    have hsq_r := sq_le_sq' (by nlinarith [Real.sqrt_nonneg K, hR_nn, hρ_pos])
      (mul_le_mul_of_nonneg_right h1_sqrt_le hR_nn)
    have hcross_term : 2 * ‖θStar‖ * ∫ ω, ‖θ ω t - θStar‖ ∂μ₀ ≤ 2 * R * (Real.sqrt K * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd0_le_R (by norm_num : (0 : ℝ) ≤ 2)) hdt1_le
        (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    calc ∫ ω, ‖θ ω t‖ ^ 2 ∂μ₀
        ≤ K * M + 2 * R * (Real.sqrt K * R) + R ^ 2 := by
          dsimp only [θ, μ₀] at hθt_bd hdt_le hcross_term
          linarith [hR_sq]
      _ = ((1 + Real.sqrt K) * R) ^ 2 := by
          rw [mul_pow, add_pow_two, one_pow, mul_one, Real.sq_sqrt hK_nn, ← hR_sq]; ring
      _ ≤ (rhoConst c * R) ^ 2 := hsq_r
      _ = rhoConst c ^ 2 * M := by rw [← hR_sq]; ring

/-- Non-asymptotic upper bound on the Markovian bias inner-product sum for all $t \le T$
(`arxiv.tex`). -/
theorem integral_biasSum_bounded_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hc : 15 + 18 * Real.sqrt 2 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    {T t : ℕ} (hT : IsValidHorizon T α) (ht : t ≤ T) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) (isStochasticMatrix_inducedMatrix hmdp hμ) s₀
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω)
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) ∂μ₀ ≤
      ((14 + 18 * rhoConst c + 15 * rhoConst c ^ 2) / c +
        (33 / 2 + 55 * rhoConst c + 99 / 2 * rhoConst c ^ 2) / c ^ 2) *
        max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := by
  intro μ₀
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
  by_cases ht0 : t = 0
  · subst ht0; simp only [range_zero, sum_empty, integral_zero]
    exact mul_nonneg (by positivity) (le_trans (sq_nonneg _) (le_max_right _ _))
  have h2 := two_mul_integral_biasSum_le_of_iter hmdp (isStochasticMatrix_inducedMatrix hmdp hμ)
    s₀ hπ_prob hr hϕ_pos hϕ_bd hC hα0 hα1 hc hmix θStar hT
    (Nat.one_le_iff_ne_zero.mpr ht0) ht fun m hm ↦
      integral_tdIterate_sq_le hmdp hμ s₀ hπ_prob hπ_stat hr hϕ_pos hϕ_bd hC hα0 hα1 hc
        hmix hθStar hT (by omega)
  dsimp only [μ₀] at h2 ⊢
  have hid :
      2 * (((14 + 18 * rhoConst c + 15 * rhoConst c ^ 2) / c +
        (33 / 2 + 55 * rhoConst c + 99 / 2 * rhoConst c ^ 2) / c ^ 2) *
        max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)) =
      ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
        (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) *
        max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := by ring
  linarith

/-- Non-asymptotic upper bounds on the martingale, bias, stationary semi-gradient, and sample
semi-gradient variance sums for all $t \le T$
(`arxiv.tex`). -/
theorem integral_sq_sums_bounded_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hc : 15 + 18 * Real.sqrt 2 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    {T t : ℕ} (hT : IsValidHorizon T α) (ht : t ≤ T) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) (isStochasticMatrix_inducedMatrix hmdp hμ) s₀
    let V0 := ((8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2) *
      max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)
    ∫ ω, ∑ k ∈ range t,
        tdStepsize c ϕInf T k ^ 2 * ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀ ≤ 4 * V0 ∧
      ∫ ω, ∑ k ∈ range t,
        tdStepsize c ϕInf T k ^ 2 * ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀ ≤ 4 * V0 ∧
      ∫ ω, ∑ k ∈ range t,
        tdStepsize c ϕInf T k ^ 2 *
          ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2 ∂μ₀ ≤ V0 ∧
      ∫ ω, ∑ k ∈ range t,
        tdStepsize c ϕInf T k ^ 2 *
          ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ ≤ V0 := by
  intro μ₀ V0
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
  have hT_ge2 : 2 ≤ T := two_le_of_isValidHorizon hα0 hα1 hT
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  have hV0_nn : 0 ≤ V0 := by
    have : 0 ≤ max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) := le_trans (sq_nonneg _) (le_max_right _ _)
    dsimp [V0]; positivity
  by_cases ht0 : t = 0
  · subst ht0; simp only [range_zero, sum_empty, integral_zero]
    exact ⟨by linarith, by linarith, hV0_nn, hV0_nn⟩
  have hvb := varianceBoundSeq_le_of_iter hP s₀ hr ϕ hϕ_pos hc θStar hT_ge2
    (Nat.one_le_iff_ne_zero.mpr ht0) ht fun m hm ↦
      integral_tdIterate_sq_le hmdp hμ s₀ hπ_prob hπ_stat hr hϕ_pos hϕ_bd hC hα0 hα1 hc
        hmix hθStar hT (by omega)
  exact ⟨(integral_martingaleDiff_sq_sum_le hmdp hP s₀ hr hc_pos.ne' hϕ_pos hϕ_bd hT_ge2 t).trans
      (mul_le_mul_of_nonneg_left hvb (by norm_num)),
    (integral_biasVec_sq_sum_le hmdp hP s₀ hπ_prob hr hc_pos.ne' hϕ_pos hϕ_bd hT_ge2 t).trans
      (mul_le_mul_of_nonneg_left hvb (by norm_num)),
    (integral_stationarySemiGrad_sq_sum_le hmdp hP s₀ hπ_prob hr hc_pos.ne'
      hϕ_pos hϕ_bd hT_ge2 t).trans hvb,
    (integral_tdSemiGrad_sq_sum_le hmdp hP s₀ hr hc_pos.ne' hϕ_pos hϕ_bd hT_ge2 t).trans hvb⟩

/-- Non-asymptotic
$\widetilde{\mathcal{O}}(\max\{r_\infty^2, \phi_\infty^2 \|\theta^*\|_2^2\} / \sqrt{T})$
convergence rate of the stepsize-weighted average iterate $\bar{\theta}_T$ in the
Liu--Olshevsky potential $f$ with explicit leading constant (`arxiv.tex`). -/
theorem integral_tdPotential_tdAvgIterate_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hc : 15 + 18 * Real.sqrt 2 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    {T : ℕ} (hT : IsValidHorizon T α) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) (isStochasticMatrix_inducedMatrix hmdp hμ) s₀
    let C_conv :=
      1 + ((28 + 36 * rhoConst c + 30 * rhoConst c ^ 2) / c +
        (33 + 110 * rhoConst c + 99 * rhoConst c ^ 2) / c ^ 2) +
      (8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2
    ∫ ω, tdPotential mdp μ π ϕ θStar
        (tdAvgIterate c ϕInf T (tdIterate mdp μ ϕ c ϕInf T ω)) ∂μ₀ ≤
      (c * C_conv * Real.log ((T : ℝ) + 3) ^ 2 / (4 * (Real.sqrt ((T : ℝ) + 1) - 1))) *
        max (rInf ^ 2) (ϕInf ^ 2 * ‖θStar‖ ^ 2) := by
  intro μ₀ C_conv
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  have hT_ge2 : 2 ≤ T := two_le_of_isValidHorizon hα0 hα1 hT
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hρ_pos : 0 < rhoConst c := by linarith [(rhoConst_gt_two_and_fixedPoint hc).1]
  let θ := fun ω k ↦ tdIterate mdp μ ϕ c ϕInf T ω k
  have htel := integral_distStar_sq_add_two_pot_sum_le hmdp hμ s₀ hπ_stat ϕ hθStar
    hc_pos hϕ_pos hT_ge2 T
  have hdt_nn : 0 ≤ ∫ ω, ‖θ ω T - θStar‖ ^ 2 ∂μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hbias_bd := integral_biasSum_bounded_le hmdp hμ s₀ hπ_prob hπ_stat hr hϕ_pos hϕ_bd
    hC hα0 hα1 hc hmix hθStar hT le_rfl
  have hsq_bd := (integral_sq_sums_bounded_le hmdp hμ s₀ hπ_prob hπ_stat hr hϕ_pos hϕ_bd
    hC hα0 hα1 hc hmix hθStar hT le_rfl).2.2.2
  let M : ℝ := max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)
  have hd0_le_M : ‖θStar‖ ^ 2 ≤ M := le_max_right _ _
  have hsum_pot_le :
      2 * ∫ ω, ∑ k ∈ range T, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) ∂μ₀ ≤
        C_conv * M := by
    dsimp only [μ₀, θ] at htel hdt_nn hbias_bd hsq_bd
    have hC_eq :
        M + 2 * (((14 + 18 * rhoConst c + 15 * rhoConst c ^ 2) / c +
          (33 / 2 + 55 * rhoConst c + 99 / 2 * rhoConst c ^ 2) / c ^ 2) * M) +
          ((8 / 3) * (1 + 4 * rhoConst c + 4 * rhoConst c ^ 2) / c ^ 2) * M =
        C_conv * M := by dsimp only [C_conv, M]; ring
    dsimp only [M] at hd0_le_M hC_eq ⊢
    linarith
  let Sη : ℝ := ∑ i ∈ range T, tdStepsize c ϕInf T i
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
  have hη_pos : ∀ k : ℕ, 0 < tdStepsize c ϕInf T k := by
    intro k; rw [tdStepsize_apply]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
    have : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith); positivity
  have hSη_pos : 0 < Sη := sum_pos (fun i _ ↦ hη_pos i) ⟨0, mem_range.mpr (by omega)⟩
  have hconv_pt : ∀ ω : ℕ → S,
      Sη * tdPotential mdp μ π ϕ θStar (tdAvgIterate c ϕInf T (θ ω)) ≤
        ∑ k ∈ range T, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k) := by
    intro ω; rw [tdAvgIterate_def]
    have hsmul_sum : Sη⁻¹ • ∑ k ∈ range T, tdStepsize c ϕInf T k • θ ω k =
        ∑ k ∈ range T, (tdStepsize c ϕInf T k / Sη) • θ ω k := by
      rw [smul_sum]; exact sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]
    rw [hsmul_sum]
    have hconv := (tdPotential_convex hmdp hμ hπ_prob.nonneg ϕ θStar).map_sum_le
      (t := range T) (w := fun k ↦ tdStepsize c ϕInf T k / Sη) (p := fun k ↦ θ ω k)
      (fun k _ ↦ div_nonneg (hη_pos k).le hSη_pos.le)
      (by rw [← sum_div, div_self hSη_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    have hmul := mul_le_mul_of_nonneg_left hconv hSη_pos.le
    rw [mul_sum] at hmul; convert hmul using 2 with k _
    simp only [smul_eq_mul]; field_simp [hSη_pos.ne']
  have hint_pot : Integrable (fun ω ↦
      ∑ k ∈ range T, tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar (θ ω k)) μ₀ :=
    integrable_finsetSum _ fun k _ ↦
      integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k k
        (fun x _ ↦ tdStepsize c ϕInf T k * tdPotential mdp μ π ϕ θStar x)
  have hint_avg := integrable_traj_fn hP s₀ (k := T)
    (fun w ↦ tdPotential mdp μ π ϕ θStar (tdAvgIterate c ϕInf T
      (fun k ↦ if hk : k ≤ T then
        tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w ⟨i.1, by omega⟩) else 0)))
    (fun ω ↦ tdPotential mdp μ π ϕ θStar (tdAvgIterate c ϕInf T (θ ω)))
    fun ω ↦ by
      congr 1; rw [tdAvgIterate_def, tdAvgIterate_def]; congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk; simp only [hk.le, ↓reduceDIte]
      dsimp [θ]; rw [tdIterate_eq_tdIteratePrefix]
      congr 2; ext i; simp [trajPrefix_apply]
  have havg_int : 2 * Sη * ∫ ω, tdPotential mdp μ π ϕ θStar (tdAvgIterate c ϕInf T (θ ω)) ∂μ₀ ≤
      C_conv * M := by
    have hm := integral_mono (hint_avg.const_mul Sη) hint_pot hconv_pt
    rw [integral_const_mul] at hm; linarith
  have hstepsize_lb := (sum_tdStepsize_ge_succ hc_pos hϕ_pos hT_ge2).2
  have hsqrt_gt1 : 0 < Real.sqrt ((T : ℝ) + 1) - 1 := by
    have : (1 : ℝ) < Real.sqrt ((T : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  have hC_nn : 0 ≤ C_conv := by dsimp [C_conv]; positivity
  have hM_max : ϕInf ^ 2 * M = max (rInf ^ 2) (ϕInf ^ 2 * ‖θStar‖ ^ 2) := by
    dsimp [M]; rw [mul_max_of_nonneg _ _ (sq_nonneg ϕInf)]; congr 1; field_simp [hϕ_pos.ne']
  have hden_ge : 4 * (Real.sqrt ((T : ℝ) + 1) - 1) /
      (c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2) ≤ 2 * Sη := by
    have hmul := mul_le_mul_of_nonneg_left hstepsize_lb (by norm_num : (0 : ℝ) ≤ 2)
    have hid : 2 * (2 * (Real.sqrt ((T : ℝ) + 1) - 1) /
        (c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2)) =
        4 * (Real.sqrt ((T : ℝ) + 1) - 1) / (c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2) := by ring
    dsimp only [Sη]; linarith
  have hlogT3_pos : 0 < Real.log ((T : ℝ) + 3) := Real.log_pos (by linarith)
  have hden_pos : 0 < 4 * (Real.sqrt ((T : ℝ) + 1) - 1) /
      (c * ϕInf ^ 2 * Real.log ((T : ℝ) + 3) ^ 2) := by positivity
  have hdiv1 : ∫ ω, tdPotential mdp μ π ϕ θStar (tdAvgIterate c ϕInf T (θ ω)) ∂μ₀ ≤
      (C_conv * M) / (2 * Sη) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine hdiv1.trans ((div_le_div_of_nonneg_left
    (mul_nonneg hC_nn (le_trans (sq_nonneg _) (le_max_right _ _)))
    hden_pos hden_ge).trans_eq ?_)
  rw [← hM_max]; field_simp [hc_pos.ne', hϕ_pos.ne', hsqrt_gt1.ne']; ring

/-- Non-asymptotic potential convergence rate of $\bar{\theta}_T$ expressed directly in terms of
$c \rho_c^2$ (`arxiv.tex`). -/
theorem integral_tdPotential_tdAvgIterate_le_rhoSq
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hc : 15 + 18 * Real.sqrt 2 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    {T : ℕ} (hT : IsValidHorizon T α) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) (isStochasticMatrix_inducedMatrix hmdp hμ) s₀
    ∫ ω, tdPotential mdp μ π ϕ θStar
        (tdAvgIterate c ϕInf T (tdIterate mdp μ ϕ c ϕInf T ω)) ∂μ₀ ≤
      (c * rhoConst c ^ 2 * Real.log ((T : ℝ) + 3) ^ 2 / (4 * (Real.sqrt ((T : ℝ) + 1) - 1))) *
        max (rInf ^ 2) (ϕInf ^ 2 * ‖θStar‖ ^ 2) := by
  intro μ₀
  have hbase := integral_tdPotential_tdAvgIterate_le hmdp hμ s₀ hπ_prob hπ_stat hr hϕ_pos hϕ_bd
    hC hα0 hα1 hc hmix hθStar hT
  refine hbase.trans ?_
  have hc_pos : 0 < c := by linarith [Real.sqrt_nonneg 2]
  have hT_ge2 : 2 ≤ T := two_le_of_isValidHorizon hα0 hα1 hT
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
  have hsqrt_gt1 : 0 < Real.sqrt ((T : ℝ) + 1) - 1 := by
    have : (1 : ℝ) < Real.sqrt ((T : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  have hmax_nn : 0 ≤ max (rInf ^ 2) (ϕInf ^ 2 * ‖θStar‖ ^ 2) :=
    le_trans (sq_nonneg rInf) (le_max_left _ _)
  refine mul_le_mul_of_nonneg_right ?_ hmax_nn
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cConv_le_rhoConst_sq hc) hc_pos.le) (sq_nonneg _)

end BoundedIteratesAndConvergence

end Papers.arxiv_2506_01052
