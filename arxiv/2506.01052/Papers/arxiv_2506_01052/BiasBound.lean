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

public import Papers.arxiv_2506_01052.BiasVariance

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Markovian Bias Inner-Product Bound for Projection-Free Linear TD(0)

Formalizes the Markovian bias inner-product bound (`arxiv.tex:1492–1540`, Appendix F, Lemma F.1)
of Lee and Orabona (`arXiv:2506.01052v3`), bounding
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k \langle b_k, \theta_k - \theta^* \rangle]$ by splitting into
total-variation mixing terms (via `integral_delayed_bias_inner_le`) and Lipschitz iterate-drift
terms (via `abs_biasInner_sub_le` and `norm_tdIterate_sub_le`).

## Main declarations

* `integral_biasSum_le`: Markovian bias bound (Appendix F, Lemma F.1) with
  early drift sum truncated at $\min(t, u_t + 1)$ for inductive iterate evaluation.
* `integral_biasSum_le_arxiv`: literal form of Appendix F, Lemma F.1 with
  early drift sum over $0 \le k \le u_t$.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* Appendix F, Lemma F.1 (`arxiv.tex:1492–1540`): `integral_biasSum_le`,
  `integral_biasSum_le_arxiv`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2506_01052

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

section BiasBound

variable {S A : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype A] {d : ℕ}

private lemma sum_inv_log_sqrt_range_le (n : ℕ) :
    ∑ k ∈ range n, 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1)) ≤
      2 * Real.sqrt (n : ℝ) := by
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hterm : ∀ k ∈ range n,
      1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1)) ≤
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ)) - 2 * Real.sqrt (k : ℝ) := by
    intro k _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) + 3) :=
      hlog3_gt1.le.trans (Real.log_le_log (by norm_num) (by linarith))
    have h1 : 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1)) ≤
        1 / Real.sqrt ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one hs1 (by nlinarith)
    have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
      calc (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))
          = Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
        _ = ((k : ℝ) + 1) - (k : ℝ) := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hk_nn]
        _ = 1 := by ring
    have h2 : 1 / Real.sqrt ((k : ℝ) + 1) ≤
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ)) - 2 * Real.sqrt (k : ℝ) := by
      push_cast
      rw [div_le_iff₀ hs1]
      nlinarith
    exact h1.trans h2
  calc ∑ k ∈ range n, 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1))
      ≤ ∑ k ∈ range n, (2 * Real.sqrt (((k + 1 : ℕ) : ℝ)) - 2 * Real.sqrt (k : ℝ)) :=
        sum_le_sum hterm
    _ = 2 * Real.sqrt (n : ℝ) := by
        rw [sum_range_sub (fun m : ℕ ↦ 2 * Real.sqrt (m : ℝ)) n]
        simp

private lemma integrable_driftPart_early_term
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (rInf ϕInf c : ℝ) (T k : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
    Integrable (fun ω ↦ ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
        (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ))) μ₀ := by
  intro μ₀ θ ell
  let F_r : (Fin (k + 1) → S) → ℝ := fun w ↦
    let θw := fun m (_ : m ≤ k) ↦
      tdIteratePrefix mdp μ ϕ c ϕInf T m (fun i ↦ w ⟨i.1, by omega⟩)
    ((tdGradBoundSeq rInf ϕInf (θw k le_rfl) +
        2 * ϕInf ^ 2 * ‖θw 0 (Nat.zero_le k) - θStar‖) /
      (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
      ∑ i ∈ (Icc 1 k).attach,
        tdGradBoundSeq rInf ϕInf
          (θw (i.1 - 1) (by have := i.2; rw [mem_Icc] at this; omega)) /
          (Real.log ((i.1 : ℝ) + 2) * Real.sqrt (i.1 : ℝ))
  have hp_sub : ∀ (m : ℕ) (hm : m ≤ k) (ω : ℕ → S),
      (fun i : Fin (m + 1) ↦ trajPrefix k ω ⟨i.1, by omega⟩) = trajPrefix m ω :=
    fun m hm ω ↦ funext fun i ↦ by simp [trajPrefix_apply]
  have heq_r : (fun ω ↦ ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
        (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ))) =
      fun ω ↦ F_r (trajPrefix k ω) := by
    ext ω; dsimp [F_r, ell, θ]
    simp_rw [tdIterate_eq_tdIteratePrefix]
    rw [← Finset.sum_attach (s := Icc 1 k)]
    rw [hp_sub k le_rfl ω, hp_sub 0 (Nat.zero_le k) ω]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : i.1 - 1 ≤ k := by have := i.2; rw [mem_Icc] at this; omega
    rw [hp_sub (i.1 - 1) hi ω]
  rw [heq_r]
  exact integrable_comp_trajPrefix _ hP s₀ k F_r

private lemma integrable_driftPart_late_term
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (rInf ϕInf c : ℝ) (T ut k : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    let ell := fun ω m ↦ tdGradBoundSeq rInf ϕInf (θ ω m)
    Integrable (fun ω ↦ ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖) /
        (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
        ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ)) μ₀ := by
  intro μ₀ θ ell
  let F_r : (Fin (k + 1) → S) → ℝ := fun w ↦
    let θw := fun m (_ : m ≤ k) ↦
      tdIteratePrefix mdp μ ϕ c ϕInf T m (fun i ↦ w ⟨i.1, by omega⟩)
    ((tdGradBoundSeq rInf ϕInf (θw k le_rfl) +
        2 * ϕInf ^ 2 * ‖θw (k - ut) (Nat.sub_le k ut) - θStar‖) /
      (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
      ∑ i ∈ (Icc (k - ut + 1) k).attach,
        tdGradBoundSeq rInf ϕInf
          (θw (i.1 - 1) (by have := i.2; rw [mem_Icc] at this; omega)) /
          Real.sqrt (i.1 : ℝ)
  have hp_sub : ∀ (m : ℕ) (hm : m ≤ k) (ω : ℕ → S),
      (fun i : Fin (m + 1) ↦ trajPrefix k ω ⟨i.1, by omega⟩) = trajPrefix m ω :=
    fun m hm ω ↦ funext fun i ↦ by simp [trajPrefix_apply]
  have heq_r : (fun ω ↦ ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖) /
        (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
        ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ)) =
      fun ω ↦ F_r (trajPrefix k ω) := by
    ext ω; dsimp [F_r, ell, θ]
    simp_rw [tdIterate_eq_tdIteratePrefix]
    rw [← Finset.sum_attach (s := Icc (k - ut + 1) k)]
    rw [hp_sub k le_rfl ω, hp_sub (k - ut) (Nat.sub_le k ut) ω]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : i.1 - 1 ≤ k := by have := i.2; rw [mem_Icc] at this; omega
    rw [hp_sub (i.1 - 1) hi ω]
  rw [heq_r]
  exact integrable_comp_trajPrefix _ hP s₀ k F_r

private lemma integral_biasVec_inner_eq_sample_inner
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (c ϕInf : ℝ) (T k : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∫ ω, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω)
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) ∂μ₀ =
      ∫ ω, tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k))
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) ∂μ₀ := by
  intro μ₀
  have hmart : ∫ ω, tdStepsize c ϕInf T k *
      inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω)
        (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) ∂μ₀ = 0 := by
    have hdiff :
        (fun ω ↦ tdStepsize c ϕInf T k *
          inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω)
            (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)) =
        fun ω ↦ martingaleSum mdp μ ϕ θStar c ϕInf T (k + 1) ω -
          martingaleSum mdp μ ϕ θStar c ϕInf T k ω := by
      ext ω; rw [martingaleSum_apply, martingaleSum_apply, sum_range_succ]; ring
    rw [hdiff]
    let termPref : (m : ℕ) → (Fin (m + 2) → S) → ℝ := fun m w ↦
      let θm := tdIteratePrefix mdp μ ϕ c ϕInf T m (fun i ↦ w i.castSucc)
      tdStepsize c ϕInf T m *
        inner ℝ (tdSemiGrad mdp μ ϕ θm (w (Fin.last m).castSucc, w (Fin.last (m + 1))) -
          condSemiGrad mdp μ ϕ θm (w (Fin.last m).castSucc)) (θm - θStar)
    have hint_m : ∀ m : ℕ, Integrable (fun ω ↦ tdStepsize c ϕInf T m *
        inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T m ω)
          (tdIterate mdp μ ϕ c ϕInf T ω m - θStar)) μ₀ := by
      intro m
      have heq : (fun ω ↦ tdStepsize c ϕInf T m *
          inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T m ω)
            (tdIterate mdp μ ϕ c ϕInf T ω m - θStar)) =
          fun ω ↦ termPref m (trajPrefix (m + 1) ω) := by
        ext ω; dsimp [termPref]
        rw [tdMartingaleDiff_apply, tdIterate_eq_tdIteratePrefix]
        have hp : (fun i : Fin (m + 1) ↦ trajPrefix (m + 1) ω i.castSucc) = trajPrefix m ω :=
          funext fun i ↦ by simp [trajPrefix_apply]
        have h0 : trajPrefix (m + 1) ω (Fin.last m).castSucc = ω m := trajPrefix_apply _ _ _
        have h1 : trajPrefix (m + 1) ω (Fin.last (m + 1)) = ω (m + 1) := trajPrefix_apply _ _ _
        rw [hp, h0, h1]
      rw [heq]; exact integrable_comp_trajPrefix _ hP s₀ (m + 1) (termPref m)
    have hint_sum : ∀ m : ℕ, Integrable (martingaleSum mdp μ ϕ θStar c ϕInf T m) μ₀ := by
      intro m
      rw [show martingaleSum mdp μ ϕ θStar c ϕInf T m = fun ω ↦ ∑ i ∈ range m,
          tdStepsize c ϕInf T i *
            inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T i ω)
              (tdIterate mdp μ ϕ c ϕInf T ω i - θStar) from
        funext fun ω ↦ martingaleSum_apply _ _ _ _ _ _ _ _ _]
      exact integrable_finsetSum _ fun i _ ↦ hint_m i
    rw [integral_sub (hint_sum (k + 1)) (hint_sum k),
      integral_martingaleSum_eq_zero, integral_martingaleSum_eq_zero, sub_zero]
  have hsum_fn :
      (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k))
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)) =
      fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω)
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) +
        tdStepsize c ϕInf T k *
          inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω)
            (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) := by
    ext ω
    rw [tdMartingaleDiff_apply, tdBiasVec_apply, ← mul_add, ← inner_add_left]
    congr 2; abel
  let F1 : (Fin (k + 2) → S) → ℝ := fun w ↦
    let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
    tdStepsize c ϕInf T k *
      inner ℝ (tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
        condSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc)) (θk - θStar)
  let F2 : (Fin (k + 1) → S) → ℝ := fun w ↦
    let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k w
    tdStepsize c ϕInf T k *
      inner ℝ (condSemiGrad mdp μ ϕ θk (w (Fin.last k)) - stationarySemiGrad mdp μ π ϕ θk)
        (θk - θStar)
  have hint1 : Integrable (fun ω ↦ tdStepsize c ϕInf T k *
      inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω)
        (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)) μ₀ := by
    have heq : (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω)
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)) =
        fun ω ↦ F1 (trajPrefix (k + 1) ω) := by
      ext ω; dsimp [F1]; rw [tdMartingaleDiff_apply, tdIterate_eq_tdIteratePrefix]
      have hp : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
        funext fun i ↦ by simp [trajPrefix_apply]
      have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
      have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
      rw [hp, h0, h1]
    rw [heq]; exact integrable_comp_trajPrefix _ hP s₀ (k + 1) F1
  have hint2 : Integrable (fun ω ↦ tdStepsize c ϕInf T k *
      inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω)
        (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)) μ₀ := by
    have heq : (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω)
          (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)) =
        fun ω ↦ F2 (trajPrefix k ω) := by
      ext ω; dsimp [F2]; rw [tdBiasVec_apply, tdIterate_eq_tdIteratePrefix]
      have h0 : trajPrefix k ω (Fin.last k) = ω k := trajPrefix_apply _ _ _
      rw [h0]
    rw [heq]; exact integrable_comp_trajPrefix _ hP s₀ k F2
  rw [hsum_fn, integral_add hint1 hint2, hmart, zero_add]

private lemma integral_biasSum_driftPart_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {rInf ϕInf α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hc : 0 < c)
    (θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 2 ≤ T) {t : ℕ} :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let ut := delayHorizon α t
    let θ := fun ω k ↦ tdIterate mdp μ ϕ c ϕInf T ω k
    let ell := fun ω k ↦ tdGradBoundSeq rInf ϕInf (θ ω k)
    ∑ k ∈ range t,
      ∫ ω, tdStepsize c ϕInf T k *
        (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
          inner ℝ (tdSemiGrad mdp μ ϕ (θ ω (k - min k ut)) (ω k, ω (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (θ ω (k - min k ut)))
            (θ ω (k - min k ut) - θStar)) ∂μ₀ ≤
    (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
      ∫ ω, ∑ k ∈ range (min t (ut + 1)),
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω 0 - θStar‖) /
          (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
        ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀ +
    (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
      ∫ ω, ∑ k ∈ Ico (ut + 1) t,
        ((ell ω k + 2 * ϕInf ^ 2 * ‖θ ω (k - ut) - θStar‖) /
          (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
        ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) ∂μ₀ := by
  intro μ₀ ut θ ell
  let distStar := fun ω k ↦ ‖θ ω k - θStar‖
  let δ := c * ϕInf ^ 2
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := mul_pos hc (sq_pos_of_pos hϕ_pos)
  have hη_pos : ∀ k : ℕ, 0 < tdStepsize c ϕInf T k := by
    intro k; rw [tdStepsize_apply]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_div_pos.mpr (mul_pos (mul_pos (mul_pos hδ_pos hlogT_pos)
      (Real.log_pos (by linarith))) (Real.sqrt_pos.mpr (by linarith)))
  have hr_nn : 0 ≤ rInf := (isRewardBounded_def mdp μ rInf ▸ hr).1
  have hell_nn : ∀ (ω : ℕ → S) (m : ℕ), 0 ≤ ell ω m := by
    intro ω m; dsimp [ell]; rw [tdGradBoundSeq_apply]; positivity
  let Bterm : ℕ → ℝ := fun k ↦
    ∫ ω, tdStepsize c ϕInf T k *
      (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
        inner ℝ (tdSemiGrad mdp μ ϕ (θ ω (k - min k ut)) (ω k, ω (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (θ ω (k - min k ut)))
          (θ ω (k - min k ut) - θStar)) ∂μ₀
  have hpart_fn :
      ∑ k ∈ range t, Bterm k =
        (∑ k ∈ range (min t (ut + 1)), Bterm k) + (∑ k ∈ Ico (ut + 1) t, Bterm k) := by
    by_cases hlt : ut + 1 ≤ t
    · rw [min_eq_right hlt, sum_range_add_sum_Ico Bterm hlt]
    · push Not at hlt
      rw [min_eq_left hlt.le, Ico_eq_empty (by omega), sum_empty, add_zero]
  change ∑ k ∈ range t, Bterm k ≤ _
  rw [hpart_fn]
  refine add_le_add ?_ ?_
  · have hterm1 : ∀ k ∈ range (min t (ut + 1)),
        Bterm k ≤ (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
          ∫ ω, ((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
            (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
            ∑ i ∈ Icc 1 k, ell ω (i - 1) /
              (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀ := by
      intro k hk
      rw [mem_range] at hk
      have hmin : min k ut = k := Nat.min_eq_left (by omega)
      dsimp [Bterm]
      rw [hmin, Nat.sub_self]
      have hpoint : ∀ ω : ℕ → S,
          tdStepsize c ϕInf T k *
            (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
                stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
              inner ℝ (tdSemiGrad mdp μ ϕ (θ ω 0) (ω k, ω (k + 1)) -
                stationarySemiGrad mdp μ π ϕ (θ ω 0)) (θ ω 0 - θStar)) ≤
          (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
            (((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
              (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
              ∑ i ∈ Icc 1 k, ell ω (i - 1) /
                (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ))) := by
        intro ω
        have hlip := (le_abs_self _).trans
          (abs_biasInner_sub_le hmdp hP hπ_prob hϕ_pos.le hϕ_bd θStar (θ ω k) (θ ω 0)
            (ω k, ω (k + 1)) (Gk := ell ω k) fun o' ↦
              norm_tdSemiGrad_le hmdp hr hϕ_pos.le hϕ_bd (θ ω k) o')
        have hdiff := norm_tdIterate_sub_le hmdp hr hϕ_pos.le hϕ_bd c hc.le T ω
          (Nat.zero_le k)
        have hreindex :
            ∑ i ∈ Ico 0 k, tdStepsize c ϕInf T i * ell ω i =
              (1 / (δ * Real.log (T : ℝ))) *
                ∑ i ∈ Icc 1 k, ell ω (i - 1) /
                  (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) := by
          rw [mul_sum]
          refine sum_nbij' (fun i ↦ i + 1) (fun j ↦ j - 1)
            (fun i hi ↦ by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
            (fun j hj ↦ by rw [mem_Icc] at hj; rw [mem_Ico]; omega)
            (fun _ _ ↦ by omega)
            (fun j hj ↦ by rw [mem_Icc] at hj; omega)
            (fun i _ ↦ ?_)
          rw [Nat.add_sub_cancel, tdStepsize_apply]
          have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have h23 : (i : ℝ) + 1 + 2 = (i : ℝ) + 3 := by ring
          rw [h23]
          dsimp [δ]; ring
        have hfac_nn : 0 ≤ tdStepsize c ϕInf T k * (2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω 0) :=
          mul_nonneg (hη_pos k).le (by dsimp [distStar]; positivity [hell_nn ω k])
        calc tdStepsize c ϕInf T k * _
            ≤ tdStepsize c ϕInf T k *
                ((2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω 0) * ‖θ ω k - θ ω 0‖) :=
              mul_le_mul_of_nonneg_left hlip (hη_pos k).le
          _ ≤ tdStepsize c ϕInf T k *
                ((2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω 0) *
                  ∑ i ∈ Ico 0 k, tdStepsize c ϕInf T i * ell ω i) := by
              rw [← mul_assoc]
              exact (mul_le_mul_of_nonneg_left hdiff hfac_nn).trans_eq (by ring)
          _ = (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
                (((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
                  (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
                  ∑ i ∈ Icc 1 k, ell ω (i - 1) /
                    (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ))) := by
              rw [hreindex, tdStepsize_apply]
              dsimp [δ]; ring
      let F_l : (Fin (k + 2) → S) → ℝ := fun w ↦
        let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
        let θ0 := tdIteratePrefix mdp μ ϕ c ϕInf T 0 (fun i ↦ w ⟨i.1, by omega⟩)
        tdStepsize c ϕInf T k *
          (inner ℝ (tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
              stationarySemiGrad mdp μ π ϕ θk) (θk - θStar) -
            inner ℝ (tdSemiGrad mdp μ ϕ θ0 (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
              stationarySemiGrad mdp μ π ϕ θ0) (θ0 - θStar))
      have hint_l : Integrable (fun ω ↦ F_l (trajPrefix (k + 1) ω)) μ₀ :=
        integrable_comp_trajPrefix _ hP s₀ (k + 1) F_l
      have hint_r := integrable_driftPart_early_term mdp μ hP s₀ ϕ θStar rInf ϕInf c T k
      have heq_l : (fun ω ↦ tdStepsize c ϕInf T k *
          (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
            inner ℝ (tdSemiGrad mdp μ ϕ (θ ω 0) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω 0)) (θ ω 0 - θStar))) =
          fun ω ↦ F_l (trajPrefix (k + 1) ω) := by
        ext ω; dsimp [F_l, θ]
        rw [tdIterate_eq_tdIteratePrefix (k := k), tdIterate_eq_tdIteratePrefix (k := 0)]
        have hp1 : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
          funext fun i ↦ by simp [trajPrefix_apply]
        have hp0 : (fun i : Fin 1 ↦ trajPrefix (k + 1) ω ⟨i.1, by omega⟩) = trajPrefix 0 ω :=
          funext fun i ↦ by simp [trajPrefix_apply]
        have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
        have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
        rw [hp1, hp0, h0, h1]
      rw [heq_l, ← integral_const_mul]
      exact integral_mono hint_l (hint_r.const_mul _) fun ω ↦ by
        rw [← congrFun heq_l ω]; exact hpoint ω
    refine (sum_le_sum hterm1).trans_eq ?_
    rw [← mul_sum]
    congr 1
    rw [← integral_finsetSum _ fun k _ ↦
      integrable_driftPart_early_term mdp μ hP s₀ ϕ θStar rInf ϕInf c T k]
  · have hterm2 : ∀ k ∈ Ico (ut + 1) t,
        Bterm k ≤ (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
          ∫ ω, ((ell ω k + 2 * ϕInf ^ 2 * distStar ω (k - ut)) /
            (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
              Real.sqrt ((k : ℝ) + 1))) *
            ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) ∂μ₀ := by
      intro k hk
      rw [mem_Ico] at hk
      have hmin : min k ut = ut := Nat.min_eq_right (by omega)
      dsimp [Bterm]
      rw [hmin]
      have hpoint : ∀ ω : ℕ → S,
          tdStepsize c ϕInf T k *
            (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
                stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
              inner ℝ (tdSemiGrad mdp μ ϕ (θ ω (k - ut)) (ω k, ω (k + 1)) -
                stationarySemiGrad mdp μ π ϕ (θ ω (k - ut))) (θ ω (k - ut) - θStar)) ≤
          (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
            (((ell ω k + 2 * ϕInf ^ 2 * distStar ω (k - ut)) /
              (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
                Real.sqrt ((k : ℝ) + 1))) *
              ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ)) := by
        intro ω
        have hlip := (le_abs_self _).trans
          (abs_biasInner_sub_le hmdp hP hπ_prob hϕ_pos.le hϕ_bd θStar (θ ω k) (θ ω (k - ut))
            (ω k, ω (k + 1)) (Gk := ell ω k) fun o' ↦
              norm_tdSemiGrad_le hmdp hr hϕ_pos.le hϕ_bd (θ ω k) o')
        have hdiff := norm_tdIterate_sub_le hmdp hr hϕ_pos.le hϕ_bd c hc.le T ω
          (Nat.sub_le k ut)
        have hlog_ku_pos : 0 < Real.log ((k - ut : ℕ) + 3) :=
          Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k - ut)])
        have hsum_le :
            ∑ i ∈ Ico (k - ut) k, tdStepsize c ϕInf T i * ell ω i ≤
              (1 / (δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3))) *
                ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) := by
          have hstep :
              ∑ i ∈ Ico (k - ut) k, tdStepsize c ϕInf T i * ell ω i ≤
              ∑ i ∈ Ico (k - ut) k,
                (1 / (δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3))) *
                  (ell ω i / Real.sqrt ((i : ℝ) + 1)) := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [mem_Ico] at hi
            rw [tdStepsize_apply]
            have hlog_mono : Real.log ((k - ut : ℕ) + 3) ≤ Real.log ((i : ℝ) + 3) := by
              refine Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (k - ut)]) ?_
              have : ((k - ut : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
              linarith
            have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
            have hden :
                δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((i : ℝ) + 1) ≤
                  c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((i : ℝ) + 3) *
                    Real.sqrt ((i : ℝ) + 1) := by
              dsimp [δ]
              have h1 : c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3) ≤
                  c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((i : ℝ) + 3) :=
                mul_le_mul_of_nonneg_left hlog_mono (by positivity)
              exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
            have hdiv :
                1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((i : ℝ) + 3) *
                    Real.sqrt ((i : ℝ) + 1)) ≤
                  1 / (δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3) *
                    Real.sqrt ((i : ℝ) + 1)) :=
              div_le_div_of_nonneg_left zero_le_one
                (mul_pos (mul_pos (mul_pos hδ_pos hlogT_pos) hlog_ku_pos)
                  (Real.sqrt_pos.mpr (by linarith)))
                hden
            calc 1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((i : ℝ) + 3) *
                    Real.sqrt ((i : ℝ) + 1)) * ell ω i
                ≤ 1 / (δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3) *
                    Real.sqrt ((i : ℝ) + 1)) * ell ω i :=
                  mul_le_mul_of_nonneg_right hdiv (hell_nn ω i)
              _ = 1 / (δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3)) *
                    (ell ω i / Real.sqrt ((i : ℝ) + 1)) := by ring
          refine hstep.trans_eq ?_
          rw [← mul_sum]
          congr 1
          refine sum_nbij' (fun i ↦ i + 1) (fun j ↦ j - 1)
            (fun i hi ↦ by rw [mem_Ico] at hi; rw [mem_Icc]; omega)
            (fun j hj ↦ by rw [mem_Icc] at hj; rw [mem_Ico]; omega)
            (fun _ _ ↦ by omega)
            (fun j hj ↦ by rw [mem_Icc] at hj; omega)
            (fun i _ ↦ ?_)
          rw [Nat.add_sub_cancel]
          have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          rw [hcast]
        have hfac_nn :
            0 ≤ tdStepsize c ϕInf T k * (2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω (k - ut)) :=
          mul_nonneg (hη_pos k).le (by dsimp [distStar]; positivity [hell_nn ω k])
        calc tdStepsize c ϕInf T k * _
            ≤ tdStepsize c ϕInf T k *
                ((2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω (k - ut)) *
                  ‖θ ω k - θ ω (k - ut)‖) :=
              mul_le_mul_of_nonneg_left hlip (hη_pos k).le
          _ ≤ tdStepsize c ϕInf T k *
                ((2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω (k - ut)) *
                  ∑ i ∈ Ico (k - ut) k, tdStepsize c ϕInf T i * ell ω i) := by
              rw [← mul_assoc]
              exact (mul_le_mul_of_nonneg_left hdiff hfac_nn).trans_eq (by ring)
          _ ≤ tdStepsize c ϕInf T k *
                ((2 * ell ω k + 4 * ϕInf ^ 2 * distStar ω (k - ut)) *
                  ((1 / (δ * Real.log (T : ℝ) * Real.log ((k - ut : ℕ) + 3))) *
                    ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ))) := by
              rw [← mul_assoc]
              exact (mul_le_mul_of_nonneg_left hsum_le hfac_nn).trans_eq (by ring)
          _ = (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
                (((ell ω k + 2 * ϕInf ^ 2 * distStar ω (k - ut)) /
                  (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) *
                    Real.sqrt ((k : ℝ) + 1))) *
                  ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ)) := by
              rw [tdStepsize_apply]; dsimp [δ]; ring
      let F_l : (Fin (k + 2) → S) → ℝ := fun w ↦
        let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
        let θu := tdIteratePrefix mdp μ ϕ c ϕInf T (k - ut) (fun i ↦ w ⟨i.1, by omega⟩)
        tdStepsize c ϕInf T k *
          (inner ℝ (tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
              stationarySemiGrad mdp μ π ϕ θk) (θk - θStar) -
            inner ℝ (tdSemiGrad mdp μ ϕ θu (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
              stationarySemiGrad mdp μ π ϕ θu) (θu - θStar))
      have hint_l : Integrable (fun ω ↦ F_l (trajPrefix (k + 1) ω)) μ₀ :=
        integrable_comp_trajPrefix _ hP s₀ (k + 1) F_l
      have hint_r := integrable_driftPart_late_term mdp μ hP s₀ ϕ θStar rInf ϕInf c T ut k
      have heq_l : (fun ω ↦ tdStepsize c ϕInf T k *
          (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
            inner ℝ (tdSemiGrad mdp μ ϕ (θ ω (k - ut)) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω (k - ut))) (θ ω (k - ut) - θStar))) =
          fun ω ↦ F_l (trajPrefix (k + 1) ω) := by
        ext ω; dsimp [F_l, θ]
        rw [tdIterate_eq_tdIteratePrefix (k := k), tdIterate_eq_tdIteratePrefix (k := k - ut)]
        have hp1 : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
          funext fun i ↦ by simp [trajPrefix_apply]
        have hpu : (fun i : Fin (k - ut + 1) ↦ trajPrefix (k + 1) ω ⟨i.1, by omega⟩) =
            trajPrefix (k - ut) ω := funext fun i ↦ by simp [trajPrefix_apply]
        have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
        have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
        rw [hp1, hpu, h0, h1]
      rw [heq_l, ← integral_const_mul]
      exact integral_mono hint_l (hint_r.const_mul _) fun ω ↦ by
        rw [← congrFun heq_l ω]; exact hpoint ω
    refine (sum_le_sum hterm2).trans_eq ?_
    rw [← mul_sum]
    congr 1
    rw [← integral_finsetSum _ fun k _ ↦
      integrable_driftPart_late_term mdp μ hP s₀ ϕ θStar rInf ϕInf c T ut k]

/-- Markovian bias inner-product bound (`arxiv.tex:1492–1540`, Appendix F, Lemma F.1) on
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k \langle b_k, \theta_k - \theta^* \rangle]$ with the early
drift sum truncated at $\min(t, u_t + 1)$, where $u_t = \mathrm{delayHorizon}\; \alpha\; t$. -/
theorem integral_biasSum_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    (θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 2 ≤ T) {t : ℕ} :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let ut := delayHorizon α t
    let θ := fun ω k ↦ tdIterate mdp μ ϕ c ϕInf T ω k
    let distStar := fun ω k ↦ ‖θ ω k - θStar‖
    let ell := fun ω k ↦ tdGradBoundSeq rInf ϕInf (θ ω k)
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k * inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ ≤
    8 * ∫ ω, distStar ω 0 * ell ω 0 * Real.sqrt ((ut : ℝ) + 1) /
        (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀ +
      4 * ∫ ω, ∑ k ∈ Ico (ut + 1) t,
          (distStar ω (k - ut) * ell ω (k - ut)) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ∂μ₀ +
      (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
        ∫ ω, ∑ k ∈ range (min t (ut + 1)),
          ((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
            (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
          ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀ +
      (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
        ∫ ω, ∑ k ∈ Ico (ut + 1) t,
          ((ell ω k + 2 * ϕInf ^ 2 * distStar ω (k - ut)) /
            (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
          ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) ∂μ₀ := by
  intro μ₀ ut θ distStar ell
  let δ := c * ϕInf ^ 2
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := mul_pos hc (sq_pos_of_pos hϕ_pos)
  have hr_nn : 0 ≤ rInf := (isRewardBounded_def mdp μ rInf ▸ hr).1
  have hell_nn : ∀ (ω : ℕ → S) (m : ℕ), 0 ≤ ell ω m := by
    intro ω m; dsimp [ell]; rw [tdGradBoundSeq_apply]; positivity
  by_cases ht0 : t = 0
  · subst ht0
    have h1_nn : 0 ≤ 8 * ∫ ω, distStar ω 0 * ell ω 0 * Real.sqrt ((ut : ℝ) + 1) /
        (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀ := by
      refine mul_nonneg (by positivity) (integral_nonneg fun ω ↦ ?_)
      exact div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (hell_nn ω 0))
        (Real.sqrt_nonneg _)) (mul_nonneg hδ_pos.le hlogT_pos.le)
    simp only [Nat.zero_min, range_zero, sum_empty, integral_zero,
      Ico_eq_empty (by omega : ¬ut + 1 < 0), mul_zero, add_zero]
    linarith
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
  have hη_pos : ∀ k : ℕ, 0 < tdStepsize c ϕInf T k := by
    intro k; rw [tdStepsize_apply]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_div_pos.mpr (mul_pos (mul_pos (mul_pos hδ_pos hlogT_pos)
      (Real.log_pos (by linarith))) (Real.sqrt_pos.mpr (by linarith)))
  have hmix_ut : 2 * α ^ ut ≤ 1 / Real.sqrt (t : ℝ) :=
    mul_pow_delayHorizon_le hα0 hα1 ht1
  let Aterm : ℕ → ℝ := fun k ↦
    let m := min k ut
    let u := k - m
    ∫ ω, tdStepsize c ϕInf T k *
      inner ℝ (tdSemiGrad mdp μ ϕ (θ ω u) (ω k, ω (k + 1)) -
        stationarySemiGrad mdp μ π ϕ (θ ω u)) (θ ω u - θStar) ∂μ₀
  let Bterm : ℕ → ℝ := fun k ↦
    let m := min k ut
    let u := k - m
    ∫ ω, tdStepsize c ϕInf T k *
      (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
        inner ℝ (tdSemiGrad mdp μ ϕ (θ ω u) (ω k, ω (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (θ ω u)) (θ ω u - θStar)) ∂μ₀
  have hstep_split : ∀ k ∈ range t,
      ∫ ω, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ =
      Aterm k + Bterm k := by
    intro k _
    rw [integral_biasVec_inner_eq_sample_inner]
    dsimp [Aterm, Bterm]
    set m := min k ut
    set u := k - m
    let F_full : (Fin (k + 2) → S) → ℝ := fun w ↦
      let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
      tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
          stationarySemiGrad mdp μ π ϕ θk) (θk - θStar)
    let F_del : (Fin (k + 2) → S) → ℝ := fun w ↦
      let θu := tdIteratePrefix mdp μ ϕ c ϕInf T u (fun i ↦ w ⟨i.1, by omega⟩)
      tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ θu (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
          stationarySemiGrad mdp μ π ϕ θu) (θu - θStar)
    have hint_full : Integrable (fun ω ↦ F_full (trajPrefix (k + 1) ω)) μ₀ :=
      integrable_comp_trajPrefix _ hP s₀ (k + 1) F_full
    have hint_del : Integrable (fun ω ↦ F_del (trajPrefix (k + 1) ω)) μ₀ :=
      integrable_comp_trajPrefix _ hP s₀ (k + 1) F_del
    have h1_eq : (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar)) =
        fun ω ↦ F_full (trajPrefix (k + 1) ω) := by
      ext ω; dsimp [F_full, θ]; rw [tdIterate_eq_tdIteratePrefix]
      have hp1 : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
        funext fun i ↦ by simp [trajPrefix_apply]
      have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
      have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
      rw [hp1, h0, h1]
    have h2_eq : (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ (θ ω u) (ω k, ω (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (θ ω u)) (θ ω u - θStar)) =
        fun ω ↦ F_del (trajPrefix (k + 1) ω) := by
      ext ω; dsimp [F_del, θ]; rw [tdIterate_eq_tdIteratePrefix]
      have hpu : (fun i : Fin (u + 1) ↦ trajPrefix (k + 1) ω ⟨i.1, by omega⟩) =
          trajPrefix u ω := funext fun i ↦ by simp [trajPrefix_apply]
      have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
      have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
      rw [hpu, h0, h1]
    have hint_diff : Integrable (fun ω ↦ F_full (trajPrefix (k + 1) ω) -
        F_del (trajPrefix (k + 1) ω)) μ₀ := hint_full.sub hint_del
    have heq_sub :
        (fun ω ↦ tdStepsize c ϕInf T k *
          (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
            inner ℝ (tdSemiGrad mdp μ ϕ (θ ω u) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω u)) (θ ω u - θStar))) =
        fun ω ↦ F_full (trajPrefix (k + 1) ω) - F_del (trajPrefix (k + 1) ω) := by
      ext ω
      have e1 := congrFun h1_eq ω
      have e2 := congrFun h2_eq ω
      linarith [show tdStepsize c ϕInf T k *
          (inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
            inner ℝ (tdSemiGrad mdp μ ϕ (θ ω u) (ω k, ω (k + 1)) -
              stationarySemiGrad mdp μ π ϕ (θ ω u)) (θ ω u - θStar)) =
        tdStepsize c ϕInf T k *
          inner ℝ (tdSemiGrad mdp μ ϕ (θ ω k) (ω k, ω (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (θ ω k)) (θ ω k - θStar) -
        tdStepsize c ϕInf T k *
          inner ℝ (tdSemiGrad mdp μ ϕ (θ ω u) (ω k, ω (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (θ ω u)) (θ ω u - θStar) by ring]
    rw [h1_eq, h2_eq, heq_sub, ← integral_add hint_del hint_diff]
    congr 1; ext ω; ring
  have hint_bias : ∀ k ∈ range t,
      Integrable (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar)) μ₀ := by
    intro k _
    let Fb : (Fin (k + 1) → S) → ℝ := fun w ↦
      let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k w
      tdStepsize c ϕInf T k *
        inner ℝ (condSemiGrad mdp μ ϕ θk (w (Fin.last k)) - stationarySemiGrad mdp μ π ϕ θk)
          (θk - θStar)
    have heq : (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar)) =
        fun ω ↦ Fb (trajPrefix k ω) := by
      ext ω; dsimp [Fb, θ]; rw [tdBiasVec_apply, tdIterate_eq_tdIteratePrefix]
      have h0 : trajPrefix k ω (Fin.last k) = ω k := trajPrefix_apply _ _ _
      rw [h0]
    rw [heq]; exact integrable_comp_trajPrefix _ hP s₀ k Fb
  rw [integral_finsetSum _ hint_bias]
  have hsum_split :
      ∑ k ∈ range t, ∫ ω, tdStepsize c ϕInf T k *
        inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ =
      (∑ k ∈ range t, Aterm k) + (∑ k ∈ range t, Bterm k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k hk ↦ hstep_split k hk
  rw [hsum_split]
  have hpart_fn :
      ∑ k ∈ range t, Aterm k =
        (∑ k ∈ range (min t (ut + 1)), Aterm k) + (∑ k ∈ Ico (ut + 1) t, Aterm k) := by
    by_cases hlt : ut + 1 ≤ t
    · rw [min_eq_right hlt, sum_range_add_sum_Ico Aterm hlt]
    · push Not at hlt
      rw [min_eq_left hlt.le, Ico_eq_empty (by omega), sum_empty, add_zero]
  have hA_bound : ∑ k ∈ range t, Aterm k ≤
      8 * ∫ ω, distStar ω 0 * ell ω 0 * Real.sqrt ((ut : ℝ) + 1) /
          (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀ +
      4 * ∫ ω, ∑ k ∈ Ico (ut + 1) t,
          (distStar ω (k - ut) * ell ω (k - ut)) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ∂μ₀ := by
    rw [hpart_fn]
    refine add_le_add ?_ ?_
    · have hI0_nn : 0 ≤ ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ :=
        integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (hell_nn ω 0)
      have hterm1 : ∀ k ∈ range (min t (ut + 1)),
          Aterm k ≤ 4 * tdStepsize c ϕInf T k * ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ := by
        intro k hk
        rw [mem_range] at hk
        have hmin : min k ut = k := Nat.min_eq_left (by omega)
        dsimp [Aterm]
        rw [hmin, Nat.sub_self]
        have hdel := integral_delayed_bias_inner_le hmdp hP s₀ hr hϕ_pos.le hϕ_bd
          hmix θStar c T k k le_rfl (hη_pos k).le
        rw [Nat.sub_self] at hdel
        have hα_nn : 0 ≤ α ^ k := pow_nonneg hα0.le k
        have hα_le1 : α ^ k ≤ 1 := pow_le_one₀ hα0.le hα1.le
        have hcoeff : 2 * C * α ^ k ≤ 4 := by nlinarith
        refine hdel.trans (mul_le_mul_of_nonneg_right ?_ hI0_nn)
        exact mul_le_mul_of_nonneg_right hcoeff (hη_pos k).le
      have hsum_sub :
          ∑ k ∈ range (min t (ut + 1)),
            4 * tdStepsize c ϕInf T k * ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ ≤
          ∑ k ∈ range (ut + 1),
            4 * tdStepsize c ϕInf T k * ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.min_le_right _ _))
          fun k _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hη_pos k).le) hI0_nn
      have hsum_factor :
          ∑ k ∈ range (ut + 1),
            4 * tdStepsize c ϕInf T k * ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ =
          (4 / (δ * Real.log (T : ℝ))) *
            (∑ k ∈ range (ut + 1), 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
            ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ := by
        rw [← sum_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun k _ ↦ ?_
        rw [tdStepsize_apply]; dsimp [δ]; ring
      have hsum_sqrt :
          ∑ k ∈ range (ut + 1), 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1)) ≤
            2 * Real.sqrt ((ut : ℝ) + 1) := by
        have h := sum_inv_log_sqrt_range_le (ut + 1)
        push_cast at h
        exact h
      calc ∑ k ∈ range (min t (ut + 1)), Aterm k
          ≤ ∑ k ∈ range (min t (ut + 1)),
              4 * tdStepsize c ϕInf T k * ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ :=
            sum_le_sum hterm1
        _ ≤ ∑ k ∈ range (ut + 1),
              4 * tdStepsize c ϕInf T k * ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ := hsum_sub
        _ = (4 / (δ * Real.log (T : ℝ))) *
              (∑ k ∈ range (ut + 1), 1 / (Real.log ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
              ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ := hsum_factor
        _ ≤ (4 / (δ * Real.log (T : ℝ))) * (2 * Real.sqrt ((ut : ℝ) + 1)) *
              ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ := by
            refine mul_le_mul_of_nonneg_right ?_ hI0_nn
            exact mul_le_mul_of_nonneg_left hsum_sqrt
              (div_nonneg (by norm_num) (mul_nonneg hδ_pos.le hlogT_pos.le))
        _ = 8 * ∫ ω, distStar ω 0 * ell ω 0 * Real.sqrt ((ut : ℝ) + 1) /
              (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀ := by
            have heq : (4 / (δ * Real.log (T : ℝ))) * (2 * Real.sqrt ((ut : ℝ) + 1)) *
                ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀ =
                8 * ((Real.sqrt ((ut : ℝ) + 1) / (c * ϕInf ^ 2 * Real.log (T : ℝ))) *
                  ∫ ω, distStar ω 0 * ell ω 0 ∂μ₀) := by dsimp [δ]; ring
            rw [heq, ← integral_const_mul]
            congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    · have hterm2 : ∀ k ∈ Ico (ut + 1) t,
          Aterm k ≤ 4 * ∫ ω, (distStar ω (k - ut) * ell ω (k - ut)) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ∂μ₀ := by
        intro k hk
        rw [mem_Ico] at hk
        have hmin : min k ut = ut := Nat.min_eq_right (by omega)
        dsimp [Aterm]
        rw [hmin]
        have hdel := integral_delayed_bias_inner_le hmdp hP s₀ hr hϕ_pos.le hϕ_bd
          hmix θStar c T k ut (by omega) (hη_pos k).le
        have hα_nn : 0 ≤ α ^ ut := pow_nonneg hα0.le ut
        have hinv_nn : 0 ≤ 1 / Real.sqrt (t : ℝ) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
        have hcoeff : 2 * C * α ^ ut ≤ 4 * (1 / Real.sqrt (t : ℝ)) := by nlinarith
        have hstep2 :
            2 * C * α ^ ut * tdStepsize c ϕInf T k *
              ∫ ω, distStar ω (k - ut) * ell ω (k - ut) ∂μ₀ ≤
            4 * (1 / Real.sqrt (t : ℝ)) * tdStepsize c ϕInf T k *
              ∫ ω, distStar ω (k - ut) * ell ω (k - ut) ∂μ₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff (hη_pos k).le)
            (integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (hell_nn ω (k - ut)))
        refine hdel.trans (hstep2.trans_eq ?_)
        rw [mul_assoc (4 : ℝ), mul_assoc (4 : ℝ)]
        congr 1
        rw [← integral_const_mul]
        congr 1; ext ω
        rw [tdStepsize_apply]; ring
      refine (sum_le_sum hterm2).trans_eq ?_
      rw [← mul_sum]
      congr 1
      have hint_k : ∀ k ∈ Ico (ut + 1) t,
          Integrable (fun ω ↦ (distStar ω (k - ut) * ell ω (k - ut)) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ))) μ₀ := by
        intro k _
        let Fu : (Fin (k - ut + 1) → S) → ℝ := fun w ↦
          let θu := tdIteratePrefix mdp μ ϕ c ϕInf T (k - ut) w
          (‖θu - θStar‖ * tdGradBoundSeq rInf ϕInf θu) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ))
        have heq : (fun ω ↦ (distStar ω (k - ut) * ell ω (k - ut)) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ))) =
                fun ω ↦ Fu (trajPrefix (k - ut) ω) := by
          ext ω; dsimp [Fu, distStar, ell, θ]; rw [tdIterate_eq_tdIteratePrefix]
        rw [heq]; exact integrable_comp_trajPrefix _ hP s₀ (k - ut) Fu
      rw [← integral_finsetSum _ hint_k]
  have hB_bound := integral_biasSum_driftPart_le (α := α) hmdp hP s₀ hπ_prob hr
    hϕ_pos hϕ_bd hc θStar hT (t := t)
  linarith

/-- Literal form of the Markovian bias inner-product bound (`arxiv.tex:1492–1540`, Appendix F,
Lemma F.1) with the early drift sum ranging over $0 \le k \le u_t$. -/
theorem integral_biasSum_le_arxiv
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {rInf ϕInf C α c : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hC : C ≤ 2) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    (θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 2 ≤ T) {t : ℕ} :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let ut := delayHorizon α t
    let θ := fun ω k ↦ tdIterate mdp μ ϕ c ϕInf T ω k
    let distStar := fun ω k ↦ ‖θ ω k - θStar‖
    let ell := fun ω k ↦ tdGradBoundSeq rInf ϕInf (θ ω k)
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k * inner ℝ (tdBiasVec mdp μ π ϕ c ϕInf T k ω) (θ ω k - θStar) ∂μ₀ ≤
    8 * ∫ ω, distStar ω 0 * ell ω 0 * Real.sqrt ((ut : ℝ) + 1) /
        (c * ϕInf ^ 2 * Real.log (T : ℝ)) ∂μ₀ +
      4 * ∫ ω, ∑ k ∈ Ico (ut + 1) t,
          (distStar ω (k - ut) * ell ω (k - ut)) /
            (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
              Real.sqrt ((k : ℝ) + 1) * Real.sqrt (t : ℝ)) ∂μ₀ +
      (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
        ∫ ω, ∑ k ∈ range (ut + 1),
          ((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
            (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
          ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀ +
      (2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2)) *
        ∫ ω, ∑ k ∈ Ico (ut + 1) t,
          ((ell ω k + 2 * ϕInf ^ 2 * distStar ω (k - ut)) /
            (Real.log ((k : ℝ) + 3) * Real.log ((k - ut : ℕ) + 3) * Real.sqrt ((k : ℝ) + 1))) *
          ∑ i ∈ Icc (k - ut + 1) k, ell ω (i - 1) / Real.sqrt (i : ℝ) ∂μ₀ := by
  intro μ₀ ut θ distStar ell
  have hbase := integral_biasSum_le hmdp hP s₀ hπ_prob hr hϕ_pos hϕ_bd hC hα0 hα1 hc hmix θStar hT
    (t := t)
  have hr_nn : 0 ≤ rInf := (isRewardBounded_def mdp μ rInf ▸ hr).1
  have hterm3_le :
      ∫ ω, ∑ k ∈ range (min t (ut + 1)),
          ((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
            (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
          ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀ ≤
      ∫ ω, ∑ k ∈ range (ut + 1),
          ((ell ω k + 2 * ϕInf ^ 2 * distStar ω 0) /
            (Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))) *
          ∑ i ∈ Icc 1 k, ell ω (i - 1) / (Real.log ((i : ℝ) + 2) * Real.sqrt (i : ℝ)) ∂μ₀ := by
    refine integral_mono
      (integrable_finsetSum _ fun k _ ↦
        integrable_driftPart_early_term mdp μ hP s₀ ϕ θStar rInf ϕInf c T k)
      (integrable_finsetSum _ fun k _ ↦
        integrable_driftPart_early_term mdp μ hP s₀ ϕ θStar rInf ϕInf c T k)
      fun ω ↦ sum_le_sum_of_subset_of_nonneg (range_mono (Nat.min_le_right t (ut + 1)))
        fun k _ _ ↦ ?_
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlogk : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
    refine mul_nonneg (div_nonneg (by dsimp [ell, distStar]; rw [tdGradBoundSeq_apply]; positivity)
      (mul_nonneg (Real.sqrt_nonneg _) hlogk)) (sum_nonneg fun i _ ↦ ?_)
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hlogi : 0 ≤ Real.log ((i : ℝ) + 2) := Real.log_nonneg (by linarith)
    exact div_nonneg (by dsimp [ell]; rw [tdGradBoundSeq_apply]; positivity)
      (mul_nonneg hlogi (Real.sqrt_nonneg _))
  have hmul_le := mul_le_mul_of_nonneg_left hterm3_le
    (show 0 ≤ 2 / (c ^ 2 * ϕInf ^ 4 * Real.log (T : ℝ) ^ 2) by positivity)
  linarith

end BiasBound

end

end Papers.arxiv_2506_01052
