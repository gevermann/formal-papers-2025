module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.VarianceBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ergodic Bounded-Delay Residual Estimation Lemma

Establishes the ergodic bounded-delay residual bound (Lemma 5.2 and Appendix C.3) for
Ringleader ASGD under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_22860.ringleader_residual_bound_of_integrable`,
  `Papers.arxiv_2509_22860.ringleader_residual_bound`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 5.1 (`sec:convergence`), Lemma `lemma:residual`, and
  Appendix C.3 (`proof:residual`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section ResidualHelpers

private theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ a ∈ s, v a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
  have h1 : ‖∑ a ∈ s, v a‖ ^ 2 ≤ (∑ a ∈ s, ‖v a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
  exact h1.trans (sq_sum_le_card_mul_sum_sq)

private theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private theorem memLp_finset_sum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ a ∈ s, MemLp (f a) p P) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem integrable_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private theorem sum_range_sum_Ico_sub_le {K D : ℕ} {δ : ℕ → ℕ} (hδ : ∀ k < K, δ k ≤ D)
    {M : ℕ → ℝ} (hM : ∀ k < K, 0 ≤ M k) :
    ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - δ k) k, M ℓ ≤
      (D : ℝ) * ∑ ℓ ∈ Finset.range K, M ℓ := by
  have hinner : ∀ k ∈ Finset.range K,
      ∑ ℓ ∈ Finset.Ico (k - δ k) k, M ℓ =
        ∑ ℓ ∈ Finset.range K, if ℓ ∈ Finset.Ico (k - δ k) k then M ℓ else 0 := by
    intro k hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ℓ
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    have hkK := Finset.mem_range.1 hk
    omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hM ℓ (Finset.mem_range.1 hℓ))
  have hsub : (Finset.range K).filter (fun k ↦ ℓ ∈ Finset.Ico (k - δ k) k) ⊆
      Finset.Ico (ℓ + 1) (ℓ + 1 + D) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
    have hdk := hδ k hk.1
    omega
  have hcard : ((Finset.range K).filter (fun k ↦ ℓ ∈ Finset.Ico (k - δ k) k)).card ≤ D := by
    refine (Finset.card_le_card hsub).trans ?_
    simp
  exact_mod_cast hcard

private theorem sum_range_sum_Ico_iterDelay_le {n K : ℕ} (hn : 0 < n)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival) (sMin : ℝ) (i : Fin n)
    {M : ℕ → ℝ} (hM : ∀ k < K, 0 ≤ M k) :
    ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ ≤
      (2 * (n : ℝ)) * ∑ ℓ ∈ Finset.range K, M ℓ := by
  have hle := sum_range_sum_Ico_sub_le (D := 2 * n) (δ := fun k ↦ iterDelay arrival sMin k i)
    (fun k _ ↦ (iterDelay_le hn hfair sMin k i).trans (Nat.sub_le (2 * n) 2)) hM
  simpa [Nat.cast_mul] using hle

private theorem variance_le_of_le {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ B_lb sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    (∫ ω, ‖ringleaderGradEst loss arrival γ sMin x₀ m ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin m i) ω)‖ ^ 2
      ∂(sampleMeasure arrival μ)) ≤
      σ ^ 2 / (B_lb * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine (ringleaderGradEst_variance_le_inf hn hvar hfair γ sMin x₀ m).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg σ) (mul_pos hB_pos hn_pos)
    (mul_le_mul_of_nonneg_right hB hn_pos.le)

end ResidualHelpers

/-! ### Bounded-Delay Residual Estimation (Lemma 5.2) -/

section ResidualEstimation

/-- Ergodic bounded-delay residual bound under `BoundedStochasticVariance` alone (without assuming
`HasJointSmoothness`), establishing both square-integrability of all delayed iterate differences
and the Lemma 5.2 residual inequality for any `0 < B_lb ≤ infHarmonicBatch arrival sMin`. -/
theorem ringleader_residual_bound_of_integrable {n d K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L B_lb γ sMin : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hL : 0 < L) (hB_pos : 0 < B_lb) (hB : B_lb ≤ infHarmonicBatch arrival sMin)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (4 * (n : ℝ) * L)) (hK : 0 < K)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ k < K, Integrable (fun ω ↦
      ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
        gradient (localObj loss μ j)
          (ringleaderIter loss arrival γ sMin x₀
            (k - iterDelay arrival sMin k j) ω)‖ ^ 2)
      (sampleMeasure arrival μ)) :
    (∀ k < K, ∀ i : Fin n, Integrable (fun ω ↦
      ‖ringleaderIter loss arrival γ sMin x₀ k ω -
        ringleaderIter loss arrival γ sMin x₀ (k - iterDelay arrival sMin k i) ω‖ ^ 2)
      (sampleMeasure arrival μ)) ∧
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ ω, ‖ringleaderIter loss arrival γ sMin x₀ k ω -
            ringleaderIter loss arrival γ sMin x₀
              (k - iterDelay arrival sMin k i) ω‖ ^ 2
          ∂(sampleMeasure arrival μ)) ≤
      (2 * γ * (n : ℝ) / (L * (K : ℝ))) * ∑ k ∈ Finset.range K,
          (∫ ω, ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
              gradient (localObj loss μ j)
                (ringleaderIter loss arrival γ sMin x₀
                  (k - iterDelay arrival sMin k j) ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) +
        2 * γ * σ ^ 2 / (L * B_lb) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set P := sampleMeasure arrival μ
  let X : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ ringleaderIter loss arrival γ sMin x₀ m
  let gBar : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ ringleaderGradEst loss arrival γ sMin x₀ m
  let mGrad : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) := fun m ω ↦
    (n : ℝ)⁻¹ • ∑ j : Fin n,
      gradient (localObj loss μ j) (X (m - iterDelay arrival sMin m j) ω)
  let err : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) := fun m ω ↦ gBar m ω - mGrad m ω
  have herr_int : ∀ m, Integrable (fun ω ↦ ‖err m ω‖ ^ 2) P := fun m ↦ by
    dsimp only [err, gBar, mGrad, X]
    simp_rw [sub_iterDelay_eq_evalIterAt hn hfair sMin]
    exact integrable_ringleaderGradEst_sub_sq hn hvar hfair γ sMin x₀ m
  have herr_var : ∀ m, (∫ ω, ‖err m ω‖ ^ 2 ∂P) ≤ σ ^ 2 / (B_lb * (n : ℝ)) := fun m ↦ by
    dsimp only [err, gBar, mGrad, X]
    simp_rw [sub_iterDelay_eq_evalIterAt hn hfair sMin]
    exact variance_le_of_le hn hvar hfair hB_pos hB γ x₀ m
  have hpt_dom : ∀ (k : ℕ) (i : Fin n) (ω : ℕ → Ξ),
      ‖X k ω - X (k - iterDelay arrival sMin k i) ω‖ ^ 2 ≤
        2 * γ ^ 2 * (iterDelay arrival sMin k i : ℝ) *
            ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, ‖mGrad ℓ ω‖ ^ 2 +
          2 * γ ^ 2 * (iterDelay arrival sMin k i : ℝ) *
            ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, ‖err ℓ ω‖ ^ 2 := by
    intro k i ω
    set δ := iterDelay arrival sMin k i
    set s := Finset.Ico (k - δ) k
    have hle_k : k - δ ≤ k := Nat.sub_le k δ
    have hcard : s.card = δ := by
      have hev_le : evalIterAt arrival sMin k i ≤ k :=
        (evalIterAt_le_round_start hn hfair sMin k i).trans (Nat.sub_le k (k % n))
      have hδ_le : δ ≤ k := by dsimp only [δ]; rw [iterDelay_apply]; omega
      rw [Nat.card_Ico]; omega
    have htel : ‖X k ω - X (k - δ) ω‖ ^ 2 = γ ^ 2 * ‖∑ ℓ ∈ s, gBar ℓ ω‖ ^ 2 := by
      dsimp only [X, gBar]
      rw [ringleaderIter_sub_eq hn loss hfair γ sMin x₀ hle_k ω, norm_neg, norm_smul,
        Real.norm_of_nonneg hγ0, mul_pow]
    have hsplit : ∑ ℓ ∈ s, gBar ℓ ω = (∑ ℓ ∈ s, mGrad ℓ ω) + (∑ ℓ ∈ s, err ℓ ω) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ (add_sub_cancel _ _).symm
    have hyoung : ‖∑ ℓ ∈ s, gBar ℓ ω‖ ^ 2 ≤
        2 * ‖∑ ℓ ∈ s, mGrad ℓ ω‖ ^ 2 + 2 * ‖∑ ℓ ∈ s, err ℓ ω‖ ^ 2 := by
      rw [hsplit]; exact norm_add_sq_le_two_mul _ _
    have hcs1 := norm_sum_sq_le_card_mul_sum_norm_sq s (fun ℓ ↦ mGrad ℓ ω)
    have hcs2 := norm_sum_sq_le_card_mul_sum_norm_sq s (fun ℓ ↦ err ℓ ω)
    rw [hcard] at hcs1 hcs2
    rw [htel]
    have hcomb : ‖∑ ℓ ∈ s, gBar ℓ ω‖ ^ 2 ≤
        2 * (δ : ℝ) * ∑ ℓ ∈ s, ‖mGrad ℓ ω‖ ^ 2 +
          2 * (δ : ℝ) * ∑ ℓ ∈ s, ‖err ℓ ω‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg γ)
    linarith
  have hdom_int : ∀ k < K, ∀ i : Fin n, Integrable (fun ω ↦
      2 * γ ^ 2 * (iterDelay arrival sMin k i : ℝ) *
          ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, ‖mGrad ℓ ω‖ ^ 2 +
        2 * γ ^ 2 * (iterDelay arrival sMin k i : ℝ) *
          ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, ‖err ℓ ω‖ ^ 2) P := by
    intro k hkK i
    set s := Finset.Ico (k - iterDelay arrival sMin k i) k
    have hs1 : Integrable (fun ω ↦ ∑ ℓ ∈ s, ‖mGrad ℓ ω‖ ^ 2) P :=
      integrable_finsetSum s fun ℓ hℓ ↦ hint ℓ ((Finset.mem_Ico.1 hℓ).2.trans hkK)
    have hs2 : Integrable (fun ω ↦ ∑ ℓ ∈ s, ‖err ℓ ω‖ ^ 2) P :=
      integrable_finsetSum s fun ℓ _ ↦ herr_int ℓ
    exact (hs1.const_mul _).add (hs2.const_mul _)
  have hdiff_int : ∀ k < K, ∀ i : Fin n,
      Integrable (fun ω ↦ ‖X k ω - X (k - iterDelay arrival sMin k i) ω‖ ^ 2) P := by
    intro k hkK i
    have hm : Measurable (fun ω ↦ ‖X k ω - X (k - iterDelay arrival sMin k i) ω‖ ^ 2) :=
      (((measurable_ringleaderIter hn hvar hfair γ sMin x₀ k).sub
        (measurable_ringleaderIter hn hvar hfair γ sMin x₀
          (k - iterDelay arrival sMin k i))).norm).pow_const 2
    refine (hdom_int k hkK i).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_dom k i ω
  refine ⟨hdiff_int, ?_⟩
  let M : ℕ → ℝ := fun m ↦ ∫ ω, ‖mGrad m ω‖ ^ 2 ∂P
  have hM_nn : ∀ m < K, 0 ≤ M m := fun m _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep_ik : ∀ k < K, ∀ i : Fin n,
      (∫ ω, ‖X k ω - X (k - iterDelay arrival sMin k i) ω‖ ^ 2 ∂P) ≤
        4 * γ ^ 2 * (n : ℝ) * ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
          8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb := by
    intro k hkK i
    set δ := iterDelay arrival sMin k i
    set s := Finset.Ico (k - δ) k
    have hcard : s.card = δ := by
      have hev_le : evalIterAt arrival sMin k i ≤ k :=
        (evalIterAt_le_round_start hn hfair sMin k i).trans (Nat.sub_le k (k % n))
      have hδ_le : δ ≤ k := by dsimp only [δ]; rw [iterDelay_apply]; omega
      rw [Nat.card_Ico]; omega
    have hδ_le_2n : (δ : ℝ) ≤ 2 * (n : ℝ) := by
      have h := (iterDelay_le hn hfair sMin k i).trans (Nat.sub_le (2 * n) 2)
      exact_mod_cast h
    have hmono := integral_mono (hdiff_int k hkK i) (hdom_int k hkK i) (hpt_dom k i)
    have hs1 : Integrable (fun ω ↦ ∑ ℓ ∈ s, ‖mGrad ℓ ω‖ ^ 2) P :=
      integrable_finsetSum s fun ℓ hℓ ↦ hint ℓ ((Finset.mem_Ico.1 hℓ).2.trans hkK)
    have hs2 : Integrable (fun ω ↦ ∑ ℓ ∈ s, ‖err ℓ ω‖ ^ 2) P :=
      integrable_finsetSum s fun ℓ _ ↦ herr_int ℓ
    have hs1_mul : Integrable (fun ω ↦ 2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, ‖mGrad ℓ ω‖ ^ 2) P :=
      hs1.const_mul _
    have hs2_mul : Integrable (fun ω ↦ 2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, ‖err ℓ ω‖ ^ 2) P :=
      hs2.const_mul _
    have hint_rhs : (∫ ω, (2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, ‖mGrad ℓ ω‖ ^ 2 +
          2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, ‖err ℓ ω‖ ^ 2) ∂P) =
        2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, M ℓ +
          2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, (∫ ω, ‖err ℓ ω‖ ^ 2 ∂P) := by
      rw [integral_add hs1_mul hs2_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum s (fun ℓ hℓ ↦ hint ℓ ((Finset.mem_Ico.1 hℓ).2.trans hkK)),
        integral_finsetSum s (fun ℓ _ ↦ herr_int ℓ)]
    rw [hint_rhs] at hmono
    have hsum_M_nn : 0 ≤ ∑ ℓ ∈ s, M ℓ :=
      Finset.sum_nonneg fun ℓ hℓ ↦ hM_nn ℓ ((Finset.mem_Ico.1 hℓ).2.trans hkK)
    have hterm1 : 2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, M ℓ ≤
        4 * γ ^ 2 * (n : ℝ) * ∑ ℓ ∈ s, M ℓ := by
      have hcoeff : 2 * γ ^ 2 * (δ : ℝ) ≤ 4 * γ ^ 2 * (n : ℝ) := by nlinarith [sq_nonneg γ]
      exact mul_le_mul_of_nonneg_right hcoeff hsum_M_nn
    have hsum_err : ∑ ℓ ∈ s, (∫ ω, ‖err ℓ ω‖ ^ 2 ∂P) ≤
        (δ : ℝ) * (σ ^ 2 / (B_lb * (n : ℝ))) := by
      refine (Finset.sum_le_sum fun ℓ _ ↦ herr_var ℓ).trans_eq ?_
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hδ_sq : (δ : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hδ0 : 0 ≤ (δ : ℝ) := Nat.cast_nonneg δ
      nlinarith
    have hterm2 : 2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, (∫ ω, ‖err ℓ ω‖ ^ 2 ∂P) ≤
        8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb := by
      calc
        2 * γ ^ 2 * (δ : ℝ) * ∑ ℓ ∈ s, (∫ ω, ‖err ℓ ω‖ ^ 2 ∂P)
          ≤ 2 * γ ^ 2 * (δ : ℝ) * ((δ : ℝ) * (σ ^ 2 / (B_lb * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum_err (by positivity)
        _ = 2 * γ ^ 2 * (δ : ℝ) ^ 2 * (σ ^ 2 / (B_lb * (n : ℝ))) := by ring
        _ ≤ 2 * γ ^ 2 * (4 * (n : ℝ) ^ 2) * (σ ^ 2 / (B_lb * (n : ℝ))) := by
            gcongr
        _ = 8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb := by
            field_simp [hn_pos.ne', hB_pos.ne']; ring
    exact hmono.trans (add_le_add hterm1 hterm2)
  have hsum_all : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ ω, ‖X k ω - X (k - iterDelay arrival sMin k i) ω‖ ^ 2 ∂P) ≤
      8 * γ ^ 2 * (n : ℝ) ^ 2 * ∑ k ∈ Finset.range K, M k +
        (K : ℝ) * (8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb) := by
    have h1 : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (∫ ω, ‖X k ω - X (k - iterDelay arrival sMin k i) ω‖ ^ 2 ∂P) ≤
        ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (4 * γ ^ 2 * (n : ℝ) * ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
            8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hstep_ik k (Finset.mem_range.1 hk) i)
        (inv_nonneg.2 hn_pos.le)
    have hswap : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (4 * γ ^ 2 * (n : ℝ) * ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
            8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb) =
        (4 * γ ^ 2) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
            ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
          (K : ℝ) * (8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb) := by
      calc
        ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
              (4 * γ ^ 2 * (n : ℝ) * ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
                8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb)
          = ∑ k ∈ Finset.range K,
              ((4 * γ ^ 2) * ∑ i : Fin n,
                  ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
                8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, mul_add]
            field_simp [hn_pos.ne']
        _ = (4 * γ ^ 2) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
                ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ +
              (K : ℝ) * (8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum, Finset.sum_comm]
    have hwin : ∑ i : Fin n, ∑ k ∈ Finset.range K,
          ∑ ℓ ∈ Finset.Ico (k - iterDelay arrival sMin k i) k, M ℓ ≤
        2 * (n : ℝ) ^ 2 * ∑ k ∈ Finset.range K, M k := by
      refine (Finset.sum_le_sum fun i _ ↦
        sum_range_sum_Ico_iterDelay_le hn hfair sMin i hM_nn).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine (h1.trans_eq hswap).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hwin (by positivity : 0 ≤ 4 * γ ^ 2)
    linarith
  have h4nLγ : 4 * (n : ℝ) * L * γ ≤ 1 := by
    have hpos : 0 < 4 * (n : ℝ) * L := by positivity
    exact (mul_le_mul_of_nonneg_left hγ hpos.le).trans_eq (mul_one_div_cancel hpos.ne')
  have havg := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.2 hK_pos.le)
  have htermA : (K : ℝ)⁻¹ * (8 * γ ^ 2 * (n : ℝ) ^ 2 * ∑ k ∈ Finset.range K, M k) ≤
      (2 * γ * (n : ℝ) / (L * (K : ℝ))) * ∑ k ∈ Finset.range K, M k := by
    have hS_nn : 0 ≤ ∑ k ∈ Finset.range K, M k :=
      Finset.sum_nonneg fun k hk ↦ hM_nn k (Finset.mem_range.1 hk)
    have hbase_nn : 0 ≤ (2 * γ * (n : ℝ) / (L * (K : ℝ))) * ∑ k ∈ Finset.range K, M k := by
      positivity
    have heq : (K : ℝ)⁻¹ * (8 * γ ^ 2 * (n : ℝ) ^ 2 * ∑ k ∈ Finset.range K, M k) =
        (4 * (n : ℝ) * L * γ) *
          ((2 * γ * (n : ℝ) / (L * (K : ℝ))) * ∑ k ∈ Finset.range K, M k) := by
      field_simp [hL.ne', hK_pos.ne']; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right h4nLγ hbase_nn).trans_eq (one_mul _)
  have htermB : (K : ℝ)⁻¹ * ((K : ℝ) * (8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb)) ≤
      2 * γ * σ ^ 2 / (L * B_lb) := by
    have hbase_nn : 0 ≤ 2 * γ * σ ^ 2 / (L * B_lb) := by positivity
    have heq : (K : ℝ)⁻¹ * ((K : ℝ) * (8 * γ ^ 2 * (n : ℝ) * σ ^ 2 / B_lb)) =
        (4 * (n : ℝ) * L * γ) * (2 * γ * σ ^ 2 / (L * B_lb)) := by
      field_simp [hL.ne', hK_pos.ne', hB_pos.ne']; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right h4nLγ hbase_nn).trans_eq (one_mul _)
  dsimp only [X, M, mGrad] at havg htermA
  linarith

/-- Ergodic bounded-delay residual bound for Ringleader ASGD under `BoundedStochasticVariance` and
`HasJointSmoothness` (Lemma 5.2 of `paper.tex`). -/
theorem ringleader_residual_bound {n d K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L γ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (4 * (n : ℝ) * L)) (hK : 0 < K)
    (sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ ω, ‖ringleaderIter loss arrival γ sMin x₀ k ω -
            ringleaderIter loss arrival γ sMin x₀
              (k - iterDelay arrival sMin k i) ω‖ ^ 2
          ∂(sampleMeasure arrival μ)) ≤
      (2 * γ * (n : ℝ) / (L * (K : ℝ))) * ∑ k ∈ Finset.range K,
          (∫ ω, ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
              gradient (localObj loss μ j)
                (ringleaderIter loss arrival γ sMin x₀
                  (k - iterDelay arrival sMin k j) ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) +
        2 * γ * σ ^ 2 / (L * infHarmonicBatch arrival sMin) := by
  rcases hasJointSmoothness_iff.1 hsmooth with ⟨hL_pos, hjs⟩
  have hint : ∀ k < K, Integrable (fun ω ↦
      ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
        gradient (localObj loss μ j)
          (ringleaderIter loss arrival γ sMin x₀
            (k - iterDelay arrival sMin k j) ω)‖ ^ 2)
      (sampleMeasure arrival μ) := by
    intro k _
    simp_rw [sub_iterDelay_eq_evalIterAt hn hfair sMin]
    exact integrable_sq_of_memLp ((memLp_finset_sum Finset.univ fun j _ ↦
      memLp_grad_localObj_ringleaderIter hn hvar hjs hfair γ sMin x₀
        (evalIterAt arrival sMin k j) j).const_smul (n : ℝ)⁻¹)
  exact (ringleader_residual_bound_of_integrable hn hvar hfair hL_pos
    (lt_of_lt_of_le zero_lt_one (one_le_infHarmonicBatch hn hfair sMin))
    le_rfl hγ0 hγ hK hint).2

end ResidualEstimation

end Papers.arxiv_2509_22860

end
