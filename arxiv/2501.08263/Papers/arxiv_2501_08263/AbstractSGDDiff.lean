module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.AbstractSGD

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# SGD Iterate-Difference Bounds and Geometric Recursion Unrolling

This module formalizes Lemmas 3–6 of Appendix B.2 (`1_arxiv.tex:998-1146`) for constant-stepsize
stochastic gradient descent in a real Hilbert space, together with the geometric recursion
unrolling lemma (`lemma:recursion-unrolling`, `1_arxiv.tex:1257-1273`).

## Main declarations

- `Papers.arxiv_2501_08263.sgd_det_diff_norm_le`: Appendix B.2, Lemma 3 (`1_arxiv.tex:998`).
- `Papers.arxiv_2501_08263.sgd_noise_inner_grad_le`: Appendix B.2, Lemma 4 (`1_arxiv.tex:1042`).
- `Papers.arxiv_2501_08263.sgd_dist_to_init_sq_le`: Appendix B.2, Lemma 5 (`1_arxiv.tex:1072`).
- `Papers.arxiv_2501_08263.sgd_iterate_diff_sq_le`: Appendix B.2, Lemma 6 (`1_arxiv.tex:1118`).
- `Papers.arxiv_2501_08263.recursion_unrolling`: geometric recursion unrolling
  (`1_arxiv.tex:1257`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section AppendixB2Diff

private lemma norm_sum_sq_le_card_mul_sum_sq {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have h2 : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖v i‖)
  exact ((sq_le_sq₀ (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr h1).trans h2

private lemma sum_nat_sub_eq (t : ℕ) :
    ∑ s ∈ Finset.range t, (2 : ℝ) * ((t - s : ℕ) : ℝ) = (t : ℝ) * ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : ∑ s ∈ Finset.range (t + 1), (2 : ℝ) * (((t + 1 - s : ℕ) : ℝ)) =
        (∑ s ∈ Finset.range t, (2 : ℝ) * (((t - s + 1 : ℕ) : ℝ))) + 2 := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      norm_num
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s < t := Finset.mem_range.mp hs
      have heq : t + 1 - s = t - s + 1 := by omega
      rw [heq]
      push_cast; ring
    rw [hsplit]
    have hsum1 : ∑ s ∈ Finset.range t, (2 : ℝ) * (((t - s + 1 : ℕ) : ℝ)) =
        (∑ s ∈ Finset.range t, (2 : ℝ) * ((t - s : ℕ) : ℝ)) + 2 * (t : ℝ) := by
      have : ∀ s ∈ Finset.range t,
          (2 : ℝ) * (((t - s + 1 : ℕ) : ℝ)) = (2 : ℝ) * ((t - s : ℕ) : ℝ) + 2 := fun s _ ↦ by
        push_cast; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hsum1, ih]
    push_cast
    ring

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **Appendix B.2, Lemma 3**
(`lemma:stochastic-gradient-descent-deterministic-sequence-difference-bound`,
`1_arxiv.tex:998-1012`): pointwise bound comparing SGD with deterministic GD under
`L`-smoothness only (no convexity), for `0 < γ` and `γ * L * ((t : ℝ) - 1) ≤ 1`:
`‖x_t - xHat_t‖ ≤ 3 γ ∑_{s < t} ‖gStoch s (x_s) - grad (x_s)‖`. -/
theorem sgd_det_diff_norm_le {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) {x₀ : Ω → H}
    {γ : ℝ} (hγ : 0 < γ) {t : ℕ} (hγL : γ * L * ((t : ℝ) - 1) ≤ 1) (ω : Ω) :
    ‖sgdSeq gStoch γ x₀ t ω - detSeq grad γ x₀ t ω‖ ≤
      3 * γ * ∑ s ∈ Finset.range t,
        ‖gStoch s ω (sgdSeq gStoch γ x₀ s ω) - grad ω (sgdSeq gStoch γ x₀ s ω)‖ := by
  have hrec : ∀ k : ℕ, ‖sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω‖ ≤
      ∑ s ∈ Finset.range k, γ * (1 + γ * L) ^ (k - 1 - s) *
        ‖gStoch s ω (sgdSeq gStoch γ x₀ s ω) - grad ω (sgdSeq gStoch γ x₀ s ω)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : sgdSeq gStoch γ x₀ (k + 1) ω - detSeq grad γ x₀ (k + 1) ω =
          (sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω) -
            γ • (gStoch k ω (sgdSeq gStoch γ x₀ k ω) - grad ω (sgdSeq gStoch γ x₀ k ω)) -
            γ • (grad ω (sgdSeq gStoch γ x₀ k ω) - grad ω (detSeq grad γ x₀ k ω)) := by
        simp only [sgdSeq_succ, detSeq_succ, smul_sub]
        abel
      have htri : ‖sgdSeq gStoch γ x₀ (k + 1) ω - detSeq grad γ x₀ (k + 1) ω‖ ≤
          (1 + γ * L) * ‖sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω‖ +
            γ * ‖gStoch k ω (sgdSeq gStoch γ x₀ k ω) - grad ω (sgdSeq gStoch γ x₀ k ω)‖ := by
        rw [hsplit]
        have h1 := norm_sub_le
          ((sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω) -
            γ • (gStoch k ω (sgdSeq gStoch γ x₀ k ω) - grad ω (sgdSeq gStoch γ x₀ k ω)))
          (γ • (grad ω (sgdSeq gStoch γ x₀ k ω) - grad ω (detSeq grad γ x₀ k ω)))
        have h2 := norm_sub_le (sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω)
          (γ • (gStoch k ω (sgdSeq gStoch γ x₀ k ω) - grad ω (sgdSeq gStoch γ x₀ k ω)))
        have h3 : ‖γ • (grad ω (sgdSeq gStoch γ x₀ k ω) - grad ω (detSeq grad γ x₀ k ω))‖ ≤
            γ * L * ‖sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hor.grad_lipschitz ω _ _) hγ.le
        have h4 : ‖γ • (gStoch k ω (sgdSeq gStoch γ x₀ k ω) - grad ω (sgdSeq gStoch γ x₀ k ω))‖ =
            γ * ‖gStoch k ω (sgdSeq gStoch γ x₀ k ω) - grad ω (sgdSeq gStoch γ x₀ k ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ.le]
        linarith
      have hmul : (1 + γ * L) * ‖sgdSeq gStoch γ x₀ k ω - detSeq grad γ x₀ k ω‖ ≤
          ∑ s ∈ Finset.range k, γ * (1 + γ * L) ^ (k - s) *
            ‖gStoch s ω (sgdSeq gStoch γ x₀ s ω) - grad ω (sgdSeq gStoch γ x₀ s ω)‖ := by
        have hpos : 0 ≤ 1 + γ * L := add_nonneg zero_le_one (mul_nonneg hγ.le hor.L_nonneg)
        have hm := (mul_le_mul_of_nonneg_left ih hpos).trans_eq (Finset.mul_sum _ _ _)
        refine hm.trans_eq (Finset.sum_congr rfl fun s hs ↦ ?_)
        have hsk : s < k := Finset.mem_range.mp hs
        have hexp : k - s = (k - 1 - s) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hcongr : ∑ s ∈ Finset.range k, γ * (1 + γ * L) ^ (k - s) *
            ‖gStoch s ω (sgdSeq gStoch γ x₀ s ω) - grad ω (sgdSeq gStoch γ x₀ s ω)‖ =
          ∑ s ∈ Finset.range k, γ * (1 + γ * L) ^ (k + 1 - 1 - s) *
            ‖gStoch s ω (sgdSeq gStoch γ x₀ s ω) - grad ω (sgdSeq gStoch γ x₀ s ω)‖ := by
        refine Finset.sum_congr rfl fun s _ ↦ by rw [Nat.add_sub_cancel]
      linarith [hcongr]
  refine (hrec t).trans ?_
  have hpow3 : ∀ s ∈ Finset.range t, (1 + γ * L) ^ (t - 1 - s) ≤ 3 := by
    intro s _
    have hbase1 : 1 ≤ 1 + γ * L := le_add_of_nonneg_right (mul_nonneg hγ.le hor.L_nonneg)
    have hpow_mono : (1 + γ * L) ^ (t - 1 - s) ≤ (1 + γ * L) ^ (t - 1) :=
      pow_le_pow_right₀ hbase1 (Nat.sub_le (t - 1) s)
    refine hpow_mono.trans ?_
    rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
    · have ht0' : t = 0 := Nat.lt_one_iff.mp ht0
      subst ht0'; norm_num
    · norm_num
    · have ht1 : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
        have : 1 ≤ t - 1 := by omega
        exact_mod_cast this
      have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        have h1t : 1 ≤ t := by omega
        push_cast [h1t]; ring
      have hstep1 : γ * L ≤ 1 / ((t - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ ht1, hsub]
        exact hγL
      have hpow_exp : (1 + γ * L) ^ (t - 1) ≤ (1 + 1 / ((t - 1 : ℕ) : ℝ)) ^ (t - 1) := by
        have hnn : 0 ≤ 1 + γ * L := add_nonneg zero_le_one (mul_nonneg hγ.le hor.L_nonneg)
        gcongr
      have hexp : (1 + 1 / ((t - 1 : ℕ) : ℝ)) ^ (t - 1) ≤ Real.exp 1 := by
        have hadd := Real.add_one_le_exp (1 / ((t - 1 : ℕ) : ℝ))
        calc
          (1 + 1 / ((t - 1 : ℕ) : ℝ)) ^ (t - 1)
              = (1 / ((t - 1 : ℕ) : ℝ) + 1) ^ (t - 1) := by ring_nf
          _ ≤ (Real.exp (1 / ((t - 1 : ℕ) : ℝ))) ^ (t - 1) :=
                pow_le_pow_left₀ (by positivity) hadd _
          _ = Real.exp (((t - 1 : ℕ) : ℝ) * (1 / ((t - 1 : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
                rw [mul_one_div_cancel ht1.ne']
      exact hpow_exp.trans (hexp.trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hp := hpow3 s hs
  have hL : 0 ≤ L := hor.L_nonneg
  have h1 : γ * (1 + γ * L) ^ (t - 1 - s) ≤ 3 * γ := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **Appendix B.2, Lemma 4** (`lemma:stochastic-gradient-descent-inner-product-bound`,
`1_arxiv.tex:1042-1068`): for `0 < γ` and `γ * L * ((t : ℝ) - 1) ≤ 1`,
`𝔼[⟪gStoch 0 (x₀) - grad (x₀), grad (x_t)⟫_ℝ | 𝒢 0] ≤ 3 t γ L ρ²`. -/
theorem sgd_noise_inner_grad_le {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ)
    {γ : ℝ} (hγ : 0 < γ) {t : ℕ} (hγL : γ * L * ((t : ℝ) - 1) ≤ 1)
    {x₀ : Ω → H} (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    P[fun ω ↦ ⟪gStoch 0 ω (x₀ ω) - grad ω (x₀ ω),
        grad ω (sgdSeq gStoch γ x₀ t ω)⟫_ℝ | 𝒢 0] ≤ᵐ[P]
      fun _ ↦ 3 * (t : ℝ) * γ * L * ρ ^ 2 := by
  have hx0 := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp 0
  have hxt := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp t
  have hdett := detSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp t
  have hor0 := hor.oracle_memLp 0 x₀ hx₀m hx₀lp
  let d0 : Ω → H := fun ω ↦ gStoch 0 ω (x₀ ω) - grad ω (x₀ ω)
  have hd0_lp : MemLp d0 2 P := hor0.2.sub hx0.2.2.2
  let ds : ℕ → Ω → H := fun s ω ↦
    gStoch s ω (sgdSeq gStoch γ x₀ s ω) - grad ω (sgdSeq gStoch γ x₀ s ω)
  have hds_lp : ∀ s : ℕ, MemLp (ds s) 2 P := fun s ↦ by
    have hxs := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
    exact (hor.oracle_memLp s _ hxs.1 hxs.2.1).2.sub hxs.2.2.2
  have hpt : ∀ ω, ⟪d0 ω, grad ω (sgdSeq gStoch γ x₀ t ω)⟫_ℝ ≤
      ⟪d0 ω, grad ω (detSeq grad γ x₀ t ω)⟫_ℝ +
        (3 / 2 : ℝ) * γ * L * ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) := by
    intro ω
    have hsplit : ⟪d0 ω, grad ω (sgdSeq gStoch γ x₀ t ω)⟫_ℝ =
        ⟪d0 ω, grad ω (detSeq grad γ x₀ t ω)⟫_ℝ +
          ⟪d0 ω, grad ω (sgdSeq gStoch γ x₀ t ω) - grad ω (detSeq grad γ x₀ t ω)⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have hdiff_le :
        ‖grad ω (sgdSeq gStoch γ x₀ t ω) - grad ω (detSeq grad γ x₀ t ω)‖ ≤
          3 * γ * L * ∑ s ∈ Finset.range t, ‖ds s ω‖ := by
      have h1 := hor.grad_lipschitz ω (sgdSeq gStoch γ x₀ t ω) (detSeq grad γ x₀ t ω)
      have h2 := sgd_det_diff_norm_le (x₀ := x₀) hor hγ hγL ω
      calc
        ‖grad ω (sgdSeq gStoch γ x₀ t ω) - grad ω (detSeq grad γ x₀ t ω)‖
            ≤ L * ‖sgdSeq gStoch γ x₀ t ω - detSeq grad γ x₀ t ω‖ := h1
        _ ≤ L * (3 * γ * ∑ s ∈ Finset.range t, ‖ds s ω‖) :=
              mul_le_mul_of_nonneg_left h2 hor.L_nonneg
        _ = 3 * γ * L * ∑ s ∈ Finset.range t, ‖ds s ω‖ := by ring
    have hcs : ⟪d0 ω, grad ω (sgdSeq gStoch γ x₀ t ω) - grad ω (detSeq grad γ x₀ t ω)⟫_ℝ ≤
        3 * γ * L * ∑ s ∈ Finset.range t, (‖d0 ω‖ * ‖ds s ω‖) := by
      calc
        ⟪d0 ω, grad ω (sgdSeq gStoch γ x₀ t ω) - grad ω (detSeq grad γ x₀ t ω)⟫_ℝ
            ≤ ‖d0 ω‖ * ‖grad ω (sgdSeq gStoch γ x₀ t ω) - grad ω (detSeq grad γ x₀ t ω)‖ :=
              real_inner_le_norm _ _
        _ ≤ ‖d0 ω‖ * (3 * γ * L * ∑ s ∈ Finset.range t, ‖ds s ω‖) :=
              mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
        _ = 3 * γ * L * (‖d0 ω‖ * ∑ s ∈ Finset.range t, ‖ds s ω‖) := by ring
        _ = 3 * γ * L * ∑ s ∈ Finset.range t, (‖d0 ω‖ * ‖ds s ω‖) := by rw [Finset.mul_sum]
    have hyoung : ∑ s ∈ Finset.range t, (‖d0 ω‖ * ‖ds s ω‖) ≤
        (1 / 2 : ℝ) * ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      nlinarith [sq_nonneg (‖d0 ω‖ - ‖ds s ω‖)]
    have hL : 0 ≤ L := hor.L_nonneg
    have hgl : 0 ≤ 3 * γ * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hyoung hgl]
  have hint_lhs : Integrable (fun ω ↦ ⟪d0 ω, grad ω (sgdSeq gStoch γ x₀ t ω)⟫_ℝ) P :=
    integrable_inner_of_memLp_two hd0_lp hxt.2.2.2
  have hint_det : Integrable (fun ω ↦ ⟪d0 ω, grad ω (detSeq grad γ x₀ t ω)⟫_ℝ) P :=
    integrable_inner_of_memLp_two hd0_lp hdett.2.2.2
  have hint_term : ∀ s : ℕ, Integrable (fun ω ↦ ‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) P := fun s ↦
    (hd0_lp.integrable_norm_pow two_ne_zero).add ((hds_lp s).integrable_norm_pow two_ne_zero)
  have hint_sum : Integrable (fun ω ↦
      (3 / 2 : ℝ) * γ * L * ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2)) P :=
    (integrable_finsetSum (Finset.range t) fun s _ ↦ hint_term s).const_mul _
  have hce_mono := condExp_mono (m := 𝒢 0) hint_lhs (hint_det.add hint_sum) (ae_of_all P hpt)
  have hce_det : P[fun ω ↦ ⟪d0 ω, grad ω (detSeq grad γ x₀ t ω)⟫_ℝ | 𝒢 0] =ᵐ[P] 0 :=
    condExp_inner_sub_eq_zero (𝒢.le 0) hor0.2 hx0.2.2.2 (hor.unbiased 0 x₀ hx₀m hx₀lp)
      hx0.2.2.1 hdett.2.2.1 hdett.2.2.2
  have hce_term : ∀ s : ℕ,
      P[fun ω ↦ ‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P] fun _ ↦ 2 * ρ ^ 2 := fun s ↦ by
    have hxs := sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
    have hd0_le : P[fun ω ↦ ‖d0 ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P] fun _ ↦ ρ ^ 2 :=
      hor.var_le 0 x₀ hx₀m hx₀lp
    have hds_le : P[fun ω ↦ ‖ds s ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P] fun _ ↦ ρ ^ 2 :=
      condExp_mono_const_le (𝒢.le s) ((hds_lp s).integrable_norm_pow two_ne_zero)
        (hor.var_le s _ hxs.1 hxs.2.1) (𝒢.mono (Nat.zero_le s)) (𝒢.le 0)
    have hadd := condExp_add_apply (P := P) (𝒢 0)
      (hd0_lp.integrable_norm_pow two_ne_zero) ((hds_lp s).integrable_norm_pow two_ne_zero)
    filter_upwards [hadd, hd0_le, hds_le] with ω ha h1 h2
    rw [ha]
    linarith
  have hce_sum : P[fun ω ↦ ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) | 𝒢 0] ≤ᵐ[P]
      fun _ ↦ (t : ℝ) * (2 * ρ ^ 2) := by
    have hfin := condExp_finsetSum_apply (P := P) (𝒢 0) (Finset.range t)
      (fun s ω ↦ ‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) (fun s _ ↦ hint_term s)
    have hae := ae_all_iff.mpr hce_term
    filter_upwards [hfin, hae] with ω hf hs
    rw [hf]
    calc
      ∑ s ∈ Finset.range t, P[fun ω ↦ ‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2 | 𝒢 0] ω
          ≤ ∑ _s ∈ Finset.range t, (2 * ρ ^ 2) := Finset.sum_le_sum fun s _ ↦ hs s
      _ = (t : ℝ) * (2 * ρ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hadd_top := condExp_add_apply (P := P) (𝒢 0) hint_det hint_sum
  have hsmul_top := condExp_smul_apply (P := P) (𝒢 0) ((3 / 2 : ℝ) * γ * L)
    (fun ω ↦ ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2))
  filter_upwards [hce_mono, hadd_top, hce_det, hsmul_top, hce_sum] with ω hm ha hd hsm hs
  simp only [Pi.zero_apply] at hd
  change P[fun ω ↦ ⟪d0 ω, grad ω (detSeq grad γ x₀ t ω)⟫_ℝ +
      (3 / 2 : ℝ) * γ * L * ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) | 𝒢 0] ω ≥ _ at hm
  rw [ha, hd, zero_add, hsm] at hm
  have hL : 0 ≤ L := hor.L_nonneg
  have hmul : ((3 / 2 : ℝ) * γ * L) *
      P[fun ω ↦ ∑ s ∈ Finset.range t, (‖d0 ω‖ ^ 2 + ‖ds s ω‖ ^ 2) | 𝒢 0] ω ≤
      ((3 / 2 : ℝ) * γ * L) * ((t : ℝ) * (2 * ρ ^ 2)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  exact hm.trans (hmul.trans_eq (by ring))

/-- **Appendix B.2, Lemma 5** (`lemma:stochastic-gradient-descent-dist-to-initial-bound`,
`1_arxiv.tex:1072-1116`): under `L`-smoothness only (no convexity), for `0 < γ` and
`γ * L * ((t : ℝ) - 1) ≤ 1`,
`𝔼[‖x₀ - x_t‖² | 𝒢 0] ≤ γ² 𝔼[‖∑_{s < t} grad (x_s)‖² | 𝒢 0] + γ² t ρ² + (t - 1) t (t + 1) γ³ L ρ²`.
-/
theorem sgd_dist_to_init_sq_le {L ρ : ℝ} {γ : ℝ} (hγ : 0 < γ) :
    ∀ (t : ℕ) {𝒢 : MeasureTheory.Filtration ℕ m₀} {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H}
      (_hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (_hγL : γ * L * ((t : ℝ) - 1) ≤ 1)
      {x₀ : Ω → H} (_hx₀m : StronglyMeasurable[𝒢 0] x₀) (_hx₀lp : MemLp x₀ 2 P),
      P[fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P]
        fun ω ↦ γ ^ 2 * P[fun ω' ↦
          ‖∑ s ∈ Finset.range t, grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω +
          γ ^ 2 * (t : ℝ) * ρ ^ 2 +
          ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ ^ 3 * L * ρ ^ 2
  | 0, _, _, _, _, _, x₀, _, _ => by
    filter_upwards with ω
    simp
  | t + 1, 𝒢, grad, gStoch, hor, hγL, x₀, hx₀m, hx₀lp => by
    have hγL_prev : γ * L * ((t : ℝ) - 1) ≤ 1 := by
      have : γ * L * ((t : ℝ) - 1) ≤ γ * L * (((t + 1 : ℕ) : ℝ) - 1) := by
        have hnn : 0 ≤ γ * L := mul_nonneg hγ.le hor.L_nonneg
        push_cast; linarith
      exact this.trans hγL
    have ih := sgd_dist_to_init_sq_le hγ t hor hγL_prev hx₀m hx₀lp
    have hx := fun s ↦ sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
    have hor_s : ∀ s, StronglyMeasurable[𝒢 (s + 1)]
        (fun ω ↦ gStoch s ω (sgdSeq gStoch γ x₀ s ω)) ∧
        MemLp (fun ω ↦ gStoch s ω (sgdSeq gStoch γ x₀ s ω)) 2 P :=
      fun s ↦ hor.oracle_memLp s _ (hx s).1 (hx s).2.1
    let g_s : ℕ → Ω → H := fun s ω ↦ gStoch s ω (sgdSeq gStoch γ x₀ s ω)
    let d_s : ℕ → Ω → H := fun s ω ↦ grad ω (sgdSeq gStoch γ x₀ s ω)
    let S_t : Ω → H := fun ω ↦ ∑ s ∈ Finset.range t, g_s s ω
    let D_t : Ω → H := fun ω ↦ ∑ s ∈ Finset.range t, d_s s ω
    have hSt_sm : StronglyMeasurable[𝒢 t] S_t :=
      stronglyMeasurable_finsetSum_apply (Finset.range t) g_s fun s hs ↦
        (hor_s s).1.mono (𝒢.mono (Finset.mem_range.mp hs))
    have hSt_lp : MemLp S_t 2 P :=
      memLp_finsetSum_apply (Finset.range t) g_s fun s _ ↦ (hor_s s).2
    have hDt_sm : StronglyMeasurable[𝒢 t] D_t :=
      stronglyMeasurable_finsetSum_apply (Finset.range t) d_s fun s hs ↦
        (hx s).2.2.1.mono (𝒢.mono (Finset.mem_range.mp hs).le)
    have hDt_lp : MemLp D_t 2 P :=
      memLp_finsetSum_apply (Finset.range t) d_s fun s _ ↦ (hx s).2.2.2
    have hid_t : ∀ ω, ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 = γ ^ 2 * ‖S_t ω‖ ^ 2 := fun ω ↦ by
      rw [sub_sgdSeq_eq_smul_sum, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
    have hid_t1 : ∀ ω, ‖x₀ ω - sgdSeq gStoch γ x₀ (t + 1) ω‖ ^ 2 =
        ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 +
          γ ^ 2 * (2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ +
            ‖g_s t ω - d_s t ω‖ ^ 2 + 2 * ⟪d_s t ω, S_t ω⟫_ℝ + ‖d_s t ω‖ ^ 2) := by
      intro ω
      rw [sub_sgdSeq_eq_smul_sum, Finset.sum_range_succ, norm_smul, Real.norm_of_nonneg hγ.le,
        mul_pow, hid_t ω]
      have h1 : ‖S_t ω + g_s t ω‖ ^ 2 =
          ‖S_t ω‖ ^ 2 + 2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ +
            ‖g_s t ω - d_s t ω‖ ^ 2 + 2 * ⟪d_s t ω, S_t ω⟫_ℝ + ‖d_s t ω‖ ^ 2 := by
        rw [norm_add_sq_real (S_t ω) (g_s t ω)]
        have hi : ⟪S_t ω, g_s t ω⟫_ℝ = ⟪g_s t ω - d_s t ω, S_t ω⟫_ℝ + ⟪d_s t ω, S_t ω⟫_ℝ := by
          calc
            ⟪S_t ω, g_s t ω⟫_ℝ = ⟪g_s t ω, S_t ω⟫_ℝ := real_inner_comm _ _
            _ = ⟪(g_s t ω - d_s t ω) + d_s t ω, S_t ω⟫_ℝ := by rw [sub_add_cancel]
            _ = ⟪g_s t ω - d_s t ω, S_t ω⟫_ℝ + ⟪d_s t ω, S_t ω⟫_ℝ := inner_add_left _ _ _
        have hng : ‖g_s t ω‖ ^ 2 =
            ‖g_s t ω - d_s t ω‖ ^ 2 + 2 * ⟪g_s t ω - d_s t ω, d_s t ω⟫_ℝ + ‖d_s t ω‖ ^ 2 := by
          calc
            ‖g_s t ω‖ ^ 2 = ‖(g_s t ω - d_s t ω) + d_s t ω‖ ^ 2 := by rw [sub_add_cancel]
            _ = ‖g_s t ω - d_s t ω‖ ^ 2 + 2 * ⟪g_s t ω - d_s t ω, d_s t ω⟫_ℝ + ‖d_s t ω‖ ^ 2 :=
                  norm_add_sq_real _ _
        rw [hi, hng, inner_add_right]
        ring
      rw [h1]
      ring
    have hxt_diff_lp : MemLp (fun ω ↦ x₀ ω - sgdSeq gStoch γ x₀ t ω) 2 P :=
      hx₀lp.sub (hx t).2.1
    have hint_t : Integrable (fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2) P :=
      hxt_diff_lp.integrable_norm_pow two_ne_zero
    have hgt_sub_lp : MemLp (fun ω ↦ g_s t ω - d_s t ω) 2 P := (hor_s t).2.sub (hx t).2.2.2
    have hint_mart : Integrable (fun ω ↦ 2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two hgt_sub_lp (hSt_lp.add (hx t).2.2.2)).const_mul 2
    have hint_var : Integrable (fun ω ↦ ‖g_s t ω - d_s t ω‖ ^ 2) P :=
      hgt_sub_lp.integrable_norm_pow two_ne_zero
    have hint_cross : Integrable (fun ω ↦ 2 * ⟪d_s t ω, S_t ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two (hx t).2.2.2 hSt_lp).const_mul 2
    have hint_dt : Integrable (fun ω ↦ ‖d_s t ω‖ ^ 2) P :=
      (hx t).2.2.2.integrable_norm_pow two_ne_zero
    have hce_mart : P[fun ω ↦ 2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ | 𝒢 0] =ᵐ[P] 0 := by
      have h0 : P[fun ω ↦ ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ | 𝒢 t] =ᵐ[P] 0 :=
        condExp_inner_sub_eq_zero (𝒢.le t) (hor_s t).2 (hx t).2.2.2
          (hor.unbiased t _ (hx t).1 (hx t).2.1) (hx t).2.2.1 (hSt_sm.add (hx t).2.2.1)
          (hSt_lp.add (hx t).2.2.2)
      have hsm := condExp_smul_apply (P := P) (𝒢 t) 2
        (fun ω ↦ ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ)
      have ht0 : P[fun ω ↦ 2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ | 𝒢 t] =ᵐ[P] 0 := by
        filter_upwards [hsm, h0] with ω h1 h2
        simp only [Pi.zero_apply] at h2 ⊢
        rw [h1, h2, mul_zero]
      have htw := (condExp_condExp_of_le (μ := P) (m₁ := 𝒢 0) (m₂ := 𝒢 t)
        (f := fun ω ↦ 2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ)
        (𝒢.mono (Nat.zero_le t)) (𝒢.le t)).symm
      have hc := condExp_congr_ae (m := 𝒢 0) ht0
      filter_upwards [htw, hc] with ω h1 h2
      rw [h1, h2]
      simp [condExp_zero]
    have hce_var : P[fun ω ↦ ‖g_s t ω - d_s t ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P] fun _ ↦ ρ ^ 2 :=
      condExp_mono_const_le (𝒢.le t) hint_var (hor.var_le t _ (hx t).1 (hx t).2.1)
        (𝒢.mono (Nat.zero_le t)) (𝒢.le 0)
    have hcross_s : ∀ s ∈ Finset.range t,
        P[fun ω ↦ ⟪d_s t ω, g_s s ω⟫_ℝ | 𝒢 0] ≤ᵐ[P]
          fun ω ↦ P[fun ω' ↦ ⟪d_s t ω', d_s s ω'⟫_ℝ | 𝒢 0] ω +
            3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2 := by
      intro s hs
      have hst : s < t := Finset.mem_range.mp hs
      have hsplit : (fun ω ↦ ⟪d_s t ω, g_s s ω⟫_ℝ) =
          fun ω ↦ ⟪d_s t ω, d_s s ω⟫_ℝ + ⟪g_s s ω - d_s s ω, d_s t ω⟫_ℝ := by
        ext ω
        calc
          ⟪d_s t ω, g_s s ω⟫_ℝ = ⟪g_s s ω, d_s t ω⟫_ℝ := real_inner_comm _ _
          _ = ⟪d_s s ω + (g_s s ω - d_s s ω), d_s t ω⟫_ℝ := by rw [add_sub_cancel]
          _ = ⟪d_s s ω, d_s t ω⟫_ℝ + ⟪g_s s ω - d_s s ω, d_s t ω⟫_ℝ := inner_add_left _ _ _
          _ = ⟪d_s t ω, d_s s ω⟫_ℝ + ⟪g_s s ω - d_s s ω, d_s t ω⟫_ℝ := by
                rw [real_inner_comm (d_s s ω) (d_s t ω)]
      have hint1 : Integrable (fun ω ↦ ⟪d_s t ω, d_s s ω⟫_ℝ) P :=
        integrable_inner_of_memLp_two (hx t).2.2.2 (hx s).2.2.2
      have hint2 : Integrable (fun ω ↦ ⟪g_s s ω - d_s s ω, d_s t ω⟫_ℝ) P :=
        integrable_inner_of_memLp_two ((hor_s s).2.sub (hx s).2.2.2) (hx t).2.2.2
      have hγL_sub : γ * L * (((t - s : ℕ) : ℝ) - 1) ≤ 1 := by
        have hle : ((t - s : ℕ) : ℝ) - 1 ≤ ((t + 1 : ℕ) : ℝ) - 1 := by
          have : t - s ≤ t + 1 := by omega
          exact sub_le_sub_right (by exact_mod_cast this) 1
        exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hγ.le hor.L_nonneg)).trans hγL
      have hlem4 := sgd_noise_inner_grad_le (hor.shift s) hγ hγL_sub (hx s).1 (hx s).2.1
      have hseq_eq : sgdSeq (fun r ↦ gStoch (s + r)) γ (sgdSeq gStoch γ x₀ s) (t - s) =
          sgdSeq gStoch γ x₀ t := by
        rw [← sgdSeq_add, Nat.add_sub_of_le hst.le]
      rw [hseq_eq] at hlem4
      have hnoise : P[fun ω ↦ ⟪g_s s ω - d_s s ω, d_s t ω⟫_ℝ | 𝒢 0] ≤ᵐ[P]
          fun _ ↦ 3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2 := by
        have hlem4' : P[fun ω ↦ ⟪g_s s ω - d_s s ω, d_s t ω⟫_ℝ | 𝒢 s] ≤ᵐ[P]
            fun _ ↦ 3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2 := by
          simpa [g_s, d_s] using hlem4
        exact condExp_mono_const_le (𝒢.le s) hint2 hlem4' (𝒢.mono (Nat.zero_le s)) (𝒢.le 0)
      have hadd := condExp_add_apply (P := P) (𝒢 0) hint1 hint2
      filter_upwards [hadd, hnoise] with ω ha hn
      rw [hsplit, ha]
      exact add_le_add_right hn _
    have hcross_sum : P[fun ω ↦ 2 * ⟪d_s t ω, S_t ω⟫_ℝ | 𝒢 0] ≤ᵐ[P]
        fun ω ↦ 2 * P[fun ω' ↦ ⟪d_s t ω', D_t ω'⟫_ℝ | 𝒢 0] ω +
          3 * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2 := by
      have hS_eq : (fun ω ↦ ⟪d_s t ω, S_t ω⟫_ℝ) =
          fun ω ↦ ∑ s ∈ Finset.range t, ⟪d_s t ω, g_s s ω⟫_ℝ := by
        ext ω
        simp only [S_t, inner_sum]
      have hD_eq : (fun ω ↦ ⟪d_s t ω, D_t ω⟫_ℝ) =
          fun ω ↦ ∑ s ∈ Finset.range t, ⟪d_s t ω, d_s s ω⟫_ℝ := by
        ext ω
        simp only [D_t, inner_sum]
      have hfinS := condExp_finsetSum_apply (P := P) (𝒢 0) (Finset.range t)
        (fun s ω ↦ ⟪d_s t ω, g_s s ω⟫_ℝ)
        (fun s _ ↦ integrable_inner_of_memLp_two (hx t).2.2.2 (hor_s s).2)
      have hfinD := condExp_finsetSum_apply (P := P) (𝒢 0) (Finset.range t)
        (fun s ω ↦ ⟪d_s t ω, d_s s ω⟫_ℝ)
        (fun s _ ↦ integrable_inner_of_memLp_two (hx t).2.2.2 (hx s).2.2.2)
      have hsmul := condExp_smul_apply (P := P) (𝒢 0) 2 (fun ω ↦ ⟪d_s t ω, S_t ω⟫_ℝ)
      have hae_s : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range t,
          P[fun ω' ↦ ⟪d_s t ω', g_s s ω'⟫_ℝ | 𝒢 0] ω ≤
            P[fun ω' ↦ ⟪d_s t ω', d_s s ω'⟫_ℝ | 𝒢 0] ω +
              3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2 :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr hcross_s
      filter_upwards [hsmul, hfinS, hfinD, hae_s] with ω hsm hfS hfD hs
      rw [hsm, hS_eq, hfS, hD_eq, hfD]
      have hsum_le : ∑ s ∈ Finset.range t, P[fun ω' ↦ ⟪d_s t ω', g_s s ω'⟫_ℝ | 𝒢 0] ω ≤
          ∑ s ∈ Finset.range t, P[fun ω' ↦ ⟪d_s t ω', d_s s ω'⟫_ℝ | 𝒢 0] ω +
            ∑ s ∈ Finset.range t, (3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hs
      have hconst_sum : ∑ s ∈ Finset.range t, (3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2) =
          (3 / 2 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2 := by
        have hfac : ∀ s ∈ Finset.range t,
            3 * ((t - s : ℕ) : ℝ) * γ * L * ρ ^ 2 =
              ((3 / 2 : ℝ) * γ * L * ρ ^ 2) * (2 * ((t - s : ℕ) : ℝ)) := fun s _ ↦ by ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_nat_sub_eq]
        ring
      nlinarith [hconst_sum]
    have hsplit_fun : (fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ (t + 1) ω‖ ^ 2) =
        fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 +
          γ ^ 2 * (2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ +
            ‖g_s t ω - d_s t ω‖ ^ 2 + 2 * ⟪d_s t ω, S_t ω⟫_ℝ + ‖d_s t ω‖ ^ 2) := by
      ext ω; exact hid_t1 ω
    have hsum_int1 : Integrable (fun ω ↦
        2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ + ‖g_s t ω - d_s t ω‖ ^ 2) P :=
      hint_mart.add hint_var
    have hsum_int2 : Integrable (fun ω ↦
        (2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ + ‖g_s t ω - d_s t ω‖ ^ 2) +
          2 * ⟪d_s t ω, S_t ω⟫_ℝ) P :=
      hsum_int1.add hint_cross
    have hsum_int3 : Integrable (fun ω ↦
        ((2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ + ‖g_s t ω - d_s t ω‖ ^ 2) +
          2 * ⟪d_s t ω, S_t ω⟫_ℝ) + ‖d_s t ω‖ ^ 2) P :=
      hsum_int2.add hint_dt
    have hce_add0 := condExp_add_apply (P := P) (𝒢 0) hint_t (hsum_int3.const_mul (γ ^ 2))
    have hce_sm := condExp_smul_apply (P := P) (𝒢 0) (γ ^ 2) (fun ω ↦
      ((2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ + ‖g_s t ω - d_s t ω‖ ^ 2) +
        2 * ⟪d_s t ω, S_t ω⟫_ℝ) + ‖d_s t ω‖ ^ 2)
    have hce_a1 := condExp_add_apply (P := P) (𝒢 0) hsum_int2 hint_dt
    have hce_a2 := condExp_add_apply (P := P) (𝒢 0) hsum_int1 hint_cross
    have hce_a3 := condExp_add_apply (P := P) (𝒢 0) hint_mart hint_var
    have hDt1_eq : (fun ω ↦ ‖∑ s ∈ Finset.range (t + 1), d_s s ω‖ ^ 2) =
        fun ω ↦ (‖D_t ω‖ ^ 2 + 2 * ⟪d_s t ω, D_t ω⟫_ℝ) + ‖d_s t ω‖ ^ 2 := by
      ext ω
      simp only [Finset.sum_range_succ]
      rw [norm_add_sq_real, real_inner_comm (D_t ω) (d_s t ω)]
    have hint_Dt_sq : Integrable (fun ω ↦ ‖D_t ω‖ ^ 2) P := hDt_lp.integrable_norm_pow two_ne_zero
    have hint_Dt_cross : Integrable (fun ω ↦ 2 * ⟪d_s t ω, D_t ω⟫_ℝ) P :=
      (integrable_inner_of_memLp_two (hx t).2.2.2 hDt_lp).const_mul 2
    have hDt_a1 := condExp_add_apply (P := P) (𝒢 0) (hint_Dt_sq.add hint_Dt_cross) hint_dt
    have hDt_a2 := condExp_add_apply (P := P) (𝒢 0) hint_Dt_sq hint_Dt_cross
    have hDt_sm := condExp_smul_apply (P := P) (𝒢 0) 2 (fun ω ↦ ⟪d_s t ω, D_t ω⟫_ℝ)
    filter_upwards [hce_add0, hce_sm, hce_a1, hce_a2, hce_a3, hce_mart, hce_var, hcross_sum,
      ih, hDt_a1, hDt_a2, hDt_sm] with ω ha0 hsm ha1 ha2 ha3 hm hv hcs hih hda1 hda2 hdsm
    simp only [Pi.zero_apply] at hm
    rw [hsplit_fun]
    have hre : (fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 +
        γ ^ 2 * (2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ +
          ‖g_s t ω - d_s t ω‖ ^ 2 + 2 * ⟪d_s t ω, S_t ω⟫_ℝ + ‖d_s t ω‖ ^ 2)) =
        fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 +
          γ ^ 2 * (((2 * ⟪g_s t ω - d_s t ω, S_t ω + d_s t ω⟫_ℝ + ‖g_s t ω - d_s t ω‖ ^ 2) +
            2 * ⟪d_s t ω, S_t ω⟫_ℝ) + ‖d_s t ω‖ ^ 2) := by
      ext ω'; ring_nf
    rw [hre, ha0, hsm, ha1, ha2, ha3, hm, zero_add]
    change _ ≤ γ ^ 2 * P[fun ω' ↦ ‖∑ s ∈ Finset.range (t + 1), d_s s ω'‖ ^ 2 | 𝒢 0] ω +
        γ ^ 2 * ((t + 1 : ℕ) : ℝ) * ρ ^ 2 +
      (((t + 1 : ℕ) : ℝ) - 1) * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) * γ ^ 3 * L * ρ ^ 2
    have hda1' : P[fun ω ↦ (‖D_t ω‖ ^ 2 + 2 * ⟪d_s t ω, D_t ω⟫_ℝ) + ‖d_s t ω‖ ^ 2 | 𝒢 0] ω =
        P[fun ω ↦ ‖D_t ω‖ ^ 2 + 2 * ⟪d_s t ω, D_t ω⟫_ℝ | 𝒢 0] ω +
          P[fun ω ↦ ‖d_s t ω‖ ^ 2 | 𝒢 0] ω := hda1
    rw [hDt1_eq, hda1', hda2, hdsm]
    have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
    have hbound1 : γ ^ 2 * (P[fun ω ↦ ‖g_s t ω - d_s t ω‖ ^ 2 | 𝒢 0] ω +
          P[fun ω ↦ 2 * ⟪d_s t ω, S_t ω⟫_ℝ | 𝒢 0] ω +
          P[fun ω ↦ ‖d_s t ω‖ ^ 2 | 𝒢 0] ω) ≤
        γ ^ 2 * (ρ ^ 2 + (2 * P[fun ω' ↦ ⟪d_s t ω', D_t ω'⟫_ℝ | 𝒢 0] ω +
          3 * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2) +
          P[fun ω ↦ ‖d_s t ω‖ ^ 2 | 𝒢 0] ω) := by
      gcongr
    have hring : γ ^ 2 * (t : ℝ) * ρ ^ 2 +
        ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ ^ 3 * L * ρ ^ 2 +
        γ ^ 2 * (ρ ^ 2 + 3 * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2) =
        γ ^ 2 * (((t + 1 : ℕ) : ℝ)) * ρ ^ 2 +
          ((((t + 1 : ℕ) : ℝ) - 1) * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) *
            γ ^ 3 * L * ρ ^ 2 := by
      push_cast; ring
    have hih' : P[fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 | 𝒢 0] ω ≤
        γ ^ 2 * P[fun ω' ↦ ‖D_t ω'‖ ^ 2 | 𝒢 0] ω + γ ^ 2 * (t : ℝ) * ρ ^ 2 +
          ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ ^ 3 * L * ρ ^ 2 := hih
    linarith [hbound1, hih', hring]

/-- **Appendix B.2, Lemma 6**
(`lemma:stochastic-gradient-descent-iterate-difference-bound-abstract-version`,
`1_arxiv.tex:1118-1146`): for convex `L`-smooth `grad`, `0 < γ`, `γ * L ≤ 2`, and
`γ * L * ((t : ℝ) - 1) ≤ 1`,
`𝔼[‖x₀ - x_t‖² | 𝒢 0] ≤ γ² t² ‖grad (x₀)‖² + γ² t (1 + 2 (t - 1) (t + 1) γ L) ρ²`. -/
theorem sgd_iterate_diff_sq_le {𝒢 : MeasureTheory.Filtration ℕ m₀}
    {grad : Ω → H → H} {gStoch : ℕ → Ω → H → H} {L ρ : ℝ}
    (hor : AbstractGradOracle P 𝒢 grad gStoch L ρ) (hcoco : GradCocoercive L grad)
    {γ : ℝ} (hγ : 0 < γ) (hγL2 : γ * L ≤ 2) {t : ℕ} (hγLt : γ * L * ((t : ℝ) - 1) ≤ 1)
    {x₀ : Ω → H} (hx₀m : StronglyMeasurable[𝒢 0] x₀) (hx₀lp : MemLp x₀ 2 P) :
    P[fun ω ↦ ‖x₀ ω - sgdSeq gStoch γ x₀ t ω‖ ^ 2 | 𝒢 0] ≤ᵐ[P]
      fun ω ↦ γ ^ 2 * (t : ℝ) ^ 2 * ‖grad ω (x₀ ω)‖ ^ 2 +
        γ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ * L) * ρ ^ 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · filter_upwards with ω
    simp
  have h5 := sgd_dist_to_init_sq_le hγ t hor hγLt hx₀m hx₀lp
  have h2 : ∀ s : ℕ,
      P[fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 | 𝒢 0] ≤ᵐ[P]
        fun ω ↦ ‖grad ω (x₀ ω)‖ ^ 2 + 2 * (s : ℝ) * γ * L * ρ ^ 2 :=
    fun s ↦ sgd_grad_norm_sq_le hor hcoco hγ hγL2 hx₀m hx₀lp s
  have hsum_pt : ∀ ω, ‖∑ s ∈ Finset.range t, grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 ≤
      (t : ℝ) * ∑ s ∈ Finset.range t, ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2 := fun ω ↦ by
    simpa [Finset.card_range] using
      norm_sum_sq_le_card_mul_sum_sq (Finset.range t) (fun s ↦ grad ω (sgdSeq gStoch γ x₀ s ω))
  have hx := fun s ↦ sgdSeq_stronglyMeasurable_memLp hor γ hx₀m hx₀lp s
  have hint_g : ∀ s, Integrable (fun ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2) P := fun s ↦
    (hx s).2.2.2.integrable_norm_pow two_ne_zero
  have hsum_grad_lp : MemLp (fun ω ↦ ∑ s ∈ Finset.range t, grad ω (sgdSeq gStoch γ x₀ s ω)) 2 P :=
    memLp_finsetSum_apply (Finset.range t) (fun s ω ↦ grad ω (sgdSeq gStoch γ x₀ s ω))
      fun s _ ↦ (hx s).2.2.2
  have hint_lhs : Integrable (fun ω ↦
      ‖∑ s ∈ Finset.range t, grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2) P :=
    hsum_grad_lp.integrable_norm_pow two_ne_zero
  have hint_rhs : Integrable (fun ω ↦
      (t : ℝ) * ∑ s ∈ Finset.range t, ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2) P :=
    (integrable_finsetSum (Finset.range t) fun s _ ↦ hint_g s).const_mul (t : ℝ)
  have hmono := condExp_mono (m := 𝒢 0) hint_lhs hint_rhs (ae_of_all P hsum_pt)
  have hsm := condExp_smul_apply (P := P) (𝒢 0) (t : ℝ)
    (fun ω ↦ ∑ s ∈ Finset.range t, ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2)
  have hfin := condExp_finsetSum_apply (P := P) (𝒢 0) (Finset.range t)
    (fun s ω ↦ ‖grad ω (sgdSeq gStoch γ x₀ s ω)‖ ^ 2) (fun s _ ↦ hint_g s)
  have hae2 : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range t,
      P[fun ω' ↦ ‖grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω ≤
        ‖grad ω (x₀ ω)‖ ^ 2 + 2 * (s : ℝ) * γ * L * ρ ^ 2 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ ↦ h2 s
  filter_upwards [h5, hmono, hsm, hfin, hae2] with ω h5ω hmω hsmω hfω haeω
  rw [hsmω, hfω] at hmω
  have hsum_le : ∑ s ∈ Finset.range t, P[fun ω' ↦ ‖grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω ≤
      ∑ s ∈ Finset.range t, (‖grad ω (x₀ ω)‖ ^ 2 + 2 * (s : ℝ) * γ * L * ρ ^ 2) :=
    Finset.sum_le_sum haeω
  have hsum_id : ∑ s ∈ Finset.range t, (‖grad ω (x₀ ω)‖ ^ 2 + 2 * (s : ℝ) * γ * L * ρ ^ 2) =
      (t : ℝ) * ‖grad ω (x₀ ω)‖ ^ 2 + ((t : ℝ) - 1) * (t : ℝ) * γ * L * ρ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2s : ∑ s ∈ Finset.range t, (2 : ℝ) * (s : ℝ) = ((t : ℝ) - 1) * (t : ℝ) := by
      have hnat : ∀ k : ℕ, ∑ s ∈ Finset.range k, 2 * s = k * (k - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          rcases k with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]; ring
      have hcast : (t * (t - 1) : ℕ) = ((t : ℝ) - 1) * (t : ℝ) := by
        have h1t : 1 ≤ t := htpos
        push_cast [h1t]; ring
      calc
        ∑ s ∈ Finset.range t, (2 : ℝ) * (s : ℝ) = ((∑ s ∈ Finset.range t, 2 * s : ℕ) : ℝ) := by
              push_cast; rfl
        _ = ((t * (t - 1) : ℕ) : ℝ) := by rw [hnat t]
        _ = ((t : ℝ) - 1) * (t : ℝ) := hcast
    have hfac : ∀ s ∈ Finset.range t,
        2 * (s : ℝ) * γ * L * ρ ^ 2 = (2 * (s : ℝ)) * (γ * L * ρ ^ 2) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, h2s]
    ring
  have hle1 : P[fun ω' ↦ ‖∑ s ∈ Finset.range t, grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω ≤
      (t : ℝ) ^ 2 * ‖grad ω (x₀ ω)‖ ^ 2 +
        ((t : ℝ) - 1) * (t : ℝ) ^ 2 * γ * L * ρ ^ 2 := by
    calc
      P[fun ω' ↦ ‖∑ s ∈ Finset.range t, grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω
          ≤ (t : ℝ) * ∑ s ∈ Finset.range t,
              P[fun ω' ↦ ‖grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω := hmω
      _ ≤ (t : ℝ) * ((t : ℝ) * ‖grad ω (x₀ ω)‖ ^ 2 + ((t : ℝ) - 1) * (t : ℝ) * γ * L * ρ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_id) (Nat.cast_nonneg t)
      _ = (t : ℝ) ^ 2 * ‖grad ω (x₀ ω)‖ ^ 2 + ((t : ℝ) - 1) * (t : ℝ) ^ 2 * γ * L * ρ ^ 2 := by
            ring
  have hle2 : ((t : ℝ) - 1) * (t : ℝ) ^ 2 * γ * L * ρ ^ 2 ≤
      ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2 := by
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
      linarith
    have hnn : 0 ≤ ((t : ℝ) - 1) * (t : ℝ) * γ * L * ρ ^ 2 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht1 (Nat.cast_nonneg t)) hγ.le)
        hor.L_nonneg) (sq_nonneg ρ)
    have ht_le : (t : ℝ) ≤ (t : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc
      ((t : ℝ) - 1) * (t : ℝ) ^ 2 * γ * L * ρ ^ 2
          = (((t : ℝ) - 1) * (t : ℝ) * γ * L * ρ ^ 2) * (t : ℝ) := by ring
      _ ≤ (((t : ℝ) - 1) * (t : ℝ) * γ * L * ρ ^ 2) * ((t : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left ht_le hnn
      _ = ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2 := by ring
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  calc
    P[fun ω' ↦ ‖x₀ ω' - sgdSeq gStoch γ x₀ t ω'‖ ^ 2 | 𝒢 0] ω
        ≤ γ ^ 2 * P[fun ω' ↦
              ‖∑ s ∈ Finset.range t, grad ω' (sgdSeq gStoch γ x₀ s ω')‖ ^ 2 | 𝒢 0] ω +
            γ ^ 2 * (t : ℝ) * ρ ^ 2 +
            ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ ^ 3 * L * ρ ^ 2 := h5ω
    _ ≤ γ ^ 2 * ((t : ℝ) ^ 2 * ‖grad ω (x₀ ω)‖ ^ 2 +
              ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ * L * ρ ^ 2) +
            γ ^ 2 * (t : ℝ) * ρ ^ 2 +
            ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * γ ^ 3 * L * ρ ^ 2 := by
          gcongr
          exact hle1.trans (add_le_add_right hle2 _)
    _ = γ ^ 2 * (t : ℝ) ^ 2 * ‖grad ω (x₀ ω)‖ ^ 2 +
          γ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ * L) * ρ ^ 2 := by
          ring

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure P] in
/-- **Geometric recursion unrolling** (`lemma:recursion-unrolling`, `1_arxiv.tex:1257-1273`):
if `0 < γ, A`, `0 ≤ B`, `γ * A ≤ 1`, and `a (p + 1) ≤ (1 - γ * A) * a p + γ ^ 2 * B` for all
`p < R`, then `a R ≤ (1 - γ * A) ^ R * a 0 + γ * B / A`. -/
theorem recursion_unrolling {γ A B : ℝ} (hγ : 0 < γ) (hA : 0 < A) (hB : 0 ≤ B)
    (hγA : γ * A ≤ 1) (a : ℕ → ℝ) :
    ∀ R : ℕ, (∀ p < R, a (p + 1) ≤ (1 - γ * A) * a p + γ ^ 2 * B) →
      a R ≤ (1 - γ * A) ^ R * a 0 + γ * B / A
  | 0, _ => by
    have hnn : 0 ≤ γ * B / A := div_nonneg (mul_nonneg hγ.le hB) hA.le
    simpa using hnn
  | R + 1, hrec => by
    have ih := recursion_unrolling hγ hA hB hγA a R (fun p hp ↦ hrec p (Nat.lt_succ_of_lt hp))
    have hstep := hrec R (Nat.lt_succ_self R)
    have hnn : 0 ≤ 1 - γ * A := sub_nonneg.mpr hγA
    have hid : (1 - γ * A) * (γ * B / A) + γ ^ 2 * B = γ * B / A := by
      field_simp [hA.ne']
      ring
    calc
      a (R + 1) ≤ (1 - γ * A) * a R + γ ^ 2 * B := hstep
      _ ≤ (1 - γ * A) * ((1 - γ * A) ^ R * a 0 + γ * B / A) + γ ^ 2 * B := by gcongr
      _ = (1 - γ * A) ^ (R + 1) * a 0 + ((1 - γ * A) * (γ * B / A) + γ ^ 2 * B) := by
            rw [pow_succ']; ring
      _ = (1 - γ * A) ^ (R + 1) * a 0 + γ * B / A := by rw [hid]

end AppendixB2Diff

end Papers.arxiv_2501_08263

end
