module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Papers.arxiv_2511_00680.ExtragradientTR

/-!
# Bounded Iterates and Final Oracle Complexity of Algorithm 3 (Variant II)

Formalization of Section 4.2.3 (Lemma 4.8, Theorem 4.9) and Appendix C (Lemma 4.8 proof) of
Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye, *Accelerating Trust-Region Methods: An Attempt
to Balance Global and Local Efficiency* (`main_arxiv.tex`,
`arXiv:2511.00680`), removing the boundedness assumptions `(M₀, G₀)` along `msATRRun` and deriving
the global `O(ε_f^{-2/7} log(1 / ε_g))` `(TR_+)` oracle complexity.

## Main declarations

- **Bounded iterates along Algorithm 3 (Lemma 4.8)**:
  `Papers.arxiv_2511_00680.msATRRun_grad_msY_le_G0`,
  `Papers.arxiv_2511_00680.lem_bounded_iterate`.
- **Final global `(TR_+)` oracle complexity (Theorem 4.9)**:
  `Papers.arxiv_2511_00680.thm_final_complexity_of_msatr`,
  `Papers.arxiv_2511_00680.thm_final_complexity_of_msatr_half`.

## Source correspondence

- `main_arxiv.tex` (Section 4.2.3, Appendix C):
  - Lemma 4.8: `msATRRun_grad_msY_le_G0`, `lem_bounded_iterate`.
  - Theorem 4.9: `thm_final_complexity_of_msatr`, `thm_final_complexity_of_msatr_half`.

## Formalization Notes

None (all results proved under standard Lean axioms; the degenerate case `x₀ = x^*`, where
`msM0 γ 0 = 0` and `msG0 f xStar M γ 0 = 0`, terminates immediately at iteration `k = 1` with
`x₁ = x^*` and `1` oracle call).
-/

@[expose] public section

open Optimization Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Uniform Boundedness Along Algorithm 3 -/

section BoundedIterates

variable {n : ℕ}

/-- Pointwise gradient bound `\eqref{eq.ub yk sigma}` along any convex combination `msY x v A σ`:
if `‖x - xStar‖ ≤ msM0 γ D₀` and `‖v - xStar‖ ≤ msM0 γ D₀`, then for all `A ≥ 0` and `σ > 0`,
`‖msY x v A σ - xStar‖ ≤ msM0 γ D₀` and `‖∇ f (msY x v A σ)‖ ≤ msG0 f xStar M γ D₀`. -/
theorem msATRRun_grad_msY_le_G0 {f : EuclideanSpace ℝ (Fin n) → ℝ} {M γ D₀ : ℝ}
    (hf : HasLipschitzHessian f M) {xStar : EuclideanSpace ℝ (Fin n)}
    (hsolv : IsSolvable f xStar)
    {x v : EuclideanSpace ℝ (Fin n)} {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hx : ‖x - xStar‖ ≤ msM0 γ D₀) (hv : ‖v - xStar‖ ≤ msM0 γ D₀) :
    ‖msY x v A σ - xStar‖ ≤ msM0 γ D₀ ∧ ‖∇ f (msY x v A σ)‖ ≤ msG0 f xStar M γ D₀ := by
  have hM := hf.M_pos
  have hτ_nn : 0 ≤ msTau A σ := (msTau_pos hA hσ).le
  have hτ_le : msTau A σ ≤ 1 := msTau_le_one hA
  have hy_norm : ‖msY x v A σ - xStar‖ ≤ msM0 γ D₀ := by
    rw [msY_sub_eq]
    calc ‖(1 - msTau A σ) • (x - xStar) + msTau A σ • (v - xStar)‖
        ≤ ‖(1 - msTau A σ) • (x - xStar)‖ + ‖msTau A σ • (v - xStar)‖ := norm_add_le _ _
      _ = (1 - msTau A σ) * ‖x - xStar‖ + msTau A σ * ‖v - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ_le),
            Real.norm_of_nonneg hτ_nn]
      _ ≤ (1 - msTau A σ) * msM0 γ D₀ + msTau A σ * msM0 γ D₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hτ_le))
            (mul_le_mul_of_nonneg_left hv hτ_nn)
      _ = msM0 γ D₀ := by ring
  refine ⟨hy_norm, ?_⟩
  have htay := lipschitz_first_order_exp hf xStar (msY x v A σ)
  rw [hsolv.grad_eq_zero hf.contDiff, sub_zero] at htay
  have htri : ‖∇ f (msY x v A σ)‖ ≤
      ‖gradHessian f xStar (msY x v A σ - xStar)‖ + (M / 2 : ℝ) * ‖msY x v A σ - xStar‖ ^ 2 := by
    calc ‖∇ f (msY x v A σ)‖
        = ‖(∇ f (msY x v A σ) - gradHessian f xStar (msY x v A σ - xStar)) +
            gradHessian f xStar (msY x v A σ - xStar)‖ := by abel_nf
      _ ≤ ‖∇ f (msY x v A σ) - gradHessian f xStar (msY x v A σ - xStar)‖ +
            ‖gradHessian f xStar (msY x v A σ - xStar)‖ := norm_add_le _ _
      _ ≤ (M / 2 : ℝ) * ‖msY x v A σ - xStar‖ ^ 2 +
            ‖gradHessian f xStar (msY x v A σ - xStar)‖ := add_le_add htay le_rfl
      _ = _ := add_comm _ _
  have hlin : ‖gradHessian f xStar (msY x v A σ - xStar)‖ ≤
      msM0 γ D₀ * ‖gradHessian f xStar‖ := by
    calc ‖gradHessian f xStar (msY x v A σ - xStar)‖
        ≤ ‖gradHessian f xStar‖ * ‖msY x v A σ - xStar‖ := (gradHessian f xStar).le_opNorm _
      _ ≤ ‖gradHessian f xStar‖ * msM0 γ D₀ := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = msM0 γ D₀ * ‖gradHessian f xStar‖ := mul_comm _ _
  have hsq : (M / 2 : ℝ) * ‖msY x v A σ - xStar‖ ^ 2 ≤ (M / 2 : ℝ) * (msM0 γ D₀) ^ 2 := by
    gcongr
  rw [msG0_def]
  linarith

private lemma ms_sqrt_A_sub_ge_local {A_i A_next σ_i : ℝ}
    (hAi : 0 ≤ A_i) (hσ : 0 < σ_i) (hstep : A_next = A_i + msAlpha A_i σ_i) :
    1 / (2 * Real.sqrt σ_i) ≤ Real.sqrt A_next - Real.sqrt A_i := by
  have hle := le_msAlpha hAi hσ
  have h4 : 1 / (4 * σ_i) ≤ 1 / (2 * σ_i) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hs_pos : 0 < Real.sqrt σ_i := Real.sqrt_pos.mpr hσ
  have hsq : (Real.sqrt A_i + 1 / (2 * Real.sqrt σ_i)) ^ 2 =
      A_i + 1 / (4 * σ_i) + Real.sqrt (A_i / σ_i) := by
    rw [add_sq, Real.sq_sqrt hAi, div_pow, one_pow, mul_pow, Real.sq_sqrt hσ.le,
      Real.sqrt_div hAi]
    field_simp [hs_pos.ne']
    ring
  have hle_sq : (Real.sqrt A_i + 1 / (2 * Real.sqrt σ_i)) ^ 2 ≤ A_next := by
    rw [hsq, hstep]; linarith
  linarith [Real.le_sqrt_of_sq_le hle_sq]

private lemma ms_sqrt_sum_le_sum_sqrt {s : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.sqrt (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum_s : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha_s
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
    have hsq : a x + ∑ i ∈ s, a i ≤ (Real.sqrt (a x) + ∑ i ∈ s, Real.sqrt (a i)) ^ 2 := by
      have hsum_sqrt_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (a i) :=
        Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (a i)
      have ih_sq : ∑ i ∈ s, a i ≤ (∑ i ∈ s, Real.sqrt (a i)) ^ 2 := by
        have h := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i ∈ s, a i)]) (ih ha_s)
        rwa [Real.sq_sqrt hsum_s] at h
      rw [add_sq, Real.sq_sqrt hax]
      have hcross : 0 ≤ 2 * Real.sqrt (a x) * ∑ i ∈ s, Real.sqrt (a i) :=
        mul_nonneg (by positivity) hsum_sqrt_nn
      linarith
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _), hsq⟩

private lemma ms_x_bound_of_weights {x₀ xStar : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : 0 < γ) {m : ℕ} (x v : ℕ → EuclideanSpace ℝ (Fin n)) (A σ : ℕ → ℝ)
    (d : ℕ → EuclideanSpace ℝ (Fin n)) (hA0 : A 0 = 0)
    (hA_succ : ∀ i ≤ m, A (i + 1) = A i + msAlpha (A i) (σ i))
    (hσ_pos : ∀ i ≤ m, 0 < σ i)
    (hx_step : ∀ i ≤ m, x (i + 1) = msY (x i) (v i) (A i) (σ i) + d i)
    (hv_bound : ∀ i ≤ m, ‖v i - xStar‖ ≤ ‖x₀ - xStar‖)
    (henergy : (3 * γ / 8 : ℝ) * ∑ i ∈ Finset.range (m + 1), A (i + 1) * σ i * ‖d i‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) :
    ‖x (m + 1) - xStar‖ ≤ msM0 γ ‖x₀ - xStar‖ := by
  set D₀ : ℝ := ‖x₀ - xStar‖
  have hD₀ : 0 ≤ D₀ := norm_nonneg _
  have hA_nn : ∀ i ≤ m + 1, 0 ≤ A i := fun i hi ↦ by
    induction i with
    | zero => rw [hA0]
    | succ j ih =>
      rw [hA_succ j (by omega)]
      exact add_nonneg (ih (by omega)) (msAlpha_nonneg _ _)
  have hA_pos : ∀ i ≤ m, 0 < A (i + 1) := fun i hi ↦ by
    rw [hA_succ i hi]
    exact add_pos_of_nonneg_of_pos (hA_nn i (Nat.le_succ_of_le hi)) (msAlpha_pos _ (hσ_pos i hi))
  have hA_mono : ∀ i ≤ m + 1, A i ≤ A (m + 1) := fun i hi ↦ by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
    induction t generalizing i with
    | zero => rw [add_zero] at ht; rw [ht]
    | succ t ih =>
      have hi1 : i + 1 ≤ m + 1 := by omega
      have hle_next : A i ≤ A (i + 1) := by
        rw [hA_succ i (by omega)]
        exact le_add_of_nonneg_right (msAlpha_nonneg _ _)
      exact hle_next.trans (ih (i + 1) hi1 (by omega))
  have htele_step : ∀ i ≤ m,
      A (i + 1) * (‖x (i + 1) - xStar‖ - D₀) - A i * (‖x i - xStar‖ - D₀) ≤
        A (i + 1) * ‖d i‖ := fun i hi ↦ by
    have hAi_nn := hA_nn i (Nat.le_succ_of_le hi)
    have hAi1_pos := hA_pos i hi
    have hσi := hσ_pos i hi
    have hy_comb := msY_eq_convex_comb (x i) (v i) hAi_nn hσi
    rw [← hA_succ i hi] at hy_comb
    have hcomb_eq : x (i + 1) - xStar =
        (A i / A (i + 1)) • (x i - xStar) +
          (msAlpha (A i) (σ i) / A (i + 1)) • (v i - xStar) + d i := by
      rw [hx_step i hi, hy_comb]
      have hcoef : (A i / A (i + 1) + msAlpha (A i) (σ i) / A (i + 1)) • xStar = xStar := by
        rw [← add_div, ← hA_succ i hi, div_self hAi1_pos.ne', one_smul]
      calc (A i / A (i + 1)) • x i + (msAlpha (A i) (σ i) / A (i + 1)) • v i + d i - xStar
          = ((A i / A (i + 1)) • x i + (msAlpha (A i) (σ i) / A (i + 1)) • v i -
              ((A i / A (i + 1)) • xStar + (msAlpha (A i) (σ i) / A (i + 1)) • xStar)) + d i := by
            nth_rw 1 [← hcoef]
            rw [add_smul]; abel
        _ = (A i / A (i + 1)) • (x i - xStar) +
              (msAlpha (A i) (σ i) / A (i + 1)) • (v i - xStar) + d i := by module
    have htri : ‖x (i + 1) - xStar‖ ≤
        (A i / A (i + 1)) * ‖x i - xStar‖ +
          (msAlpha (A i) (σ i) / A (i + 1)) * ‖v i - xStar‖ + ‖d i‖ := by
      rw [hcomb_eq]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hAi_nn hAi1_pos.le),
        Real.norm_of_nonneg (div_nonneg (msAlpha_nonneg _ _) hAi1_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left htri hAi1_pos.le
    have hlhs : A (i + 1) * ((A i / A (i + 1)) * ‖x i - xStar‖ +
        (msAlpha (A i) (σ i) / A (i + 1)) * ‖v i - xStar‖ + ‖d i‖) =
        A i * ‖x i - xStar‖ + msAlpha (A i) (σ i) * ‖v i - xStar‖ + A (i + 1) * ‖d i‖ := by
      field_simp [hAi1_pos.ne']
    have hv_le : msAlpha (A i) (σ i) * ‖v i - xStar‖ ≤ msAlpha (A i) (σ i) * D₀ :=
      mul_le_mul_of_nonneg_left (hv_bound i hi) (msAlpha_nonneg _ _)
    rw [hlhs] at hmul
    have hA_eq := hA_succ i hi
    rw [mul_sub, mul_sub]
    nth_rw 2 [hA_eq]
    rw [add_mul]
    linarith
  have hsum_tele : A (m + 1) * (‖x (m + 1) - xStar‖ - D₀) ≤
      ∑ i ∈ Finset.range (m + 1), A (i + 1) * ‖d i‖ := by
    have hsum := Finset.sum_le_sum fun i hi ↦
      htele_step i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [Finset.sum_range_sub (fun i ↦ A i * (‖x i - xStar‖ - D₀)) (m + 1), hA0, zero_mul,
      sub_zero] at hsum
    exact hsum
  have hsum_d_sq : (∑ i ∈ Finset.range (m + 1), A (i + 1) * ‖d i‖) ^ 2 ≤
      (∑ i ∈ Finset.range (m + 1), A (i + 1) / σ i) *
        ∑ i ∈ Finset.range (m + 1), A (i + 1) * σ i * ‖d i‖ ^ 2 := by
    let u : ℕ → ℝ := fun i ↦ Real.sqrt (A (i + 1) / σ i)
    let w : ℕ → ℝ := fun i ↦ Real.sqrt (A (i + 1) * σ i * ‖d i‖ ^ 2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1)) u w
    have hprod_eq : ∑ i ∈ Finset.range (m + 1), u i * w i =
        ∑ i ∈ Finset.range (m + 1), A (i + 1) * ‖d i‖ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hAi1 := hA_pos i him
      have hσi := hσ_pos i him
      dsimp only [u, w]
      rw [← Real.sqrt_mul (by positivity)]
      have harg : (A (i + 1) / σ i) * (A (i + 1) * σ i * ‖d i‖ ^ 2) =
          (A (i + 1) * ‖d i‖) ^ 2 := by
        field_simp [hσi.ne']
      rw [harg, Real.sqrt_sq (mul_nonneg hAi1.le (norm_nonneg _))]
    have hu_sq : ∑ i ∈ Finset.range (m + 1), u i ^ 2 =
        ∑ i ∈ Finset.range (m + 1), A (i + 1) / σ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hAi1 := hA_pos i him; have hσi := hσ_pos i him
      exact Real.sq_sqrt (by positivity)
    have hw_sq : ∑ i ∈ Finset.range (m + 1), w i ^ 2 =
        ∑ i ∈ Finset.range (m + 1), A (i + 1) * σ i * ‖d i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hAi1 := hA_pos i him; have hσi := hσ_pos i him
      exact Real.sq_sqrt (by positivity)
    rwa [hprod_eq, hu_sq, hw_sq] at hcs
  have hsum_inv_A : ∑ i ∈ Finset.range (m + 1), A (i + 1) / σ i ≤
      A (m + 1) * ∑ i ∈ Finset.range (m + 1), 1 / σ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hσi := hσ_pos i him
    calc A (i + 1) / σ i = A (i + 1) * (1 / σ i) := by ring
      _ ≤ A (m + 1) * (1 / σ i) :=
          mul_le_mul_of_nonneg_right (hA_mono (i + 1) (Nat.succ_le_succ him)) (by positivity)
  have hsum_energy : ∑ i ∈ Finset.range (m + 1), A (i + 1) * σ i * ‖d i‖ ^ 2 ≤
      4 / (3 * γ) * D₀ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 8 / (3 * γ))
    refine hmul.trans' (le_of_eq ?_) |>.trans (le_of_eq ?_)
    · field_simp [hγ.ne']
    · dsimp only [D₀]; ring
  have hsqrt_inv : Real.sqrt (∑ i ∈ Finset.range (m + 1), 1 / σ i) ≤
      2 * Real.sqrt (A (m + 1)) := by
    have hsub := ms_sqrt_sum_le_sum_sqrt (s := Finset.range (m + 1)) (a := fun i ↦ 1 / σ i)
      fun i hi ↦ by have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); exact (one_div_pos.mpr
        (hσ_pos i him)).le
    have htele_sqrt : (∑ i ∈ Finset.range (m + 1), 1 / (2 * Real.sqrt (σ i))) ≤
        Real.sqrt (A (m + 1)) := by
      have h1 := Finset.sum_le_sum (s := Finset.range (m + 1))
        (f := fun i ↦ 1 / (2 * Real.sqrt (σ i)))
        (g := fun i ↦ Real.sqrt (A (i + 1)) - Real.sqrt (A i)) fun i hi ↦ by
        have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact ms_sqrt_A_sub_ge_local (hA_nn i (Nat.le_succ_of_le him)) (hσ_pos i him)
          (hA_succ i him)
      rwa [Finset.sum_range_sub (fun i ↦ Real.sqrt (A i)) (m + 1), hA0, Real.sqrt_zero,
        sub_zero] at h1
    have hsum_eq : ∑ i ∈ Finset.range (m + 1), Real.sqrt (1 / σ i) =
        2 * ∑ i ∈ Finset.range (m + 1), 1 / (2 * Real.sqrt (σ i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
    linarith
  have hsum_d_le : ∑ i ∈ Finset.range (m + 1), A (i + 1) * ‖d i‖ ≤
      (4 / Real.sqrt (3 * γ)) * D₀ * A (m + 1) := by
    have hAm1_nn := hA_nn (m + 1) le_rfl
    have hinv_nn : 0 ≤ ∑ i ∈ Finset.range (m + 1), 1 / σ i :=
      Finset.sum_nonneg fun i hi ↦ by
        have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (one_div_pos.mpr (hσ_pos i him)).le
    have hen_nn : 0 ≤ ∑ i ∈ Finset.range (m + 1), A (i + 1) * σ i * ‖d i‖ ^ 2 :=
      Finset.sum_nonneg fun i hi ↦ by
        have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have := hA_pos i him; have := hσ_pos i him; positivity
    have hsq_rhs : (∑ i ∈ Finset.range (m + 1), A (i + 1) * ‖d i‖) ^ 2 ≤
        (A (m + 1) * ∑ i ∈ Finset.range (m + 1), 1 / σ i) * (4 / (3 * γ) * D₀ ^ 2) :=
      hsum_d_sq.trans (mul_le_mul hsum_inv_A hsum_energy hen_nn (mul_nonneg hAm1_nn hinv_nn))
    have hrt := Real.le_sqrt_of_sq_le hsq_rhs
    rw [Real.sqrt_mul (mul_nonneg hAm1_nn hinv_nn), Real.sqrt_mul hAm1_nn,
      Real.sqrt_mul (by positivity : 0 ≤ 4 / (3 * γ)), Real.sqrt_sq hD₀] at hrt
    have hrt4 : Real.sqrt (4 / (3 * γ)) = 2 / Real.sqrt (3 * γ) := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt4] at hrt
    calc ∑ i ∈ Finset.range (m + 1), A (i + 1) * ‖d i‖
        ≤ Real.sqrt (A (m + 1)) * Real.sqrt (∑ i ∈ Finset.range (m + 1), 1 / σ i) *
            ((2 / Real.sqrt (3 * γ)) * D₀) := hrt
      _ ≤ Real.sqrt (A (m + 1)) * (2 * Real.sqrt (A (m + 1))) *
            ((2 / Real.sqrt (3 * γ)) * D₀) := by gcongr
      _ = (4 / Real.sqrt (3 * γ)) * D₀ * (Real.sqrt (A (m + 1)) * Real.sqrt (A (m + 1))) := by
          ring
      _ = (4 / Real.sqrt (3 * γ)) * D₀ * A (m + 1) := by rw [Real.mul_self_sqrt hAm1_nn]
  have hAm1_pos := hA_pos m le_rfl
  have hsub_le : ‖x (m + 1) - xStar‖ - D₀ ≤ (4 / Real.sqrt (3 * γ)) * D₀ := by
    have h1 := hsum_tele.trans hsum_d_le
    rw [mul_comm ((4 / Real.sqrt (3 * γ)) * D₀) (A (m + 1))] at h1
    exact le_of_mul_le_mul_left h1 hAm1_pos
  rw [msM0_def]
  linarith

private lemma msRBRun_earlyTerm_eq_init (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) (k : ℕ) (s : MSRBState n) :
    (msRBRun f x v A M η θ k s).earlyTerm = s.earlyTerm := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [msRBRun_succ]
    set cur := msRBRun f x v A M η θ k s
    by_cases hd : cur.done = true
    · rw [msRBStep_of_done hd]
      exact ih
    · rw [msRBStep_def, Bool.eq_false_iff.mpr hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact ih

private lemma msATRRun_eq_xStar_of_init_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {M θ η γ epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (hθ : 1 < θ) (heps : 0 < epsG) (k : ℕ) :
    msATRRun f M 0 0 θ η γ epsG xStar (k + 1) =
      ⟨xStar, xStar, 0, 0, true, 1⟩ ∧
    (msATRRun f M 0 0 θ η γ epsG xStar k).x = xStar ∧
    (msATRRun f M 0 0 θ η γ epsG xStar k).v = xStar ∧
    (msATRRun f M 0 0 θ η γ epsG xStar k).A = 0 := by
  have hM := hf.M_pos
  set σMin := msSigmaMin M epsG θ
  have hσMin_pos : 0 < σMin := msSigmaMin_pos hM heps hθ
  have hgrad0 : ∇ f xStar = 0 := hsolv.grad_eq_zero hf.contDiff
  have hKKT : IsTRPlusKKT f (msY xStar xStar 0 σMin) σMin (σMin / M) 0 0 := by
    rw [msY_zero_left xStar xStar hσMin_pos, isTRPlusKKT_iff, Optimization.isTrBallOpKKT_iff]
    refine ⟨le_rfl, by simp [(div_pos hσMin_pos hM).le], zero_mul _, by simp [hgrad0], fun v ↦ ?_⟩
    have hH := Optimization.isPositive_gradHessian_of_convexOn hf_conv hf.contDiff xStar
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, zero_smul, add_zero,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    exact add_nonneg (hH.inner_nonneg_right v) (mul_nonneg hσMin_pos.le (sq_nonneg _))
  have hpair : trPlusPair f (msY xStar xStar 0 σMin) σMin (σMin / M) = (0, 0) :=
    trPlusPair_eq_of_isTRPlusKKT hf_conv hf.contDiff hσMin_pos (div_pos hσMin_pos hM) hKKT
  have hlam_le : (trPlusPair f (msY xStar xStar 0 σMin) σMin (σMin / M)).2 ≤ (θ - 1) * σMin := by
    rw [hpair]; exact mul_nonneg (sub_nonneg.mpr hθ.le) hσMin_pos.le
  have hinit_eq : msRBInit f xStar xStar 0 M 0 η θ epsG =
      ⟨σMin, msSigmaMax M 0 η, σMin, 0, 0, true, true, 1⟩ := by
    rw [msRBInit_def]; dsimp only
    split_ifs with h
    · rw [hpair]
    · exact absurd hlam_le h
  have hexec_eq : msRBExec f xStar xStar 0 θ η 0 0 M epsG =
      (xStar, σMin, 0, 0, true, 1) := by
    rw [msRBExec_def, hinit_eq, msRBRun_of_done _ rfl]
    dsimp only
    rw [msY_zero_left xStar xStar hσMin_pos, add_zero]
  have h1_eq : msATRRun f M 0 0 θ η γ epsG xStar 1 = ⟨xStar, xStar, 0, 0, true, 1⟩ := by
    rw [msATRRun_succ, msATRRun_zero, msATRInit_def,
      msATRStep_of_not_terminated_et_true rfl (by rw [hexec_eq])]
    dsimp only; rw [hexec_eq]; rfl
  have hsucc_eq : ∀ m, msATRRun f M 0 0 θ η γ epsG xStar (m + 1) =
      ⟨xStar, xStar, 0, 0, true, 1⟩ := fun m ↦ by
    induction m with
    | zero => exact h1_eq
    | succ m ih => rw [msATRRun_succ, ih, msATRStep_of_terminated _ _ _ _ _ _ _ _ rfl]
  refine ⟨hsucc_eq k, ?_⟩
  rcases k with _ | k
  · simp [msATRRun_zero, msATRInit_def]
  · rw [hsucc_eq k]; exact ⟨rfl, rfl, rfl⟩

/-- **Uniform iterate boundedness along Algorithm 3**:
under `HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `IsSolvable f xStar`, `1 < θ`,
`0 < η < 1`, `0 < γ ≤ 1 / θ`, and `0 < epsG`, setting `M₀ = msM0 γ ‖x₀ - xStar‖` and
`G₀ = msG0 f xStar M γ ‖x₀ - xStar‖`, for EVERY `k : ℕ` (both non-terminated and terminated):
- `‖st.x - xStar‖ ≤ M₀` and `‖st.v - xStar‖ ≤ ‖x₀ - xStar‖`;
- `‖msY st.x st.v st.A σ - xStar‖ ≤ M₀` and `‖∇ f (msY st.x st.v st.A σ)‖ ≤ G₀` for all `σ > 0`;
- if `st.terminated = false` and `k ≥ 1`, all prior steps `i < k` executed valid R&B bisection
  returning `ET = false`, `0 < σ_i`, `IsTRPlusKKT`, `0 ≤ λ_i ≤ (θ - 1) σ_i`, and
  `(η / M) σ_i ≤ ‖d_i‖`. -/
theorem lem_bounded_iterate {f : EuclideanSpace ℝ (Fin n) → ℝ} {M θ η γ epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hθ : 1 < θ) (hη : 0 < η) (hη1 : η < 1)
    (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ) (heps : 0 < epsG) :
    let D₀ := ‖x₀ - xStar‖
    let M₀ := msM0 γ D₀
    let G₀ := msG0 f xStar M γ D₀
    ∀ k : ℕ,
      let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
      ‖st.x - xStar‖ ≤ M₀ ∧ ‖st.v - xStar‖ ≤ D₀ ∧
      (∀ σ > 0, ‖msY st.x st.v st.A σ - xStar‖ ≤ M₀ ∧ ‖∇ f (msY st.x st.v st.A σ)‖ ≤ G₀) ∧
      (st.terminated = false → ∀ i < k,
        let sti := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
        let res := msRBExec f sti.x sti.v sti.A θ η G₀ M₀ M epsG
        res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
          IsTRPlusKKT f (msY sti.x sti.v sti.A res.2.1) res.2.1 (res.2.1 / M)
            res.2.2.1 res.2.2.2.1 ∧
          0 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧
          (η / M) * res.2.1 ≤ ‖res.2.2.1‖ ∧
          res.1 = msY sti.x sti.v sti.A res.2.1 + res.2.2.1) := by
  intro D₀ M₀ G₀
  have hM := hf.M_pos
  rcases eq_or_lt_of_le (norm_nonneg (x₀ - xStar)) with hD0_eq | hD₀_pos
  · have hx₀_eq : x₀ = xStar := sub_eq_zero.mp (norm_eq_zero.mp hD0_eq.symm)
    have hD₀0 : D₀ = 0 := by simp [D₀, hx₀_eq]
    have hM₀0 : M₀ = 0 := by simp [M₀, hD₀0]
    have hG₀0 : G₀ = 0 := by simp [G₀, hD₀0]
    rw [hx₀_eq, hD₀0, hM₀0, hG₀0]
    intro k
    obtain ⟨_, hx_eq, hv_eq, hA_eq⟩ :=
      msATRRun_eq_xStar_of_init_eq hf hf_conv hsolv hθ heps k
    refine ⟨by rw [hx_eq, sub_self, norm_zero], by rw [hv_eq, sub_self, norm_zero],
      fun σ hσ ↦ ?_, fun hnt i hi ↦ ?_⟩
    · rw [hx_eq, hv_eq, hA_eq, msY_zero_left xStar xStar hσ, sub_self, norm_zero,
        hsolv.grad_eq_zero hf.contDiff, norm_zero]
      exact ⟨le_rfl, le_rfl⟩
    · exfalso
      have h1_nt := msATRRun_not_terminated_le (Nat.succ_le_of_lt hi) hnt
      have h1_eq :=
        (msATRRun_eq_xStar_of_init_eq (η := η) (γ := γ) hf hf_conv hsolv hθ heps i).1
      rw [Nat.succ_eq_add_one, h1_eq] at h1_nt
      simp at h1_nt
  · have hM₀_pos : 0 < M₀ := msM0_pos hD₀_pos
    have hG₀_pos : 0 < G₀ := msG0_pos f xStar hM hD₀_pos
    have hmain : ∀ k : ℕ,
        let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
        ‖st.x - xStar‖ ≤ M₀ ∧ ‖st.v - xStar‖ ≤ D₀ ∧
        (st.terminated = false → ∀ i < k,
          let sti := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
          let res := msRBExec f sti.x sti.v sti.A θ η G₀ M₀ M epsG
          res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
            IsTRPlusKKT f (msY sti.x sti.v sti.A res.2.1) res.2.1 (res.2.1 / M)
              res.2.2.1 res.2.2.2.1 ∧
            0 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧
            (η / M) * res.2.1 ≤ ‖res.2.2.1‖ ∧
            res.1 = msY sti.x sti.v sti.A res.2.1 + res.2.2.1) := by
      intro k
      induction k with
      | zero =>
        simp only [msATRRun_zero, msATRInit_def]
        exact ⟨le_msM0 hD₀_pos.le, le_rfl, fun _ i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      | succ k ih =>
        obtain ⟨ih_x, ih_v, ih_steps⟩ := ih
        set stk := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
        set resk := msRBExec f stk.x stk.v stk.A θ η G₀ M₀ M epsG
        by_cases hk_term : stk.terminated = true
        · rw [msATRRun_succ, msATRStep_of_terminated _ _ _ _ _ _ _ _ hk_term]
          exact ⟨ih_x, ih_v, fun hnt ↦ by simp [hk_term] at hnt⟩
        · have hk_nt : stk.terminated = false := Bool.eq_false_iff.mpr hk_term
          have hih := ih_steps hk_nt
          have hgrad_k : ∀ σ > 0, ‖∇ f (msY stk.x stk.v stk.A σ)‖ ≤ G₀ := fun σ hσ ↦
            (msATRRun_grad_msY_le_G0 hf hsolv (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ k)
              hσ ih_x (ih_v.trans (le_msM0 hD₀_pos.le))).2
          have hpre_steps : ∀ i < k,
              let sti := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
              let resi := msRBExec f sti.x sti.v sti.A θ η G₀ M₀ M epsG
              resi.2.2.2.2.1 = false ∧ 0 < resi.2.1 ∧
                IsTRPlusKKT f (msY sti.x sti.v sti.A resi.2.1) resi.2.1 (resi.2.1 / M)
                  resi.2.2.1 resi.2.2.2.1 ∧
                resi.2.2.2.1 ≤ (θ - 1) * resi.2.1 := fun i hi ↦ by
            have h := hih i hi
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
          have hest_k := lem_ms_estimate hf hf_conv hsolv hγ hγθ k hk_nt hpre_steps
          by_cases het_k : resk.2.2.2.2.1 = true
          · have hstep_eq : msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1) =
                ⟨resk.1, stk.v, stk.A, stk.k, true, stk.oracleCalls + resk.2.2.2.2.2⟩ := by
              rw [msATRRun_succ, msATRStep_of_not_terminated_et_true hk_nt het_k]
            set σMin := msSigmaMin M epsG θ
            have hσMin_pos : 0 < σMin := msSigmaMin_pos hM heps hθ
            set init := msRBInit f stk.x stk.v stk.A M G₀ η θ epsG
            have hinit_et : init.earlyTerm = true := by
              have heq := msRBRun_earlyTerm_eq_init (f := f) stk.x stk.v stk.A M η θ
                (msRBNumSteps θ η G₀ M₀ M epsG) init
              dsimp only [resk] at het_k
              rw [msRBExec_def] at het_k
              dsimp only at het_k
              rwa [heq] at het_k
            set p := trPlusPair f (msY stk.x stk.v stk.A σMin) σMin (σMin / M)
            have hlam_le : p.2 ≤ (θ - 1) * σMin := by
              by_contra hnot
              have hinit_f : init.earlyTerm = false := by
                dsimp only [init]; rw [msRBInit_def]; dsimp only
                split_ifs with h <;> [exact absurd h hnot; rfl]
              rw [hinit_f] at hinit_et; simp at hinit_et
            have hinit_eq : init = ⟨σMin, msSigmaMax M G₀ η, σMin, p.1, p.2, true, true, 1⟩ := by
              dsimp only [init]; rw [msRBInit_def]; dsimp only
              split_ifs with h <;> [rfl; exact absurd hlam_le h]
            have hresk_eq : resk = (msY stk.x stk.v stk.A σMin + p.1, σMin, p.1, p.2, true, 1) := by
              rw [show resk = msRBExec f stk.x stk.v stk.A θ η G₀ M₀ M epsG from rfl,
                msRBExec_def, show msRBRun f stk.x stk.v stk.A M η θ
                  (msRBNumSteps θ η G₀ M₀ M epsG) init = init from
                    msRBRun_of_done _ (by rw [hinit_eq]),
                hinit_eq]
            have hKKT_k := trPlusPair_isTRPlusKKT hf_conv hf.contDiff (msY stk.x stk.v stk.A σMin)
              hσMin_pos.le (Or.inl (div_pos hσMin_pos hM))
            have hest_step := lem_ms_estimate_step hf hf_conv
              (msATRRun_A_nonneg f M G₀ M₀ θ η γ epsG x₀ k) hσMin_pos hγ hγθ (xStar := xStar)
              hKKT_k hlam_le
            let xS : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
              if i ≤ k then (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x else resk.1
            let vS : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
              if i ≤ k then (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
              else stk.v - (γ * msAlpha stk.A σMin) • ∇ f resk.1
            let AS : ℕ → ℝ := fun i ↦
              if i ≤ k then (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A else stk.A + msAlpha stk.A σMin
            let σS : ℕ → ℝ := fun i ↦
              if i < k then
                (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                  (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                  (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1
              else σMin
            let dS : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
              if i < k then
                (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                  (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                  (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1
              else p.1
            have hx_ub : ‖resk.1 - xStar‖ ≤ M₀ := by
              have hx_ub_aux : ‖xS (k + 1) - xStar‖ ≤ M₀ := by
                refine ms_x_bound_of_weights hγ (m := k) xS vS AS σS dS
                  (by simp [AS, msATRInit_def])
                  (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_
                · by_cases hik : i < k
                  · have hi_le : i ≤ k := hik.le
                    have hi1_le : i + 1 ≤ k := hik
                    have hint := msATRRun_not_terminated_le hi_le hk_nt
                    have hres_i := hih i hik
                    simp only [AS, hi_le, hi1_le, ↓reduceIte]
                    rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hint hres_i.1]
                    simp only [σS, hik, ↓reduceIte]
                  · have hik_eq : i = k := by omega
                    rw [hik_eq]
                    simp [AS, σS]
                    rfl
                · by_cases hik : i < k
                  · simp [σS, hik, (hih i hik).2.1]
                  · simp [σS, hik, hσMin_pos]
                · by_cases hik : i < k
                  · have hi_le : i ≤ k := hik.le
                    have hi1_le : i + 1 ≤ k := hik
                    have hint := msATRRun_not_terminated_le hi_le hk_nt
                    have hres_i := hih i hik
                    simp only [xS, vS, AS, σS, dS, hi_le, hi1_le, hik, ↓reduceIte]
                    rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hint hres_i.1]
                    exact hres_i.2.2.2.2.2.2
                  · have hik_eq : i = k := by omega
                    rw [hik_eq]
                    simp [xS, vS, AS, σS, dS, show ¬ k + 1 ≤ k by omega, hresk_eq]
                    rfl
                · by_cases hik : i < k
                  · simp only [vS, hik.le, ↓reduceIte]
                    have hi_nt := msATRRun_not_terminated_le hik.le hk_nt
                    have hi_pre : ∀ j < i,
                        let stj := msATRRun f M G₀ M₀ θ η γ epsG x₀ j
                        let resj := msRBExec f stj.x stj.v stj.A θ η G₀ M₀ M epsG
                        resj.2.2.2.2.1 = false ∧ 0 < resj.2.1 ∧
                          IsTRPlusKKT f (msY stj.x stj.v stj.A resj.2.1) resj.2.1 (resj.2.1 / M)
                            resj.2.2.1 resj.2.2.2.1 ∧
                          resj.2.2.2.1 ≤ (θ - 1) * resj.2.1 := fun j hj ↦
                      hpre_steps j (hj.trans hik)
                    exact (lem_ms_estimate hf hf_conv hsolv hγ hγθ i hi_nt hi_pre).2.2
                  · obtain rfl : i = k := by omega
                    simpa only [vS, le_rfl, ↓reduceIte] using hest_k.2.2
                · have hest_k1 : γ * (stk.A + msAlpha stk.A σMin) *
                      (f (msY stk.x stk.v stk.A σMin + p.1) - f xStar) +
                      (1 / 2 : ℝ) * ‖stk.v - (γ * msAlpha stk.A σMin) • ∇ f resk.1 - xStar‖ ^ 2 +
                      (3 * γ / 8 : ℝ) * ∑ i ∈ Finset.range (k + 1),
                        AS (i + 1) * σS i * ‖dS i‖ ^ 2 ≤
                      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
                    have hsum_split : ∑ i ∈ Finset.range (k + 1), AS (i + 1) * σS i * ‖dS i‖ ^ 2 =
                        (∑ i ∈ Finset.range k,
                          (msATRRun f M G₀ M₀ θ η γ epsG x₀ (i + 1)).A *
                            (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                              (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                              (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1 *
                            ‖(msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                              (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                              (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A
                                θ η G₀ M₀ M epsG).2.2.1‖ ^ 2) +
                          (stk.A + msAlpha stk.A σMin) * σMin * ‖p.1‖ ^ 2 := by
                      rw [Finset.sum_range_succ]
                      congr 1
                      · refine Finset.sum_congr rfl fun i hi ↦ ?_
                        have hik := Finset.mem_range.mp hi
                        simp only [AS, σS, dS, hik, Nat.succ_le_of_lt hik, ↓reduceIte]
                      · simp [AS, σS, dS]
                    rw [hsum_split, mul_add]
                    have h1' : msY stk.x stk.v stk.A σMin + p.1 = resk.1 := by rw [hresk_eq]
                    rw [← h1']
                    dsimp only [stk, p]
                    linarith [hest_step.1, hest_k.2.1, show (3 * γ / 8 : ℝ) *
                      ((stk.A + msAlpha stk.A σMin) * σMin * ‖p.1‖ ^ 2) =
                      (3 / 8 : ℝ) * γ * (stk.A + msAlpha stk.A σMin) * σMin * ‖p.1‖ ^ 2 by ring]
                  have ht1 : 0 ≤ γ * (stk.A + msAlpha stk.A σMin) *
                      (f (msY stk.x stk.v stk.A σMin + p.1) - f xStar) :=
                    mul_nonneg (mul_nonneg hγ.le
                      (add_nonneg (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ k) (msAlpha_nonneg _ _)))
                      (sub_nonneg.mpr (hsolv.le _))
                  have ht2 : 0 ≤ (1 / 2 : ℝ) *
                      ‖stk.v - (γ * msAlpha stk.A σMin) • ∇ f resk.1 - xStar‖ ^ 2 := by positivity
                  linarith
              simpa [xS] using hx_ub_aux
            rw [hstep_eq]
            exact ⟨hx_ub, ih_v, fun hnt ↦ by simp at hnt⟩
          · have het_k_f : resk.2.2.2.2.1 = false := Bool.eq_false_iff.mpr het_k
            have hnotET_k : (θ - 1) * msSigmaMin M epsG θ <
                (trPlusPair f (msY stk.x stk.v stk.A (msSigmaMin M epsG θ))
                  (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2 := by
              by_contra hnot
              push Not at hnot
              set init := msRBInit f stk.x stk.v stk.A M G₀ η θ epsG
              have hinit_et : init.earlyTerm = true := by
                dsimp only [init]; rw [msRBInit_def]; dsimp only
                split_ifs with h <;> [rfl; exact absurd hnot h]
              have het_true : resk.2.2.2.2.1 = true := by
                dsimp only [resk]; rw [msRBExec_def]; dsimp only
                rw [msRBRun_earlyTerm_eq_init, hinit_et]
              rw [het_true] at het_k_f; simp at het_k_f
            have hbis := lem_bisection_bound hf hf_conv stk.x stk.v xStar
              (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ k) hM₀_pos ih_x
              (ih_v.trans (le_msM0 hD₀_pos.le)) hG₀_pos hη hη1 hθ heps hgrad_k hnotET_k
            have hσk_pos : 0 < resk.2.1 := lt_of_lt_of_le (msSigmaMin_pos hM heps hθ) hbis.2.2.2.1.1
            have hall_steps : ∀ i < k + 1,
                let sti := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
                let res := msRBExec f sti.x sti.v sti.A θ η G₀ M₀ M epsG
                res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
                  IsTRPlusKKT f (msY sti.x sti.v sti.A res.2.1) res.2.1 (res.2.1 / M)
                    res.2.2.1 res.2.2.2.1 ∧
                  0 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧
                  (η / M) * res.2.1 ≤ ‖res.2.2.1‖ ∧
                  res.1 = msY sti.x sti.v sti.A res.2.1 + res.2.2.1 := fun i hi ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
              · exact hih i hik
              · exact ⟨hbis.2.1, hσk_pos, hbis.2.2.2.2.1, hbis.2.2.2.2.2.1,
                  hbis.2.2.2.2.2.2.1, hbis.2.2.2.2.2.2.2.1, hbis.2.2.1⟩
            have hk1_nt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1)).terminated = false := by
              rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hk_nt het_k_f]
            have hest_k1 := lem_ms_estimate hf hf_conv hsolv hγ hγθ (k + 1) hk1_nt fun i hi ↦ by
              have h := hall_steps i hi
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
            have henergy_k1 : (3 * γ / 8 : ℝ) * ∑ i ∈ Finset.range (k + 1),
                  (msATRRun f M G₀ M₀ θ η γ epsG x₀ (i + 1)).A *
                    (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                      (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                      (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1 *
                    ‖(msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                      (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                      (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1‖ ^ 2 ≤
                (1 / 2 : ℝ) * D₀ ^ 2 := by
              have ht1 : 0 ≤ γ * (msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1)).A *
                  (f (msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1)).x - f xStar) :=
                mul_nonneg (mul_nonneg hγ.le (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ (k + 1)))
                  (sub_nonneg.mpr (hsolv.le _))
              have ht2 : 0 ≤ (1 / 2 : ℝ) *
                  ‖(msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1)).v - xStar‖ ^ 2 := by positivity
              linarith [hest_k1.2.1]
            have hx_ub := ms_x_bound_of_weights hγ
              (fun i ↦ (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x)
              (fun i ↦ (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v)
              (fun i ↦ (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A)
              (fun i ↦ (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1)
              (fun i ↦ (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1)
              (by simp [msATRRun_zero, msATRInit_def])
              (fun i hi ↦ by
                have hint := msATRRun_not_terminated_le hi hk_nt
                have hres := hall_steps i (Nat.lt_succ_of_le hi)
                rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hint hres.1])
              (fun i hi ↦ (hall_steps i (Nat.lt_succ_of_le hi)).2.1)
              (fun i hi ↦ by
                have hint := msATRRun_not_terminated_le hi hk_nt
                have hres := hall_steps i (Nat.lt_succ_of_le hi)
                rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hint hres.1]
                exact hres.2.2.2.2.2.2)
              (fun i hi ↦ by
                have hint := msATRRun_not_terminated_le hi hk_nt
                exact (lem_ms_estimate hf hf_conv hsolv hγ hγθ i hint fun j hj ↦ by
                  have h := hall_steps j (hj.trans (Nat.lt_succ_of_le hi))
                  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩).2.2)
              henergy_k1
            exact ⟨hx_ub, hest_k1.2.2, fun _ ↦ hall_steps⟩
    intro k
    obtain ⟨hx_k, hv_k, hsteps_k⟩ := hmain k
    refine ⟨hx_k, hv_k, fun σ hσ ↦ ?_, hsteps_k⟩
    exact msATRRun_grad_msY_le_G0 hf hsolv (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ k) hσ
      hx_k (hv_k.trans (le_msM0 hD₀_pos.le))

end BoundedIterates

/-! ### Section 2: Final Global Oracle Complexity -/

section FinalComplexity

variable {n : ℕ}

/-- **Final global `(TR_+)` oracle complexity of Algorithm 3**: under
`HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `IsSolvable f xStar`, and admissible
parameters `1 < θ`, `0 < η < 1`, `0 < γ ≤ 1 / θ`, there exist constants `C₁, C₂ > 0`
(independent of `epsF, epsG`) such that for any `0 < epsF < 1` and `0 < epsG < 1`, running
`msATRRun f M G₀ M₀ θ η γ epsG x₀ K` with `M₀ = msM0 γ ‖x₀ - xStar‖` and
`G₀ = msG0 f xStar M γ ‖x₀ - xStar‖` produces an `(epsF, epsG)`-approximate solution satisfying
`0 ≤ f st.x - f xStar` in at most
`C₁ * epsF ^ (-2 / 7) * log₂(1 / epsG) + C₂ * epsF ^ (-2 / 7)` `(TR_+)` oracle calls. -/
theorem thm_final_complexity_of_msatr {f : EuclideanSpace ℝ (Fin n) → ℝ} {M θ η γ : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hθ : 1 < θ) (hη : 0 < η) (hη1 : η < 1)
    (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ) :
    let D₀ := ‖x₀ - xStar‖
    let M₀ := msM0 γ D₀
    let G₀ := msG0 f xStar M γ D₀
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {epsF epsG : ℝ}, 0 < epsF → epsF < 1 → 0 < epsG → epsG < 1 →
      ∃ K : ℕ,
        let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ K
        0 ≤ f st.x - f xStar ∧ IsApproxSol f (f xStar) epsF epsG st.x ∧
          (st.oracleCalls : ℝ) ≤
            C₁ * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) +
              C₂ * epsF ^ (-(2 : ℝ) / 7) := by
  intro D₀ M₀ G₀
  have hM := hf.M_pos
  have hepsF_rpow : ∀ {epsF : ℝ}, 0 < epsF → epsF < 1 → 1 < epsF ^ (-(2 : ℝ) / 7) :=
    fun {epsF} hepsF hepsF1 ↦ by
      have hinv : 1 < 1 / epsF := (one_lt_div hepsF).mpr hepsF1
      have h1 : (1 : ℝ) ^ ((2 : ℝ) / 7) < (1 / epsF) ^ ((2 : ℝ) / 7) :=
        Real.rpow_lt_rpow zero_le_one hinv (by norm_num)
      rw [Real.one_rpow, one_div, Real.inv_rpow hepsF.le, ← Real.rpow_neg hepsF.le] at h1
      simpa [neg_div] using h1
  rcases eq_or_lt_of_le (norm_nonneg (x₀ - xStar)) with hD0 | hD₀_pos
  · have hx₀_eq : x₀ = xStar := sub_eq_zero.mp (norm_eq_zero.mp hD0.symm)
    have hD₀0 : D₀ = 0 := by simp [D₀, hx₀_eq]
    have hM₀0 : M₀ = 0 := by simp [M₀, hD₀0]
    have hG₀0 : G₀ = 0 := by simp [G₀, hD₀0]
    rw [hx₀_eq, hM₀0, hG₀0]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {epsF epsG} hepsF hepsF1 hepsG hepsG1 ↦ ?_⟩
    obtain ⟨h1_eq, _, _, _⟩ :=
      msATRRun_eq_xStar_of_init_eq (η := η) (γ := γ) hf hf_conv hsolv hθ hepsG 0
    have hlog_nn : 0 ≤ Real.logb 2 (1 / epsG) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hepsG).mpr hepsG1.le)
    have hpow := hepsF_rpow hepsF hepsF1
    refine ⟨1, sub_nonneg.mpr (hsolv.le _), ?_, ?_⟩
    · exact IsApproxSol.of_stat (msATRRun_terminated_stat hf hf_conv hθ hepsG xStar 1
        (by rw [h1_eq]))
    · rw [h1_eq]; dsimp only; simp only [Nat.cast_one, one_mul]
      nlinarith [mul_nonneg (zero_le_one.trans hpow.le) hlog_nn]
  · have hM₀_pos : 0 < M₀ := msM0_pos hD₀_pos
    have hG₀_pos : 0 < G₀ := msG0_pos f xStar hM hD₀_pos
    have houter := thm_outer_loop_complexity (G₀ := G₀) (M₀ := M₀) (epsG := 1 / 2)
      hf hf_conv hsolv x₀ hη hγ hγθ
    set C_coeff : ℝ := (1 / (2 * γ * (η / 4) ^ ((3 : ℝ) / 2) * (3 * γ / 4) ^ ((1 : ℝ) / 2))) *
      (3 / 2 : ℝ) ^ ((7 : ℝ) / 2)
    have hC_pos : 0 < C_coeff := houter.1
    set B₀ : ℝ := msBisectConst θ η G₀ M₀ M 1
    have hB₀_pos : 0 < B₀ := msBisectConst_pos hθ hη hG₀_pos hM₀_pos.le hM one_pos
    set R₀ : ℝ := M * Real.sqrt (M * G₀ / η) * B₀ / (1 - η)
    have h1mη : 0 < 1 - η := sub_pos.mpr hη1
    have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
    set B₁ : ℝ := 2
    set B₂ : ℝ := max 0 (Real.logb 2 R₀) + 2
    have hB₂_pos : 0 < B₂ := by dsimp only [B₂]; positivity
    set C_K : ℝ := C_coeff ^ ((2 : ℝ) / 7) * (M * D₀ ^ 3) ^ ((2 : ℝ) / 7) + 2
    have hCK_pos : 0 < C_K := by dsimp only [C_K]; positivity
    refine ⟨B₁ * C_K, by positivity, B₂ * C_K, by positivity,
      fun {epsF epsG} hepsF hepsF1 hepsG hepsG1 ↦ ?_⟩
    set K : ℕ := Nat.ceil ((C_coeff * (M * D₀ ^ 3 / epsF)) ^ ((2 : ℝ) / 7)) + 1
    have houter' := (thm_outer_loop_complexity (G₀ := G₀) (M₀ := M₀) (epsG := epsG)
      hf hf_conv hsolv x₀ hη hγ hγθ).2.2 hepsF
    have hK_ub : (K : ℝ) ≤ C_K * epsF ^ (-(2 : ℝ) / 7) := by
      have h1 := houter'.2.1
      have hpow_split : (M * D₀ ^ 3 / epsF) ^ ((2 : ℝ) / 7) =
          (M * D₀ ^ 3) ^ ((2 : ℝ) / 7) * epsF ^ (-(2 : ℝ) / 7) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hepsF.le),
          Real.inv_rpow hepsF.le, ← Real.rpow_neg hepsF.le, neg_div]
      rw [hpow_split] at h1
      have hr := hepsF_rpow hepsF hepsF1
      dsimp only [C_K, K] at h1 ⊢
      nlinarith
    have hbound_iter := lem_bounded_iterate hf hf_conv hsolv x₀ hθ hη hη1 hγ hγθ hepsG
    have hstep_calls : ∀ m : ℕ,
        ((msATRRun f M G₀ M₀ θ η γ epsG x₀ m).oracleCalls : ℝ) ≤
          (m : ℝ) * (B₁ * Real.logb 2 (1 / epsG) + B₂) := fun m ↦ by
      have hlog_nn : 0 ≤ Real.logb 2 (1 / epsG) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hepsG).mpr hepsG1.le)
      induction m with
      | zero => simp [msATRRun_zero, msATRInit_def]
      | succ m ih =>
        set stm := msATRRun f M G₀ M₀ θ η γ epsG x₀ m
        by_cases hmt : stm.terminated = true
        · rw [msATRRun_succ, msATRStep_of_terminated _ _ _ _ _ _ _ _ hmt]
          push_cast; linarith
        · have hm_nt : stm.terminated = false := Bool.eq_false_iff.mpr hmt
          obtain ⟨hx_m, hv_m, hy_m, _⟩ := hbound_iter m
          have hc_le : ((msRBExec f stm.x stm.v stm.A θ η G₀ M₀ M epsG).2.2.2.2.2 : ℝ) ≤
              B₁ * Real.logb 2 (1 / epsG) + B₂ := by
            set res := msRBExec f stm.x stm.v stm.A θ η G₀ M₀ M epsG
            by_cases het : res.2.2.2.2.1 = true
            · have h1 := (msRBExec_earlyTerm_true hf hf_conv hθ hepsG het).2
              rw [h1, Nat.cast_one]
              dsimp only [B₁, B₂]
              linarith [le_max_left (0 : ℝ) (Real.logb 2 R₀)]
            · have het_f : res.2.2.2.2.1 = false := Bool.eq_false_iff.mpr het
              have hnotET : (θ - 1) * msSigmaMin M epsG θ <
                  (trPlusPair f (msY stm.x stm.v stm.A (msSigmaMin M epsG θ))
                    (msSigmaMin M epsG θ) (msSigmaMin M epsG θ / M)).2 := by
                by_contra hnot; push Not at hnot
                set init := msRBInit f stm.x stm.v stm.A M G₀ η θ epsG
                have hinit_et : init.earlyTerm = true := by
                  dsimp only [init]; rw [msRBInit_def]; dsimp only
                  split_ifs with h <;> [rfl; exact absurd hnot h]
                have het_t : res.2.2.2.2.1 = true := by
                  dsimp only [res]; rw [msRBExec_def]; dsimp only
                  rw [msRBRun_earlyTerm_eq_init, hinit_et]
                rw [het_t] at het_f; simp at het_f
              have hb := lem_bisection_bound hf hf_conv stm.x stm.v xStar
                (msATRRun_A_nonneg f M G₀ M₀ θ η γ epsG x₀ m) hM₀_pos hx_m
                (hv_m.trans (le_msM0 hD₀_pos.le)) hG₀_pos hη hη1 hθ hepsG
                (fun σ hσ ↦ (hy_m σ hσ).2) hnotET
              have hcalls_cast : ((res.2.2.2.2.2 - 1 : ℕ) : ℝ) = (res.2.2.2.2.2 : ℝ) - 1 := by
                rw [Nat.cast_sub hb.2.2.2.2.2.2.2.2.1, Nat.cast_one]
              have hC_bound := msBisectConst_le_inv_sq (G₀ := G₀) hθ hη hM₀_pos.le hM hepsG
                hepsG1.le
              have hC_pos := msBisectConst_pos hθ hη hG₀_pos hM₀_pos.le hM hepsG
              have harg_pos :
                  0 < M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η) := by
                positivity
              have harg_le :
                  M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η) ≤
                    R₀ * (1 / epsG) ^ 2 := by
                calc M * Real.sqrt (M * G₀ / η) * msBisectConst θ η G₀ M₀ M epsG / (1 - η)
                    ≤ M * Real.sqrt (M * G₀ / η) * (B₀ * (1 / epsG) ^ 2) / (1 - η) := by gcongr
                  _ = R₀ * (1 / epsG) ^ 2 := by dsimp only [R₀]; ring
              have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) harg_pos harg_le
              have hlog_expand : Real.logb 2 (R₀ * (1 / epsG) ^ 2) =
                  Real.logb 2 R₀ + 2 * Real.logb 2 (1 / epsG) := by
                rw [Real.logb_mul hR₀_pos.ne' (pow_ne_zero 2 (one_div_ne_zero hepsG.ne')),
                  Real.logb_pow]
                simp
              have hcl := hb.2.2.2.2.2.2.2.2.2.2
              dsimp only [B₁, B₂]
              linarith [le_max_right (0 : ℝ) (Real.logb 2 R₀)]
          have hoc_step :
              (msATRRun f M G₀ M₀ θ η γ epsG x₀ (m + 1)).oracleCalls =
                stm.oracleCalls + (msRBExec f stm.x stm.v stm.A θ η G₀ M₀ M epsG).2.2.2.2.2 := by
            rw [msATRRun_succ]
            by_cases het : (msRBExec f stm.x stm.v stm.A θ η G₀ M₀ M epsG).2.2.2.2.1 = true
            · rw [msATRStep_of_not_terminated_et_true hm_nt het]
            · rw [msATRStep_of_not_terminated_et_false hm_nt (Bool.eq_false_iff.mpr het)]
          rw [hoc_step]; push_cast; linarith
    refine ⟨K, sub_nonneg.mpr (hsolv.le _), ?_, ?_⟩
    · by_cases hKt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ K).terminated = true
      · exact IsApproxSol.of_stat (msATRRun_terminated_stat hf hf_conv hθ hepsG x₀ K hKt)
      · have hKnt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ K).terminated = false :=
          Bool.eq_false_iff.mpr hKt
        have hsteps_K := (hbound_iter K).2.2.2 hKnt
        refine IsApproxSol.of_fun (houter'.2.2 hKnt fun i hi ↦ ?_)
        have h := hsteps_K i hi
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · have hlog_nn : 0 ≤ Real.logb 2 (1 / epsG) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hepsG).mpr hepsG1.le)
      have hmul := mul_le_mul_of_nonneg_right hK_ub
        (by positivity : 0 ≤ B₁ * Real.logb 2 (1 / epsG) + B₂)
      have hrhs : (C_K * epsF ^ (-(2 : ℝ) / 7)) * (B₁ * Real.logb 2 (1 / epsG) + B₂) =
          (B₁ * C_K) * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) +
            (B₂ * C_K) * epsF ^ (-(2 : ℝ) / 7) := by ring
      exact (hstep_calls K).trans (hmul.trans_eq hrhs)

/-- Single-term `O(ε_f ^ (-2 / 7) log₂(1 / ε_g))` total `(TR_+)` oracle complexity bound for
Algorithm 3 when `0 < epsF < 1` and `0 < epsG ≤ 1 / 2`. -/
theorem thm_final_complexity_of_msatr_half {f : EuclideanSpace ℝ (Fin n) → ℝ} {M θ η γ : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hθ : 1 < θ) (hη : 0 < η) (hη1 : η < 1)
    (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ) :
    let D₀ := ‖x₀ - xStar‖
    let M₀ := msM0 γ D₀
    let G₀ := msG0 f xStar M γ D₀
    ∃ C > 0, ∀ {epsF epsG : ℝ}, 0 < epsF → epsF < 1 → 0 < epsG → epsG ≤ 1 / 2 →
      ∃ K : ℕ,
        let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ K
        0 ≤ f st.x - f xStar ∧ IsApproxSol f (f xStar) epsF epsG st.x ∧
          (st.oracleCalls : ℝ) ≤ C * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) := by
  intro D₀ M₀ G₀
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ :=
    thm_final_complexity_of_msatr hf hf_conv hsolv x₀ hθ hη hη1 hγ hγθ
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {epsF epsG} hepsF hepsF1 hepsG hepsGhalf ↦ ?_⟩
  have hepsG1 : epsG < 1 := lt_of_le_of_lt hepsGhalf (by norm_num)
  obtain ⟨K, hgap, hsol, hcalls⟩ := hmain hepsF hepsF1 hepsG hepsG1
  have h2_le : (2 : ℝ) ≤ 1 / epsG := (le_div_iff₀ hepsG).mpr (by linarith)
  have hlog_ge : 1 ≤ Real.logb 2 (1 / epsG) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / epsG) := Real.logb_le_logb_of_le (by norm_num) two_pos h2_le
  have hrpow_nn : 0 ≤ epsF ^ (-(2 : ℝ) / 7) := Real.rpow_nonneg hepsF.le _
  have hterm : C₂ * epsF ^ (-(2 : ℝ) / 7) ≤
      C₂ * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) := by
    nlinarith [mul_nonneg hC₂.le hrpow_nn]
  refine ⟨K, hgap, hsol, hcalls.trans ?_⟩
  linarith [show (C₁ + C₂) * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) =
    C₁ * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) +
      C₂ * epsF ^ (-(2 : ℝ) / 7) * Real.logb 2 (1 / epsG) by ring]

end FinalComplexity

end Papers.arxiv_2511_00680
