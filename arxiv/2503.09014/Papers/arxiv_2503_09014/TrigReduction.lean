module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Limit cycles
   appearing from the perturbation of a cubic isochronous center", arXiv:2503.09014,
   https://arxiv.org/abs/2503.09014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09014.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Trigonometric Reduction and Auxiliary Integrals for System $S_2^*$

Formalization of Section 2 trigonometric identities and rational-trigonometric integral reductions
from Jihua Yang and Qipeng Zhang, *Limit cycles appearing from the perturbation of a cubic
isochronous center* (`arXiv:2503.09014`):

## Main declarations

1. **Periodicity and sine-power helpers**: shifting `2π`-periodic integrals between `[0, 2π]` and
   `[-π, π]`, vanishing of odd sine powers, and strict positivity of even sine powers.
2. **Lemma 2.1 (`main.tex:125-136`)**: vanishing of `∫_0^{2π} f(sin(2θ)) cos^i θ sin^j θ dθ` for
   odd `i + j` (`lemma_2_1_odd`), and uniform polynomial reduction for even `i + j = 2N`
   (`lemma_2_1_even_uniform`, `lemma_2_1_even_uniform_zero_two_pi`, `lemma_2_1_even`).
3. **Auxiliary integrals `L_k(h)` (`(2.7)`-`(2.9)`, `main.tex:157-170`)**: exact-degree
   polynomial formulas for `k ≤ 0` (`lkIntegral_neg_nat`), explicit values
   `L_0, L_{-1}, L_{-2}, L_1, L_2, L_3`, three-term integration-by-parts recurrence
   (`lkIntegral_recurrence`), and exact-degree positive index reduction (`lkIntegral_pos_eq`,
   `lkIntegral_pos_rpow_eq`, `lkIntegral_pos_poly`, `lkIntegral_pos_poly_rpow`).
4. **Binomial reduction `(2.11)` (`main.tex:178`)**: expansion of
   `∫ sin^k θ / (1 - h sin θ)^n dθ` in terms of `L_{n-i}(h)` (`eq_2_11_zero_two_pi`, `eq_2_11`).

## Source correspondence

- `main.tex:125-136` (Lemma 2.1), `main.tex:157-170` (Eqs `(2.7)`-`(2.9)`),
  `main.tex:178` (Eq `(2.11)`).

## Formalization Notes

None in this module (`lkIntegral_three` evaluates the `k = 3` case of `(2.8)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2503_09014

/-! ### 1. Periodicity and Sine-Power Integral Helpers -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s hs_int using 1
      ext x
      simp
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hsum_int, ih hs_int]

/-- Any `2π`-periodic function has equal interval integrals over `[0, 2π]` and `[-π, π]`. -/
theorem intervalIntegral_eq_neg_pi_pi_of_periodic {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
  simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hg.intervalIntegral_add_eq 0 (-Real.pi)

/-- Odd powers of `sin θ` integrate to `0` over `[-π, π]`. -/
theorem integral_sin_pow_odd_eq_zero {k : ℕ} (hk : Odd k) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ k = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun θ ↦ Real.sin θ ^ k) (a := -Real.pi) (b := Real.pi) 0
  have hneg : ∫ θ in (-Real.pi)..Real.pi, Real.sin (0 - θ) ^ k =
      -∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ k := by
    have hfun : (fun θ : ℝ ↦ Real.sin (0 - θ) ^ k) = fun θ ↦ -(Real.sin θ ^ k) := by
      ext θ
      rw [zero_sub, Real.sin_neg, hk.neg_pow]
    rw [hfun, intervalIntegral.integral_neg]
  rw [zero_sub, sub_neg_eq_add, zero_add] at hsub
  linarith

/-- Odd powers of `sin θ` integrate to `0` over `[0, 2π]`. -/
theorem integral_sin_pow_odd_zero_two_pi_eq_zero {k : ℕ} (hk : Odd k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ k = 0 := by
  have hper : Function.Periodic (fun θ ↦ Real.sin θ ^ k) (2 * Real.pi) := fun θ ↦ by
    simp [Real.sin_add_two_pi]
  rw [intervalIntegral_eq_neg_pi_pi_of_periodic hper]
  exact integral_sin_pow_odd_eq_zero hk

/-- Even powers of `sin θ` have strictly positive integral over `[-π, π]`. -/
theorem integral_sin_pow_even_pos (k : ℕ) :
    0 < ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (2 * k) := by
  have hpos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) := integral_sin_pow_pos _
  have hnonneg : 0 ≤ ∫ θ in (-Real.pi)..0, Real.sin θ ^ (2 * k) := by
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ ?_
    rw [pow_mul]
    positivity
  have hc : Continuous (fun θ ↦ Real.sin θ ^ (2 * k)) := Real.continuous_sin.pow (2 * k)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)
  linarith

/-- Even powers of `sin θ` have strictly positive integral over `[0, 2π]`. -/
theorem integral_sin_pow_even_zero_two_pi_pos (k : ℕ) :
    0 < ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ (2 * k) := by
  have hper : Function.Periodic (fun θ ↦ Real.sin θ ^ (2 * k)) (2 * Real.pi) := fun θ ↦ by
    simp [Real.sin_add_two_pi]
  rw [intervalIntegral_eq_neg_pi_pi_of_periodic hper]
  exact integral_sin_pow_even_pos k

/-! ### 2. Lemma 2.1 (`main.tex:125-136`) -/

/-- Lemma 2.1(i): if `i + j` is odd and `f` is continuous, then
`∫_0^{2π} f(sin(2θ)) cos^i θ sin^j θ dθ = 0`. -/
theorem lemma_2_1_odd {f : ℝ → ℝ} (hf : Continuous f) {i j : ℕ} (hodd : Odd (i + j)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j = 0 := by
  let F : ℝ → ℝ := fun θ ↦ f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j
  have hFc : Continuous F :=
    ((hf.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_cos.pow i)).mul (Real.continuous_sin.pow j)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hFc.intervalIntegrable 0 Real.pi) (hFc.intervalIntegrable Real.pi (2 * Real.pi))
  have hshift : ∫ θ in Real.pi..2 * Real.pi, F θ =
      ∫ θ in (0 : ℝ)..Real.pi, F (θ + Real.pi) := by
    simp [zero_add, two_mul]
  have hneg : (fun θ ↦ F (θ + Real.pi)) = fun θ ↦ -F θ := by
    ext θ
    dsimp [F]
    have hsin2 : Real.sin (2 * (θ + Real.pi)) = Real.sin (2 * θ) := by
      rw [mul_add, Real.sin_add_two_pi]
    rw [hsin2, Real.cos_add_pi, Real.sin_add_pi, neg_eq_neg_one_mul (Real.cos θ),
      neg_eq_neg_one_mul (Real.sin θ), mul_pow, mul_pow]
    calc f (Real.sin (2 * θ)) * ((-1 : ℝ) ^ i * Real.cos θ ^ i) *
          ((-1 : ℝ) ^ j * Real.sin θ ^ j)
        = (-1 : ℝ) ^ (i + j) * (f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j) := by
          rw [pow_add]; ring
      _ = -(f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j) := by
          rw [hodd.neg_one_pow, neg_one_mul]
  change ∫ θ in (0 : ℝ)..2 * Real.pi, F θ = 0
  rw [← hsplit, hshift, hneg, intervalIntegral.integral_neg]
  ring

private lemma integral_mul_cos_two_odd_eq_zero {g : ℝ → ℝ} (r : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, g (Real.sin (2 * θ)) * Real.cos (2 * θ) ^ (2 * r + 1) = 0 := by
  let H : ℝ → ℝ := fun θ ↦ g (Real.sin (2 * θ)) * Real.cos (2 * θ) ^ (2 * r + 1)
  have hper : Function.Periodic H (2 * Real.pi) := fun θ ↦ by
    simp [H, show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hsymm : (fun θ ↦ H (Real.pi / 2 - θ)) = fun θ ↦ -H θ := by
    ext θ; dsimp [H]
    rw [show 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ by ring, Real.sin_pi_sub,
      Real.cos_pi_sub, Odd.neg_pow ⟨r, rfl⟩]; ring
  have hcomp := intervalIntegral.integral_comp_sub_left H (a := (0 : ℝ)) (b := 2 * Real.pi)
    (Real.pi / 2)
  have hper_eq := hper.intervalIntegral_add_eq (Real.pi / 2 - 2 * Real.pi) 0
  rw [show Real.pi / 2 - 2 * Real.pi + 2 * Real.pi = Real.pi / 2 by ring, zero_add] at hper_eq
  rw [sub_zero, hper_eq, hsymm, intervalIntegral.integral_neg] at hcomp
  change ∫ θ in (0 : ℝ)..2 * Real.pi, H θ = 0; linarith

private lemma integral_comp_two_mul_periodic {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, h (2 * θ) = ∫ θ in (-Real.pi)..Real.pi, h θ := by
  have hmul : ∫ θ in (0 : ℝ)..2 * Real.pi, h (2 * θ) =
      (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..4 * Real.pi, h u := by
    simp [show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (2 * Real.pi))
    (hc.intervalIntegrable (2 * Real.pi) (4 * Real.pi))
  have hshift : ∫ u in 2 * Real.pi..4 * Real.pi, h u = ∫ u in (0 : ℝ)..2 * Real.pi, h u := by
    simpa [zero_add, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] using
      hper.intervalIntegral_add_eq (2 * Real.pi) 0
  rw [hmul, ← hsplit, hshift, ← two_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  exact intervalIntegral_eq_neg_pi_pi_of_periodic hper

private lemma exists_cos_poly_even (a b : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ a + b ∧
      ∀ θ : ℝ, Real.cos θ ^ (2 * a) * Real.sin θ ^ (2 * b) = Q.eval (Real.cos (2 * θ)) := by
  let Q : Polynomial ℝ :=
    (Polynomial.C (1 / 2) * (1 + Polynomial.X)) ^ a *
      (Polynomial.C (1 / 2) * (1 - Polynomial.X)) ^ b
  refine ⟨Q, ?_, fun θ ↦ ?_⟩
  · have hx1 : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    have hx2 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    have h1 : (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans
        ((add_le_add (Polynomial.natDegree_C _).le hx1).trans (by norm_num))
    have h2 : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans
        ((add_le_add (Polynomial.natDegree_C _).le hx2).trans (by norm_num))
    calc Q.natDegree
        ≤ ((Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) ^ a).natDegree +
            ((Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ b).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ a * 1 + b * 1 := add_le_add
          (Polynomial.natDegree_pow_le_of_le a h1) (Polynomial.natDegree_pow_le_of_le b h2)
      _ = a + b := by ring
  · have hcos2 : (1 + Real.cos (2 * θ)) / 2 = Real.cos θ ^ 2 := by
      rw [Real.cos_two_mul]; ring
    have hsin2 : (1 - Real.cos (2 * θ)) / 2 = Real.sin θ ^ 2 := by
      rw [Real.sin_sq_eq_half_sub]; ring
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    rw [show (1 / 2 : ℝ) * (1 + Real.cos (2 * θ)) = (1 + Real.cos (2 * θ)) / 2 by ring,
      show (1 / 2 : ℝ) * (1 - Real.cos (2 * θ)) = (1 - Real.cos (2 * θ)) / 2 by ring,
      hcos2, hsin2, ← pow_mul, ← pow_mul]

private lemma exists_poly_sin_mul_of_cos_poly (Q : Polynomial ℝ) {M : ℕ}
    (hQ : Q.natDegree ≤ M) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ M ∧ ∀ g : ℝ → ℝ, Continuous g →
      ∫ θ in (0 : ℝ)..2 * Real.pi, g (Real.sin (2 * θ)) * Q.eval (Real.cos (2 * θ)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, g (Real.sin (2 * θ)) * P.eval (Real.sin (2 * θ)) := by
  let T : ℕ → Polynomial ℝ := fun m ↦
    if Even m then Polynomial.C (Q.coeff m) * (1 - Polynomial.X ^ 2) ^ (m / 2) else 0
  let P : Polynomial ℝ := ∑ m ∈ Finset.range (M + 1), T m
  refine ⟨P, ?_, fun g hg ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ T fun m hm ↦ ?_
    dsimp [T]
    split_ifs with hm_even
    · have h1m : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      calc (Polynomial.C (Q.coeff m) * (1 - Polynomial.X ^ 2) ^ (m / 2)).natDegree
          ≤ (Polynomial.C (Q.coeff m)).natDegree +
              ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (m / 2)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (m / 2) * 2 := add_le_add (by simp) (Polynomial.natDegree_pow_le_of_le _ h1m)
        _ ≤ M := by
          have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          omega
    · simp
  · have heq_integrand : ∀ θ : ℝ, g (Real.sin (2 * θ)) * Q.eval (Real.cos (2 * θ)) =
        ∑ m ∈ Finset.range (M + 1),
          Q.coeff m * (g (Real.sin (2 * θ)) * Real.cos (2 * θ) ^ m) := by
      intro θ
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hterm_int : ∀ m ∈ Finset.range (M + 1), IntervalIntegrable
        (fun θ ↦ Q.coeff m * (g (Real.sin (2 * θ)) * Real.cos (2 * θ) ^ m))
        volume 0 (2 * Real.pi) := fun m _ ↦
      (Continuous.mul continuous_const
        ((hg.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          ((Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).pow m))).intervalIntegrable 0 (2 * Real.pi)
    have hP_int : ∀ m ∈ Finset.range (M + 1), IntervalIntegrable
        (fun θ ↦ g (Real.sin (2 * θ)) * (T m).eval (Real.sin (2 * θ)))
        volume 0 (2 * Real.pi) := fun m _ ↦
      ((hg.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        ((Polynomial.continuous_eval₂ (T m) (RingHom.id ℝ)).comp
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        0 (2 * Real.pi)
    calc ∫ θ in (0 : ℝ)..2 * Real.pi, g (Real.sin (2 * θ)) * Q.eval (Real.cos (2 * θ))
        = ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ m ∈ Finset.range (M + 1),
            Q.coeff m * (g (Real.sin (2 * θ)) * Real.cos (2 * θ) ^ m) :=
          intervalIntegral.integral_congr fun θ _ ↦ heq_integrand θ
      _ = ∑ m ∈ Finset.range (M + 1), ∫ θ in (0 : ℝ)..2 * Real.pi,
            Q.coeff m * (g (Real.sin (2 * θ)) * Real.cos (2 * θ) ^ m) :=
          intervalIntegral_finset_sum _ _ _ _ hterm_int
      _ = ∑ m ∈ Finset.range (M + 1), ∫ θ in (0 : ℝ)..2 * Real.pi,
            g (Real.sin (2 * θ)) * (T m).eval (Real.sin (2 * θ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [T]
          rcases Nat.even_or_odd m with hm_even | ⟨r, rfl⟩
          · simp only [hm_even, ↓reduceIte]
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            have hm_eq : 2 * (m / 2) = m := by obtain ⟨k, rfl⟩ := hm_even; omega
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
            rw [← Real.cos_sq', ← pow_mul, hm_eq]
            ring
          · have hnot : ¬Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
            simp only [hnot, ↓reduceIte, Polynomial.eval_zero, mul_zero,
              intervalIntegral.integral_zero]
            rw [intervalIntegral.integral_const_mul, integral_mul_cos_two_odd_eq_zero r, mul_zero]
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ m ∈ Finset.range (M + 1),
            g (Real.sin (2 * θ)) * (T m).eval (Real.sin (2 * θ)) :=
          (intervalIntegral_finset_sum _ _ _ _ hP_int).symm
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, g (Real.sin (2 * θ)) * P.eval (Real.sin (2 * θ)) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          have heval : P.eval (Real.sin (2 * θ)) =
              ∑ m ∈ Finset.range (M + 1), (T m).eval (Real.sin (2 * θ)) :=
            map_sum (Polynomial.evalRingHom (Real.sin (2 * θ))) T _
          rw [heval, Finset.mul_sum]

private lemma exists_poly_cos_sin_even_eq {i j N : ℕ} (heven : i + j = 2 * N) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ N ∧ ∀ f : ℝ → ℝ, Continuous f →
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j =
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin (2 * θ)) * P.eval (Real.sin (2 * θ)) := by
  rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hj_even : Even j := ⟨N - a, by omega⟩
    rcases hj_even with ⟨b, rfl⟩
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_cos_poly_even a b
    have hQ_N : Q.natDegree ≤ N := hQ_deg.trans (by omega)
    obtain ⟨P, hP_deg, hP_eq⟩ := exists_poly_sin_mul_of_cos_poly Q hQ_N
    refine ⟨P, hP_deg, fun f hf ↦ ?_⟩
    have heq : (fun θ ↦ f (Real.sin (2 * θ)) * Real.cos θ ^ (a + a) * Real.sin θ ^ (b + b)) =
        fun θ ↦ f (Real.sin (2 * θ)) * Q.eval (Real.cos (2 * θ)) := by
      ext θ
      rw [← two_mul a, ← two_mul b, mul_assoc, hQ_eq θ]
    rw [heq, hP_eq f hf]
  · have hj_odd : Odd j := ⟨N - a - 1, by omega⟩
    rcases hj_odd with ⟨b, rfl⟩
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_cos_poly_even a b
    have hQ_N : Q.natDegree ≤ N - 1 := hQ_deg.trans (by omega)
    obtain ⟨P₀, hP₀_deg, hP₀_eq⟩ := exists_poly_sin_mul_of_cos_poly Q hQ_N
    refine ⟨Polynomial.C (1 / 2) * Polynomial.X * P₀, ?_, fun f hf ↦ ?_⟩
    · have hcx : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans
          ((add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le).trans
            (by norm_num))
      exact (Polynomial.natDegree_mul_le).trans ((add_le_add hcx hP₀_deg).trans (by omega))
    · have heq : (fun θ ↦ f (Real.sin (2 * θ)) * Real.cos θ ^ (2 * a + 1) *
            Real.sin θ ^ (2 * b + 1)) =
          fun θ ↦ (f (Real.sin (2 * θ)) * (1 / 2 * Real.sin (2 * θ))) *
            Q.eval (Real.cos (2 * θ)) := by
        ext θ
        rw [pow_succ, pow_succ, mul_assoc (f (Real.sin (2 * θ))),
          show (Real.cos θ ^ (2 * a) * Real.cos θ) * (Real.sin θ ^ (2 * b) * Real.sin θ) =
            (Real.cos θ * Real.sin θ) * (Real.cos θ ^ (2 * a) * Real.sin θ ^ (2 * b)) by ring,
          hQ_eq θ, show Real.cos θ * Real.sin θ = 1 / 2 * Real.sin (2 * θ) by
            rw [Real.sin_two_mul]; ring]
        ring
      rw [heq, hP₀_eq (fun s ↦ f s * (1 / 2 * s)) (hf.mul (continuous_const.mul continuous_id))]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring

/-- Uniform Lemma 2.1(ii) over `[-π, π]`: when `i + j = 2N`, the coefficients `d_0, ..., d_N`
depend only on `(i, j)` and not on the continuous function `f`. -/
theorem lemma_2_1_even_uniform {i j N : ℕ} (heven : i + j = 2 * N) :
    ∃ d : Fin (N + 1) → ℝ, ∀ f : ℝ → ℝ, Continuous f →
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j =
        ∑ k : Fin (N + 1),
          d k * ∫ θ in (-Real.pi)..Real.pi, f (Real.sin θ) * Real.sin θ ^ (k : ℕ) := by
  obtain ⟨P, hP_deg, hP_eq⟩ := exists_poly_cos_sin_even_eq heven
  refine ⟨fun k ↦ P.coeff (k : ℕ), fun f hf ↦ ?_⟩
  rw [hP_eq f hf]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), IntervalIntegrable
      (fun θ ↦ P.coeff (k : ℕ) * (f (Real.sin (2 * θ)) * Real.sin (2 * θ) ^ (k : ℕ)))
      volume 0 (2 * Real.pi) := fun k _ ↦
    (Continuous.mul continuous_const
      ((hf.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).pow k))).intervalIntegrable 0 (2 * Real.pi)
  have heval : ∀ θ : ℝ, f (Real.sin (2 * θ)) * P.eval (Real.sin (2 * θ)) =
      ∑ k : Fin (N + 1),
        P.coeff (k : ℕ) * (f (Real.sin (2 * θ)) * Real.sin (2 * θ) ^ (k : ℕ)) := by
    intro θ
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), ← Fin.sum_univ_eq_sum_range,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin (2 * θ)) * P.eval (Real.sin (2 * θ))
      = ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ k : Fin (N + 1),
          P.coeff (k : ℕ) * (f (Real.sin (2 * θ)) * Real.sin (2 * θ) ^ (k : ℕ)) :=
        intervalIntegral.integral_congr fun θ _ ↦ heval θ
    _ = ∑ k : Fin (N + 1), ∫ θ in (0 : ℝ)..2 * Real.pi,
          P.coeff (k : ℕ) * (f (Real.sin (2 * θ)) * Real.sin (2 * θ) ^ (k : ℕ)) :=
        intervalIntegral_finset_sum _ _ _ _ hint
    _ = ∑ k : Fin (N + 1), P.coeff (k : ℕ) *
          ∫ θ in (-Real.pi)..Real.pi, f (Real.sin θ) * Real.sin θ ^ (k : ℕ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        exact integral_comp_two_mul_periodic
          (hf.comp Real.continuous_sin |>.mul (Real.continuous_sin.pow (k : ℕ)))
          (fun θ ↦ by simp [Real.sin_add_two_pi])

/-- Uniform Lemma 2.1(ii) over `[0, 2π]`. -/
theorem lemma_2_1_even_uniform_zero_two_pi {i j N : ℕ} (heven : i + j = 2 * N) :
    ∃ d : Fin (N + 1) → ℝ, ∀ f : ℝ → ℝ, Continuous f →
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j =
        ∑ k : Fin (N + 1),
          d k * ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin θ) * Real.sin θ ^ (k : ℕ) := by
  obtain ⟨d, hd⟩ := lemma_2_1_even_uniform heven
  refine ⟨d, fun f hf ↦ ?_⟩
  rw [hd f hf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hper : Function.Periodic (fun θ ↦ f (Real.sin θ) * Real.sin θ ^ (k : ℕ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.sin_add_two_pi]
  rw [intervalIntegral_eq_neg_pi_pi_of_periodic hper]

/-- Fixed-`f` Lemma 2.1(ii) over `[-π, π]`. -/
theorem lemma_2_1_even {f : ℝ → ℝ} (hf : Continuous f) {i j N : ℕ} (heven : i + j = 2 * N) :
    ∃ d : Fin (N + 1) → ℝ,
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j =
        ∑ k : Fin (N + 1),
          d k * ∫ θ in (-Real.pi)..Real.pi, f (Real.sin θ) * Real.sin θ ^ (k : ℕ) := by
  obtain ⟨d, hd⟩ := lemma_2_1_even_uniform heven
  exact ⟨d, hd f hf⟩

/-! ### 3. Eqs `(2.7)`-`(2.9)` for `lkIntegral k h` (`main.tex:157-170`) -/

private lemma one_sub_mul_sin_pos {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    0 < 1 - h * Real.sin θ := by
  have habs_h : |h| < 1 := abs_lt.mpr hh
  have hle : h * Real.sin θ ≤ |h| := by
    calc h * Real.sin θ ≤ |h * Real.sin θ| := le_abs_self _
      _ = |h| * |Real.sin θ| := abs_mul h (Real.sin θ)
      _ ≤ |h| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg h)
      _ = |h| := mul_one _
  linarith

/-- For non-positive index `-(n : ℤ)`, `L_{-n}(h) = P(h^2)` for a polynomial `P` of exact degree
`n / 2`. -/
theorem lkIntegral_neg_nat (n : ℕ) :
    ∃ P : Polynomial ℝ,
      P.natDegree = n / 2 ∧ ∀ h : ℝ, lkIntegral (-(n : ℤ)) h = P.eval (h ^ 2) := by
  let c : ℕ → ℝ := fun s ↦
    (Nat.choose n (2 * s) : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ (2 * s)
  let T : ℕ → Polynomial ℝ := fun s ↦ Polynomial.C (c s) * Polynomial.X ^ s
  let P : Polynomial ℝ := ∑ s ∈ Finset.range (n / 2 + 1), T s
  have hdeg_le : P.natDegree ≤ n / 2 := Polynomial.natDegree_sum_le_of_forall_le _ T fun s hs ↦
    (Polynomial.natDegree_C_mul_X_pow_le (c s) s).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hcoeff_ne : P.coeff (n / 2) ≠ 0 := by
    have hcoeff : P.coeff (n / 2) = c (n / 2) := by
      have hsum : P.coeff (n / 2) = ∑ s ∈ Finset.range (n / 2 + 1), (T s).coeff (n / 2) :=
        map_sum (Polynomial.lcoeff ℝ (n / 2)) T _
      rw [hsum, Finset.sum_eq_single (n / 2)]
      · simp [T]
      · intro s _ hne; simp [T, hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    rw [hcoeff]
    exact (mul_pos (by exact_mod_cast Nat.choose_pos (by omega : 2 * (n / 2) ≤ n))
      (integral_sin_pow_even_zero_two_pi_pos (n / 2))).ne'
  refine ⟨P, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_ne, fun h ↦ ?_⟩
  rw [lkIntegral_def]
  have hpow_eq : (fun θ : ℝ ↦ (1 - h * Real.sin θ) ^ (-(-(n : ℤ)))) =
      fun θ ↦ ∑ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * h ^ m) * Real.sin θ ^ m := by
    ext θ
    rw [neg_neg, zpow_natCast, show 1 - h * Real.sin θ = -(h * Real.sin θ) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, show -(h * Real.sin θ) = (-1 : ℝ) * h * Real.sin θ by ring,
      mul_pow, mul_pow]; ring
  have hint_m : ∀ m ∈ Finset.range (n + 1), IntervalIntegrable
      (fun θ ↦ ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * h ^ m) * Real.sin θ ^ m)
      volume 0 (2 * Real.pi) := fun m _ ↦
    (continuous_const.mul (Real.continuous_sin.pow m)).intervalIntegrable 0 (2 * Real.pi)
  have hsub : (Finset.range (n / 2 + 1)).image (2 * ·) ⊆ Finset.range (n + 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    rw [Finset.mem_range] at hs ⊢; omega
  rw [hpow_eq, intervalIntegral_finset_sum _ _ _ _ hint_m]
  have hzero_odd : ∀ m ∈ Finset.range (n + 1),
      m ∉ (Finset.range (n / 2 + 1)).image (2 * ·) →
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * h ^ m) * Real.sin θ ^ m = 0 := by
    intro m hm hm_not
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨s, rfl⟩ | hm_odd
      · rw [Finset.mem_range] at hm
        exact False.elim
          (hm_not (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), by omega⟩))
      · exact hm_odd
    rw [intervalIntegral.integral_const_mul,
      integral_sin_pow_odd_zero_two_pi_eq_zero hm_odd, mul_zero]
  have heval : P.eval (h ^ 2) = ∑ s ∈ Finset.range (n / 2 + 1), (T s).eval (h ^ 2) :=
    map_sum (Polynomial.evalRingHom (h ^ 2)) T _
  rw [← Finset.sum_subset hsub hzero_odd, Finset.sum_image (fun a _ b _ hab ↦ by omega), heval]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [T, c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [intervalIntegral.integral_const_mul, (by simp : (-1 : ℝ) ^ (2 * s) = 1), one_mul, pow_mul]
  ring

/-- `L_0(h) = 2π` for all `h : ℝ`. -/
theorem lkIntegral_zero (h : ℝ) : lkIntegral 0 h = 2 * Real.pi := by
  rw [lkIntegral_def]
  simp

/-- `L_{-1}(h) = 2π` for all `h : ℝ`. -/
theorem lkIntegral_neg_one (h : ℝ) : lkIntegral (-1) h = 2 * Real.pi := by
  rw [lkIntegral_def]
  have hfun : (fun θ : ℝ ↦ (1 - h * Real.sin θ) ^ (-(-1 : ℤ))) = fun θ ↦ 1 - h * Real.sin θ := by
    ext θ; simp
  have hsin : ∫ θ in (0 : ℝ)..2 * Real.pi, h * Real.sin θ = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_sin_pow_odd_zero_two_pi_eq_zero (k := 1) ⟨0, rfl⟩
    simp only [pow_one] at h1
    rw [h1, mul_zero]
  rw [hfun, intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun θ ↦ h * Real.sin θ)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _), hsin, sub_zero]
  simp

/-- `L_{-2}(h) = π(2 + h^2)` for all `h : ℝ`. -/
theorem lkIntegral_neg_two (h : ℝ) : lkIntegral (-2) h = Real.pi * (2 + h ^ 2) := by
  rw [lkIntegral_def]
  have hfun : (fun θ : ℝ ↦ (1 - h * Real.sin θ) ^ (-(-2 : ℤ))) =
      fun θ ↦ 1 + ((-2 * h) * Real.sin θ + h ^ 2 * Real.sin θ ^ 2) := by
    ext θ; norm_num [zpow_ofNat]; ring
  have hsin1 : ∫ θ in (0 : ℝ)..2 * Real.pi, (-2 * h) * Real.sin θ = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_sin_pow_odd_zero_two_pi_eq_zero (k := 1) ⟨0, rfl⟩
    simp only [pow_one] at h1; rw [h1, mul_zero]
  have hsin2 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ 2 = Real.pi := by
    have hcos : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (2 * θ) / 2 = 0 := by
      have hdiv : (fun θ : ℝ ↦ Real.cos (2 * θ) / 2) =
          fun θ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ) := by ext θ; ring
      have hcomp := intervalIntegral.integral_comp_mul_left Real.cos
        (a := (0 : ℝ)) (b := 2 * Real.pi) (by norm_num : (2 : ℝ) ≠ 0)
      have hsin4 : Real.sin (4 * Real.pi) = 0 := by
        simpa [zero_add, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] using
          Real.sin_add_nat_mul_two_pi 0 2
      simp only [smul_eq_mul, mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring,
        integral_cos, hsin4, Real.sin_zero, sub_self] at hcomp
      rw [hdiv, intervalIntegral.integral_const_mul, hcomp, mul_zero]
    have hcos_int : IntervalIntegrable (fun θ ↦ Real.cos (2 * θ) / 2) volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const
        2).intervalIntegrable 0 (2 * Real.pi)
    rw [show (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 / 2 - Real.cos (2 * θ) / 2 from
      funext Real.sin_sq_eq_half_sub,
      intervalIntegral.integral_sub (f := fun _ ↦ (1 / 2 : ℝ))
        (g := fun θ ↦ Real.cos (2 * θ) / 2) (continuous_const.intervalIntegrable _ _) hcos_int,
      hcos, sub_zero]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rw [hfun,
    intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ))
      (g := fun θ ↦ (-2 * h) * Real.sin θ + h ^ 2 * Real.sin θ ^ 2)
      (continuous_const.intervalIntegrable _ _)
      (((continuous_const.mul Real.continuous_sin).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun θ ↦ (-2 * h) * Real.sin θ)
      (g := fun θ ↦ h ^ 2 * Real.sin θ ^ 2)
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
      ((continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _),
    hsin1, zero_add, intervalIntegral.integral_const_mul, hsin2]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Explicit value `L_1(h) = 2π / √(1 - h^2)` for `h ∈ (-1, 1)`. -/
theorem lkIntegral_one {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    lkIntegral 1 h = 2 * Real.pi / Real.sqrt (1 - h ^ 2) := by
  rw [lkIntegral_def, intervalIntegral_eq_neg_pi_pi_of_periodic (fun θ ↦ by
    simp [Real.sin_add_two_pi])]
  have h1h : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  let s : ℝ := Real.sqrt (1 - h ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1h
  have hs_sq : s ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1h.le
  let F : ℝ → ℝ := fun θ ↦ (2 / s) * Real.arctan ((Real.tan (θ / 2) - h) / s)
  have hderiv : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      HasDerivAt F ((1 - h * Real.sin θ) ^ (-(1 : ℤ))) θ := by
    intro θ hθ
    have hθ2 : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcos_ne : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ2).ne'
    have htan : HasDerivAt (fun x ↦ Real.tan (x / 2))
        ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
      have ht := Real.hasDerivAt_tan_of_mem_Ioo hθ2
      exact ht.comp θ ((hasDerivAt_id' θ).div_const 2)
    have hF := ((Real.hasDerivAt_arctan ((Real.tan (θ / 2) - h) / s)).comp θ
      ((htan.sub_const h).div_const s)).const_mul (2 / s)
    refine hF.congr_deriv ?_
    let t : ℝ := Real.tan (θ / 2)
    have ht_def : t = Real.sin (θ / 2) / Real.cos (θ / 2) := Real.tan_eq_sin_div_cos (θ / 2)
    have h1t : 1 + t ^ 2 = 1 / Real.cos (θ / 2) ^ 2 := by
      rw [ht_def]; field_simp [hcos_ne]; exact Real.cos_sq_add_sin_sq (θ / 2)
    have hsin_eq : Real.sin θ = 2 * t / (1 + t ^ 2) := by
      rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, h1t, ht_def]; field_simp [hcos_ne]
    have hquad_pos : 0 < s ^ 2 + (t - h) ^ 2 := by positivity
    have h1t_pos : 0 < 1 + t ^ 2 := by positivity
    have h1_sub_ne : 1 + ((t - h) / s) ^ 2 ≠ 0 := by positivity
    have hden_eq : 1 - h * (2 * t / (1 + t ^ 2)) = (s ^ 2 + (t - h) ^ 2) / (1 + t ^ 2) := by
      rw [show s ^ 2 + (t - h) ^ 2 = 1 + t ^ 2 - 2 * h * t by rw [hs_sq]; ring]
      field_simp [h1t_pos.ne']
    rw [zpow_neg_one, hsin_eq, hden_eq, inv_div, ← h1t]
    field_simp [hs_pos.ne', h1_sub_ne, hquad_pos.ne']; ring
  have hint : IntervalIntegrable (fun θ ↦ (1 - h * Real.sin θ) ^ (-(1 : ℤ)))
      volume (-Real.pi) Real.pi := by
    have hcont : Continuous fun θ : ℝ ↦ (1 - h * Real.sin θ) ^ (-(1 : ℤ)) := by
      rw [show (fun θ : ℝ ↦ (1 - h * Real.sin θ) ^ (-(1 : ℤ))) =
        fun θ ↦ (1 - h * Real.sin θ)⁻¹ from funext fun θ ↦ zpow_neg_one _]
      exact (continuous_const.sub (continuous_const.mul Real.continuous_sin)).inv₀ fun θ ↦
        (one_sub_mul_sin_pos hh θ).ne'
    exact hcont.intervalIntegrable (-Real.pi) Real.pi
  have ha : Tendsto F (𝓝[>] (-Real.pi)) (𝓝 (-(Real.pi / s))) := by
    have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] (-Real.pi)) (𝓝[>] (-(Real.pi / 2))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [id_def, neg_div] using
          ((continuousAt_id (x := -Real.pi)).div_const (2 : ℝ)).tendsto.mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        change -(Real.pi / 2) < θ / 2; linarith [show -Real.pi < θ from hθ]
    have htan : Tendsto (fun θ ↦ (Real.tan (θ / 2) - h) / s) (𝓝[>] (-Real.pi)) atBot := by
      simpa [sub_eq_add_neg] using
        ((Real.tendsto_tan_neg_pi_div_two.comp hhalf).atBot_add
          (tendsto_const_nhds (x := -h))).atBot_div_const hs_pos
    have hatn := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp htan
    simpa [F, show (2 / s) * -(Real.pi / 2) = -(Real.pi / s) by field_simp [hs_pos.ne']] using
      (tendsto_const_nhds (x := 2 / s)).mul hatn
  have hb : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi / s)) := by
    have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [id_def] using
          ((continuousAt_id (x := Real.pi)).div_const (2 : ℝ)).tendsto.mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        change θ / 2 < Real.pi / 2; linarith [show θ < Real.pi from hθ]
    have htan : Tendsto (fun θ ↦ (Real.tan (θ / 2) - h) / s) (𝓝[<] Real.pi) atTop := by
      simpa [sub_eq_add_neg] using
        ((Real.tendsto_tan_pi_div_two.comp hhalf).atTop_add
          (tendsto_const_nhds (x := -h))).atTop_div_const hs_pos
    have hatn := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan
    simpa [F, show (2 / s) * (Real.pi / 2) = Real.pi / s by field_simp [hs_pos.ne']] using
      (tendsto_const_nhds (x := 2 / s)).mul hatn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (neg_lt_self Real.pi_pos) hderiv hint ha hb]
  dsimp [s]; ring

private lemma continuous_one_sub_mul_sin_zpow {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (k : ℤ) :
    Continuous (fun θ : ℝ ↦ (1 - h * Real.sin θ) ^ k) :=
  (continuous_const.sub (continuous_const.mul Real.continuous_sin)).zpow₀ k fun θ ↦
    Or.inl (one_sub_mul_sin_pos hh θ).ne'

/-- Three-term recurrence for `L_m(h)` across all `m : ℤ` and `h ∈ (-1, 1)`. -/
theorem lkIntegral_recurrence (m : ℤ) {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    (m : ℝ) * (1 - h ^ 2) * lkIntegral (m + 1) h =
      (2 * (m : ℝ) - 1) * lkIntegral m h - ((m : ℝ) - 1) * lkIntegral (m - 1) h := by
  let G : ℝ → ℝ := fun θ ↦ h * Real.cos θ * (1 - h * Real.sin θ) ^ (-m)
  let G' : ℝ → ℝ := fun θ ↦
    -(m : ℝ) * (1 - h ^ 2) * (1 - h * Real.sin θ) ^ (-(m + 1)) +
      (2 * (m : ℝ) - 1) * (1 - h * Real.sin θ) ^ (-m) -
      ((m : ℝ) - 1) * (1 - h * Real.sin θ) ^ (-(m - 1))
  have hderiv : ∀ θ : ℝ, HasDerivAt G (G' θ) θ := fun θ ↦ by
    have hu_ne : 1 - h * Real.sin θ ≠ 0 := (one_sub_mul_sin_pos hh θ).ne'
    have hu : HasDerivAt (fun x ↦ 1 - h * Real.sin x) (-h * Real.cos θ) θ :=
      (((Real.hasDerivAt_sin θ).const_mul h).const_sub 1).congr_deriv (by ring)
    have hzpow : HasDerivAt (fun x ↦ (1 - h * Real.sin x) ^ (-m))
        ((-m : ℝ) * (1 - h * Real.sin θ) ^ ((-m : ℝ) - 1) * (-h * Real.cos θ)) θ :=
      ((hu.rpow_const (Or.inl hu_ne)).congr_deriv (by simp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (Real.rpow_intCast _ _).symm)
    refine ((Real.hasDerivAt_cos θ).const_mul h |>.mul hzpow).congr_deriv ?_
    have hz1 : (1 - h * Real.sin θ) ^ ((-m : ℝ) - 1) = (1 - h * Real.sin θ) ^ (-m - 1) := by
      rw [show ((-m : ℝ) - 1) = ((-m - 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    have hz2 : (1 - h * Real.sin θ) ^ (-m) =
        (1 - h * Real.sin θ) * (1 - h * Real.sin θ) ^ (-m - 1) := by
      rw [← zpow_one_add₀ hu_ne (-m - 1), add_sub_cancel]
    have hz3 : (1 - h * Real.sin θ) ^ (-(m - 1)) =
        (1 - h * Real.sin θ) ^ 2 * (1 - h * Real.sin θ) ^ (-m - 1) := by
      rw [show (-(m - 1) : ℤ) = 2 + (-m - 1) by omega, zpow_add₀ hu_ne, zpow_ofNat]
    dsimp [G']
    rw [hz1, show -(m + 1) = -m - 1 by ring, hz2, hz3]
    calc (h * -Real.sin θ) * ((1 - h * Real.sin θ) * (1 - h * Real.sin θ) ^ (-m - 1)) +
          h * Real.cos θ * ((-m : ℝ) * (1 - h * Real.sin θ) ^ (-m - 1) * (-h * Real.cos θ))
        = (-(1 - (1 - h * Real.sin θ)) * (1 - h * Real.sin θ) +
            (m : ℝ) * (h ^ 2 * (1 - Real.sin θ ^ 2))) * (1 - h * Real.sin θ) ^ (-m - 1) := by
          rw [← Real.cos_sq' θ]; ring
      _ = _ := by
          have hs : h ^ 2 * (1 - Real.sin θ ^ 2) = h ^ 2 - (1 - (1 - h * Real.sin θ)) ^ 2 := by
            ring
          rw [hs]; ring
  have h1 : IntervalIntegrable
      (fun θ ↦ -(m : ℝ) * (1 - h ^ 2) * (1 - h * Real.sin θ) ^ (-(m + 1)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_one_sub_mul_sin_zpow hh (-(m + 1)))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ ↦ (2 * (m : ℝ) - 1) * (1 - h * Real.sin θ) ^ (-m))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_one_sub_mul_sin_zpow hh (-m))).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ ↦ ((m : ℝ) - 1) * (1 - h * Real.sin θ) ^ (-(m - 1)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_one_sub_mul_sin_zpow hh (-(m - 1)))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hderiv θ) ((h1.add h2).sub h3)
  have hper : G (2 * Real.pi) = G 0 := by simp [G]
  rw [hper, sub_self] at hftc
  have hlin : ∫ θ in (0 : ℝ)..2 * Real.pi, G' θ =
      -(m : ℝ) * (1 - h ^ 2) * lkIntegral (m + 1) h +
        (2 * (m : ℝ) - 1) * lkIntegral m h - ((m : ℝ) - 1) * lkIntegral (m - 1) h := by
    dsimp [G']
    rw [intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← lkIntegral_def, ← lkIntegral_def, ← lkIntegral_def]
  rw [hlin] at hftc; linarith

/-- Explicit value `L_2(h) = 2π / ((1 - h^2) * √(1 - h^2))` for `h ∈ (-1, 1)`. -/
theorem lkIntegral_two {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    lkIntegral 2 h = 2 * Real.pi / ((1 - h ^ 2) * Real.sqrt (1 - h ^ 2)) := by
  have hrec := lkIntegral_recurrence 1 hh
  norm_num at hrec
  rw [lkIntegral_one hh] at hrec
  have h1h : 1 - h ^ 2 ≠ 0 := by nlinarith [hh.1, hh.2]
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2])).ne'
  have h2 : lkIntegral 2 h = (2 * Real.pi / Real.sqrt (1 - h ^ 2)) / (1 - h ^ 2) :=
    (eq_div_iff h1h).mpr (by rw [mul_comm]; exact hrec)
  rw [h2]; field_simp [h1h, hs]

/-- Explicit value `L_3(h) = π (2 + h^2) / ((1 - h^2)^2 * √(1 - h^2))` for `h ∈ (-1, 1)`
(specializing `(2.8)` at `k = 3`). -/
theorem lkIntegral_three {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    lkIntegral 3 h = Real.pi * (2 + h ^ 2) / ((1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2)) := by
  have hrec := lkIntegral_recurrence 2 hh
  norm_num at hrec
  rw [lkIntegral_two hh, lkIntegral_one hh] at hrec
  have h1h : 1 - h ^ 2 ≠ 0 := by nlinarith [hh.1, hh.2]
  have hs : Real.sqrt (1 - h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2])).ne'
  have h2 : lkIntegral 3 h =
      (3 * (2 * Real.pi / ((1 - h ^ 2) * Real.sqrt (1 - h ^ 2))) -
        2 * Real.pi / Real.sqrt (1 - h ^ 2)) / (2 * (1 - h ^ 2)) :=
    (eq_div_iff (mul_ne_zero two_ne_zero h1h)).mpr (by rw [mul_comm]; exact hrec)
  rw [h2]; field_simp [h1h, hs]; ring

/-- Positive-index reduction `(2.8)`: for `k ≥ 1` and `h ∈ (-1, 1)`,
`L_k(h) = ((1 - h^2)^(k - 1) * √(1 - h^2))⁻¹ * L_{1 - k}(h)`. -/
theorem lkIntegral_pos_eq {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    lkIntegral (k : ℤ) h =
      ((1 - h ^ 2) ^ (k - 1) * Real.sqrt (1 - h ^ 2))⁻¹ * lkIntegral (1 - (k : ℤ)) h := by
  have hd_pos : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hd_ne : 1 - h ^ 2 ≠ 0 := hd_pos.ne'
  have hs_ne : Real.sqrt (1 - h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · norm_num [lkIntegral_one hh, lkIntegral_zero h, div_eq_inv_mul]
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have hn1 : 1 ≤ n := by omega
      have ih_n := ih n (by omega) hn1
      have hrec_pos := lkIntegral_recurrence (n : ℤ) hh
      have hrec_neg := lkIntegral_recurrence (1 - (n : ℤ)) hh
      have hrec_neg' : (2 * (n : ℝ) - 1) * lkIntegral (1 - (n : ℤ)) h -
          ((n : ℝ) - 1) * (1 - h ^ 2) * lkIntegral (2 - (n : ℤ)) h =
          (n : ℝ) * lkIntegral (-(n : ℤ)) h := by
        rw [show (1 - (n : ℤ) + 1 : ℤ) = 2 - (n : ℤ) by omega,
          show (1 - (n : ℤ) - 1 : ℤ) = -(n : ℤ) by omega] at hrec_neg
        push_cast at hrec_neg; linarith
      have h_prev : lkIntegral ((n : ℤ) - 1) h =
          ((1 - h ^ 2) ^ (n - 1) * Real.sqrt (1 - h ^ 2))⁻¹ * (1 - h ^ 2) *
            lkIntegral (2 - (n : ℤ)) h := by
        rcases eq_or_lt_of_le hn1 with rfl | hn2
        · norm_num [lkIntegral_zero h, lkIntegral_one hh, hd_ne]
          field_simp [hd_ne, hs_ne]; exact Real.sq_sqrt hd_pos.le
        · have ih_n1 := ih (n - 1) (by omega) (by omega)
          have hcast2 : 1 - ((n - 1 : ℕ) : ℤ) = 2 - (n : ℤ) := by omega
          have hcast1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [hcast2, hcast1] at ih_n1
          rw [ih_n1, show (1 - h ^ 2) ^ (n - 1) = (1 - h ^ 2) ^ (n - 1 - 1) * (1 - h ^ 2) by
            rw [← pow_succ, show n - 1 - 1 + 1 = n - 1 by omega]]
          field_simp [hd_ne, hs_ne]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      push_cast at hrec_pos
      have hmul : (n : ℝ) * (1 - h ^ 2) * lkIntegral ((n + 1 : ℕ) : ℤ) h =
          ((1 - h ^ 2) ^ (n - 1) * Real.sqrt (1 - h ^ 2))⁻¹ *
            ((n : ℝ) * lkIntegral (-(n : ℤ)) h) := by
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, hrec_pos, ih_n, h_prev, ← hrec_neg']
        ring
      have hdiv := congrArg (· / ((n : ℝ) * (1 - h ^ 2))) hmul
      rw [show (1 - ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) by omega,
        show (1 - h ^ 2) ^ (n + 1 - 1) = (1 - h ^ 2) ^ (n - 1) * (1 - h ^ 2) by
          rw [← pow_succ, show n - 1 + 1 = n + 1 - 1 by omega]]
      field_simp [hn_ne, hd_ne, hs_ne] at hdiv ⊢; linarith

/-- Positive-index reduction `(2.8)` in real-power form: for `k ≥ 1` and `h ∈ (-1, 1)`,
`L_k(h) = (1 - h^2)^(1/2 - k) * L_{1 - k}(h)`. -/
theorem lkIntegral_pos_rpow_eq {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    lkIntegral (k : ℤ) h =
      (1 - h ^ 2) ^ (1 / 2 - (k : ℝ)) * lkIntegral (1 - (k : ℤ)) h := by
  have hd_pos : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  rw [lkIntegral_pos_eq hk hh]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - h ^ 2) (k - 1), ← Real.rpow_add hd_pos,
    ← Real.rpow_neg hd_pos.le]
  congr 1
  have hk_eq : k - 1 + 1 = k := by omega
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq
  linarith

/-- Exact-degree polynomial representation `(2.8)` for positive index `k ≥ 1`:
there exists `P : Polynomial ℝ` of `natDegree = (k - 1) / 2` such that for all `h ∈ (-1, 1)`,
`L_k(h) = P(h^2) / ((1 - h^2)^(k - 1) * √(1 - h^2))`. -/
theorem lkIntegral_pos_poly {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = (k - 1) / 2 ∧
      ∀ h ∈ Ioo (-1 : ℝ) 1,
        lkIntegral (k : ℤ) h =
          P.eval (h ^ 2) / ((1 - h ^ 2) ^ (k - 1) * Real.sqrt (1 - h ^ 2)) := by
  obtain ⟨P, hdeg, hP⟩ := lkIntegral_neg_nat (k - 1)
  refine ⟨P, hdeg, fun h hh ↦ ?_⟩
  rw [lkIntegral_pos_eq hk hh, show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega, hP h,
    div_eq_inv_mul]

/-- Exact-degree polynomial representation `(2.8)` in real-power form for `k ≥ 1`:
there exists `P : Polynomial ℝ` of `natDegree = (k - 1) / 2` such that for all `h ∈ (-1, 1)`,
`L_k(h) = P(h^2) * (1 - h^2)^(1/2 - k)`. -/
theorem lkIntegral_pos_poly_rpow {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = (k - 1) / 2 ∧
      ∀ h ∈ Ioo (-1 : ℝ) 1,
        lkIntegral (k : ℤ) h = P.eval (h ^ 2) * (1 - h ^ 2) ^ (1 / 2 - (k : ℝ)) := by
  obtain ⟨P, hdeg, hP⟩ := lkIntegral_neg_nat (k - 1)
  refine ⟨P, hdeg, fun h hh ↦ ?_⟩
  rw [lkIntegral_pos_rpow_eq hk hh, show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega, hP h,
    mul_comm]

/-! ### 4. Binomial Reduction `(2.11)` (`main.tex:178`) -/

/-- Equation `(2.11)` over `[0, 2π]`: for `h ∈ (-1, 1) \ {0}`,
`∫_0^{2π} sin^k θ / (1 - h sin θ)^n dθ = h^(-k) ∑_{i=0}^k (-1)^i C(k, i) L_{n-i}(h)`. -/
theorem eq_2_11_zero_two_pi (k : ℕ) (n : ℤ) {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (hh0 : h ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ k / (1 - h * Real.sin θ) ^ n =
      (h ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * lkIntegral (n - (i : ℤ)) h := by
  have hint : ∀ i ∈ Finset.range (k + 1), IntervalIntegrable
      (fun θ ↦ ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ)) * (1 - h * Real.sin θ) ^ (-(n - (i : ℤ))))
      volume 0 (2 * Real.pi) := fun i _ ↦
    (Continuous.mul continuous_const
      (continuous_one_sub_mul_sin_zpow hh (-(n - (i : ℤ))))).intervalIntegrable 0 (2 * Real.pi)
  have hcongr : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ k / (1 - h * Real.sin θ) ^ n =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (h ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ)) *
          (1 - h * Real.sin θ) ^ (-(n - (i : ℤ))) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hu_ne : 1 - h * Real.sin θ ≠ 0 := (one_sub_mul_sin_pos hh θ).ne'
    have hbin : (h * Real.sin θ) ^ k = ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * (1 - h * Real.sin θ) ^ i := by
      rw [show h * Real.sin θ = -(1 - h * Real.sin θ) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    have hdiv : (h ^ k * Real.sin θ ^ k) / (1 - h * Real.sin θ) ^ n =
        ∑ i ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ)) * (1 - h * Real.sin θ) ^ (-(n - (i : ℤ))) := by
      rw [← mul_pow, hbin, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_div_assoc, ← zpow_natCast (1 - h * Real.sin θ) i, ← zpow_sub₀ hu_ne,
        show (i : ℤ) - n = -(n - (i : ℤ)) by ring]
    rw [← hdiv, ← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero k hh0)]
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum _ _ _ _ hint]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← lkIntegral_def, mul_assoc]

/-- Equation `(2.11)` over `[-π, π]`: for `h ∈ (-1, 1) \ {0}`,
`∫_{-π}^{π} sin^k θ / (1 - h sin θ)^n dθ = h^(-k) ∑_{i=0}^k (-1)^i C(k, i) L_{n-i}(h)`. -/
theorem eq_2_11 (k : ℕ) (n : ℤ) {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (hh0 : h ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ k / (1 - h * Real.sin θ) ^ n =
      (h ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * lkIntegral (n - (i : ℤ)) h := by
  have hper : Function.Periodic (fun θ ↦ Real.sin θ ^ k / (1 - h * Real.sin θ) ^ n)
      (2 * Real.pi) := fun θ ↦ by simp [Real.sin_add_two_pi]
  rw [← intervalIntegral_eq_neg_pi_pi_of_periodic hper]
  exact eq_2_11_zero_two_pi k n hh hh0

end Papers.arxiv_2503_09014

end
