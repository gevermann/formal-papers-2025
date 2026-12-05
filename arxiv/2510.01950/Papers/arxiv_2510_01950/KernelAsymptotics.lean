module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.KernelIdentities

import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Heat Kernel Pointwise Bounds and Short-Time Asymptotics

Formalizes the pointwise off-diagonal estimates and short-time diagonal asymptotics for
`\tilde{\rho}(x, y)` and `\mathcal{K}(x, y)` (`\label{lem:equiva}`, L316–323)
from Section 2.2 of Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`).

## Main declarations

* `abs_rhoTilde_le` (`\label{eq:color}`, L318)
* `abs_kKernel_le` (`\label{eq:color}`, L319–320)
* `tendsto_sqrt_mul_rhoTilde_self`, `tendsto_sqrt_mul_kKernel_self` (`\label{eq:color}`, L321)
-/

open Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_2510_01950

public section

private def intFourEquiv : ℕ ⊕ ℕ ⊕ Unit ⊕ Unit ≃ ℤ where
  toFun
    | .inl k => (k : ℤ) + 1
    | .inr (.inl k) => -((k : ℤ) + 2)
    | .inr (.inr (.inl ())) => 0
    | .inr (.inr (.inr ())) => -1
  invFun n :=
    if 1 ≤ n then .inl (n - 1).toNat
    else if n = 0 then .inr (.inr (.inl ()))
    else if n = -1 then .inr (.inr (.inr ()))
    else .inr (.inl (-n - 2).toNat)
  left_inv x := by
    rcases x with k | k | ⟨⟩ | ⟨⟩
    · dsimp only
      split_ifs
      · congr 1; omega
      all_goals omega
    · dsimp only
      split_ifs
      all_goals first | omega | (congr 2; omega)
    · rfl
    · rfl
  right_inv n := by
    dsimp only
    split_ifs with h1 h2 h3
    · dsimp only; omega
    · exact h2.symm
    · exact h3.symm
    · dsimp only; omega

private lemma exp_neg_sq_div_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    Real.exp (-a / ρ) ≤ ρ / a := by
  have h1 : a / ρ ≤ Real.exp (a / ρ) :=
    le_trans (by linarith) (Real.add_one_le_exp (a / ρ))
  have hexp : Real.exp (-a / ρ) = (Real.exp (a / ρ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]
  have hpos : 0 < a / ρ := div_pos ha hρ
  calc (Real.exp (a / ρ))⁻¹ ≤ (a / ρ)⁻¹ := inv_anti₀ hpos h1
    _ = ρ / a := inv_div a ρ

private lemma summable_rho_div_succ_sq {ρ : ℝ} :
    Summable fun k : ℕ ↦ ρ / ((k : ℝ) + 1) ^ 2 := by
  have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  exact (hzeta.mul_left ρ).congr fun k ↦ by ring

private lemma summable_exp_neg_succ_sq_div {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) :=
  Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ exp_neg_sq_div_le (by positivity) hρ) summable_rho_div_succ_sq

private lemma tsum_exp_neg_succ_sq_div_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) ≤ π ^ 2 * ρ / 6 := by
  have hs_inv : Summable fun k : ℕ ↦ ρ / ((k : ℝ) + 1) ^ 2 := summable_rho_div_succ_sq
  have hs_exp : Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) :=
    summable_exp_neg_succ_sq_div hρ
  have hsum_zeta : ∑' k : ℕ, ρ / ((k : ℝ) + 1) ^ 2 = π ^ 2 * ρ / 6 := by
    have h1 : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
      have hz := hasSum_zeta_two.tsum_eq
      have hs0 := hasSum_zeta_two.summable
      have hsplit := hs0.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, zero_add, hz] at hsplit
      simpa only [Nat.cast_add, Nat.cast_one] using hsplit
    calc ∑' k : ℕ, ρ / ((k : ℝ) + 1) ^ 2
        = ∑' k : ℕ, ρ * (1 / ((k : ℝ) + 1) ^ 2) := tsum_congr fun k ↦ by ring
      _ = ρ * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := tsum_mul_left
      _ = ρ * (π ^ 2 / 6) := by rw [h1]
      _ = π ^ 2 * ρ / 6 := by ring
  calc ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ)
      ≤ ∑' k : ℕ, ρ / ((k : ℝ) + 1) ^ 2 :=
        hs_exp.tsum_le_tsum (fun k ↦ exp_neg_sq_div_le (by positivity) hρ) hs_inv
    _ = π ^ 2 * ρ / 6 := hsum_zeta

private lemma summable_rhoTilde_term {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) -
      Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)) := by
  have hs1 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-((y - x) / 2)) hρ
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  have hs2 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-((y + x) / 2)) hρ
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  exact hs1.sub hs2

private lemma tsum_int_split (f : ℤ → ℝ) (hs : Summable f) :
    ∑' n : ℤ, f n =
      (f 0 + f (-1)) + (∑' k : ℕ, f ((k : ℤ) + 1) + ∑' k : ℕ, f (-((k : ℤ) + 2))) := by
  have hs_equiv : Summable (f ∘ intFourEquiv) := intFourEquiv.summable_iff.mpr hs
  have hs_l := hs_equiv.comp_injective Sum.inl_injective
  have hs_r := hs_equiv.comp_injective Sum.inr_injective
  have hs_rl := hs_r.comp_injective Sum.inl_injective
  have hs_rr := hs_r.comp_injective Sum.inr_injective
  have hs_rrl := hs_rr.comp_injective Sum.inl_injective
  have hs_rrr := hs_rr.comp_injective Sum.inr_injective
  have h1 : ∑' u, (f ∘ intFourEquiv) u =
      ∑' a, (f ∘ intFourEquiv) (.inl a) + ∑' b, (f ∘ intFourEquiv) (.inr b) :=
    hs_l.tsum_sum hs_r
  have h2 : ∑' b, (f ∘ intFourEquiv) (.inr b) =
      ∑' a, (f ∘ intFourEquiv) (.inr (.inl a)) + ∑' c, (f ∘ intFourEquiv) (.inr (.inr c)) :=
    hs_rl.tsum_sum hs_rr
  have h3 : ∑' c, (f ∘ intFourEquiv) (.inr (.inr c)) =
      ∑' u1, (f ∘ intFourEquiv) (.inr (.inr (.inl u1))) +
        ∑' u2, (f ∘ intFourEquiv) (.inr (.inr (.inr u2))) :=
    hs_rrl.tsum_sum hs_rrr
  have hu1 : ∑' u1 : Unit, (f ∘ intFourEquiv) (.inr (.inr (.inl u1))) = f 0 :=
    tsum_eq_single () fun ⟨⟩ h ↦ (h rfl).elim
  have hu2 : ∑' u2 : Unit, (f ∘ intFourEquiv) (.inr (.inr (.inr u2))) = f (-1) :=
    tsum_eq_single () fun ⟨⟩ h ↦ (h rfl).elim
  rw [(intFourEquiv.tsum_eq f).symm]
  change ∑' u, (f ∘ intFourEquiv) u = _
  rw [h1, h2, h3, hu1, hu2]
  dsimp only [Function.comp_apply, intFourEquiv, Equiv.coe_fn_mk]
  ring

private noncomputable def rhoTildeTerm (ρ x₁ x₂ : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-(2 * (n : ℝ) + x₂ - x₁) ^ 2 / (4 * ρ)) -
    Real.exp (-(2 * (n : ℝ) + x₂ + x₁) ^ 2 / (4 * ρ))

private lemma abs_rhoTildeTerm_neg1_le {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) (hx₂ : x₂ < 1) :
    |rhoTildeTerm ρ x₁ x₂ (-1)| ≤ Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) := by
  dsimp [rhoTildeTerm]
  have h1 : Real.exp (-(2 * ((-1 : ℤ) : ℝ) + x₂ - x₁) ^ 2 / (4 * ρ)) ≤
      Real.exp (-(2 * ((-1 : ℤ) : ℝ) + x₂ + x₁) ^ 2 / (4 * ρ)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    have hsq : (2 * ((-1 : ℤ) : ℝ) + x₂ + x₁) ^ 2 ≤ (2 * ((-1 : ℤ) : ℝ) + x₂ - x₁) ^ 2 := by
      simp only [Int.cast_neg, Int.cast_one]; nlinarith
    exact div_le_div_of_nonneg_right hsq (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
  calc Real.exp (-(2 * ((-1 : ℤ) : ℝ) + x₂ + x₁) ^ 2 / (4 * ρ)) -
        Real.exp (-(2 * ((-1 : ℤ) : ℝ) + x₂ - x₁) ^ 2 / (4 * ρ))
      ≤ Real.exp (-(2 * ((-1 : ℤ) : ℝ) + x₂ + x₁) ^ 2 / (4 * ρ)) := by
        linarith [Real.exp_pos (-(2 * ((-1 : ℤ) : ℝ) + x₂ - x₁) ^ 2 / (4 * ρ))]
    _ ≤ Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        have hsq : (x₂ - x₁) ^ 2 ≤ (2 * ((-1 : ℤ) : ℝ) + x₂ + x₁) ^ 2 := by
          simp only [Int.cast_neg, Int.cast_one]
          nlinarith [show (0 : ℝ) ≤ 2 - x₁ - x₂ by linarith,
            show 0 ≤ x₂ - x₁ by linarith, show (x₂ - x₁) ≤ 2 - x₁ - x₂ by linarith]
        exact div_le_div_of_nonneg_right hsq (by positivity)

private lemma abs_tsum_rhoTildeTerm_pos_le {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) :
    |∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1)| ≤ π ^ 2 * ρ / 6 := by
  have hs : Summable (rhoTildeTerm ρ x₁ x₂) := summable_rhoTilde_term hρ x₁ x₂
  have hs_pos : Summable fun k : ℕ ↦ rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have h4ρ : 0 ≤ 4 * ρ := by positivity
  have hbd : ∀ k : ℕ, |rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1)| ≤
      Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := fun k ↦ by
    dsimp [rhoTildeTerm]
    have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.exp (-(2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 / (4 * ρ)) ≤
        Real.exp (-(2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 / (4 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hpos : 0 ≤ 2 * ((k : ℝ) + 1) + x₂ - x₁ := by linarith
      have hsq : (2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 ≤
          (2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right hsq h4ρ
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    calc Real.exp (-(2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 / (4 * ρ)) -
          Real.exp (-(2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 / (4 * ρ))
        ≤ Real.exp (-(2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 / (4 * ρ)) := by
          linarith [Real.exp_pos (-(2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 / (4 * ρ))]
      _ ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := by
          rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          have hlin : 2 * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) + x₂ - x₁ := by linarith
          have hsq : 4 * ((k : ℝ) + 1) ^ 2 ≤
              (2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hsq h4ρ
          rw [show 4 * ((k : ℝ) + 1) ^ 2 / (4 * ρ) = ((k : ℝ) + 1) ^ 2 / ρ by field_simp] at hdiv
          exact hdiv
  have hnorm : ‖∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1)‖ ≤
      ∑' k : ℕ, ‖rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1)‖ := norm_tsum_le_tsum_norm hs_pos.norm
  have htsum_bd : ∑' k : ℕ, ‖rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1)‖ ≤
      ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) :=
    hs_pos.norm.tsum_le_tsum (fun k ↦ (Real.norm_eq_abs _).trans_le (hbd k))
      (summable_exp_neg_succ_sq_div hρ)
  rw [← Real.norm_eq_abs]
  exact hnorm.trans (htsum_bd.trans (tsum_exp_neg_succ_sq_div_le hρ))

private lemma abs_tsum_rhoTildeTerm_neg_le {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) (hx₂ : x₂ < 1) :
    |∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))| ≤ π ^ 2 * ρ / 6 := by
  have hs : Summable (rhoTildeTerm ρ x₁ x₂) := summable_rhoTilde_term hρ x₁ x₂
  have hs_neg : Summable fun k : ℕ ↦ rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have h4ρ : 0 ≤ 4 * ρ := by positivity
  have hbd : ∀ k : ℕ, |rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))| ≤
      Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := fun k ↦ by
    dsimp [rhoTildeTerm]
    have hcast : ((-((k : ℤ) + 2) : ℤ) : ℝ) = -((k : ℝ) + 2) := by push_cast; ring
    rw [hcast]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.exp (-(2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 / (4 * ρ)) ≤
        Real.exp (-(2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 / (4 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hpos : 0 ≤ 2 * ((k : ℝ) + 2) - x₂ - x₁ := by linarith
      have hsq : (2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 ≤
          (2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right hsq h4ρ
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    calc Real.exp (-(2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 / (4 * ρ)) -
          Real.exp (-(2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 / (4 * ρ))
        ≤ Real.exp (-(2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 / (4 * ρ)) := by
          linarith [Real.exp_pos (-(2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 / (4 * ρ))]
      _ ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := by
          rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          have hlin : 2 * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 2) - x₂ - x₁ := by linarith
          have hsq : 4 * ((k : ℝ) + 1) ^ 2 ≤
              (2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hsq h4ρ
          rw [show 4 * ((k : ℝ) + 1) ^ 2 / (4 * ρ) = ((k : ℝ) + 1) ^ 2 / ρ by field_simp] at hdiv
          exact hdiv
  have hnorm : ‖∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))‖ ≤
      ∑' k : ℕ, ‖rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))‖ := norm_tsum_le_tsum_norm hs_neg.norm
  have htsum_bd : ∑' k : ℕ, ‖rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))‖ ≤
      ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) :=
    hs_neg.norm.tsum_le_tsum (fun k ↦ (Real.norm_eq_abs _).trans_le (hbd k))
      (summable_exp_neg_succ_sq_div hρ)
  rw [← Real.norm_eq_abs]
  exact hnorm.trans (htsum_bd.trans (tsum_exp_neg_succ_sq_div_le hρ))

private lemma abs_rhoTilde_le_of_le {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) (hx₂ : x₂ < 1) :
    |rhoTilde ρ x₁ x₂| ≤ (π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) +
      π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
  rw [rhoTilde_apply, abs_mul]
  have hpiρ : 0 < π * ρ := mul_pos pi_pos hρ
  have hpref : |(4 * π * ρ) ^ (-(1 / 2 : ℝ))| = (4 * π * ρ) ^ (-(1 / 2 : ℝ)) :=
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  rw [hpref]
  have hf0_nn : 0 ≤ rhoTildeTerm ρ x₁ x₂ 0 := by
    dsimp [rhoTildeTerm]
    rw [sub_nonneg, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    simp only [Int.cast_zero, mul_zero, zero_add]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hf0_le : |rhoTildeTerm ρ x₁ x₂ 0| ≤ Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) := by
    rw [abs_of_nonneg hf0_nn]
    dsimp [rhoTildeTerm]
    have : 0 ≤ Real.exp (-(2 * (0 : ℤ) + x₂ + x₁) ^ 2 / (4 * ρ)) := (Real.exp_pos _).le
    simp only [Int.cast_zero, mul_zero, zero_add] at this ⊢
    linarith
  have hneg1_le := abs_rhoTildeTerm_neg1_le hρ hx₁ hle hx₂
  have htail_pos := abs_tsum_rhoTildeTerm_pos_le hρ hx₁ hle
  have htail_neg := abs_tsum_rhoTildeTerm_neg_le hρ hx₁ hle hx₂
  have hs : Summable (rhoTildeTerm ρ x₁ x₂) := summable_rhoTilde_term hρ x₁ x₂
  have hsum_abs : |∑' n : ℤ, rhoTildeTerm ρ x₁ x₂ n| ≤
      2 * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) + π ^ 2 * ρ / 3 := by
    rw [tsum_int_split (rhoTildeTerm ρ x₁ x₂) hs]
    calc |(rhoTildeTerm ρ x₁ x₂ 0 + rhoTildeTerm ρ x₁ x₂ (-1)) +
          (∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1) +
            ∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2)))|
        ≤ (|rhoTildeTerm ρ x₁ x₂ 0| + |rhoTildeTerm ρ x₁ x₂ (-1)|) +
            (|∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1)| +
              |∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))|) := by
          linarith [abs_add_le (rhoTildeTerm ρ x₁ x₂ 0 + rhoTildeTerm ρ x₁ x₂ (-1))
            (∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1) +
              ∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2))),
            abs_add_le (rhoTildeTerm ρ x₁ x₂ 0) (rhoTildeTerm ρ x₁ x₂ (-1)),
            abs_add_le (∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ ((k : ℤ) + 1))
              (∑' k : ℕ, rhoTildeTerm ρ x₁ x₂ (-((k : ℤ) + 2)))]
      _ ≤ 2 * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) + π ^ 2 * ρ / 3 := by
          linarith [hf0_le, hneg1_le, htail_pos, htail_neg]
  have hcoef : (4 * π * ρ) ^ (-(1 / 2 : ℝ)) * 2 = (π * ρ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (4 * π * ρ : ℝ) = 4 * (π * ρ) by ring, Real.mul_rpow (by norm_num) hpiρ.le,
      show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num; ring
  have hcoef2 : (4 * π * ρ) ^ (-(1 / 2 : ℝ)) * (π ^ 2 * ρ / 3) =
      π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
    calc (4 * π * ρ) ^ (-(1 / 2 : ℝ)) * (π ^ 2 * ρ / 3)
        = (π * ρ) ^ (-(1 / 2 : ℝ)) * (π ^ 2 * ρ / 6) := by
          rw [← hcoef]; ring
      _ = π ^ (-(1 / 2 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)) * (π ^ (2 : ℝ) * ρ ^ (1 : ℝ)) / 6 := by
          rw [Real.mul_rpow pi_pos.le hρ.le, Real.rpow_one, Real.rpow_two]; ring
      _ = (π ^ (-(1 / 2 : ℝ)) * π ^ (2 : ℝ)) * (ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 : ℝ)) / 6 := by
          ring
      _ = π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
          rw [← Real.rpow_add pi_pos, ← Real.rpow_add hρ]
          norm_num
  calc (4 * π * ρ) ^ (-(1 / 2 : ℝ)) * |∑' n : ℤ, rhoTildeTerm ρ x₁ x₂ n|
      ≤ (4 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) + π ^ 2 * ρ / 3) :=
        mul_le_mul_of_nonneg_left hsum_abs (Real.rpow_nonneg (by positivity) _)
    _ = ((4 * π * ρ) ^ (-(1 / 2 : ℝ)) * 2) * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) +
          (4 * π * ρ) ^ (-(1 / 2 : ℝ)) * (π ^ 2 * ρ / 3) := by ring
    _ = (π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) +
          π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by rw [hcoef, hcoef2]

/-- Pointwise off-diagonal estimate for `\tilde{\rho}(x₁, x₂)` (`\label{eq:color}`, L318). -/
theorem abs_rhoTilde_le {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (0 : ℝ) 1) :
    |rhoTilde ρ x₁ x₂| ≤ (π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x₂ - x₁) ^ 2 / (4 * ρ)) +
      π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
  rcases le_total x₁ x₂ with hle | hle
  · exact abs_rhoTilde_le_of_le hρ hx₁.1 hle hx₂.2
  · rw [rhoTilde_symm ρ x₁ x₂, show (x₂ - x₁) ^ 2 = (x₁ - x₂) ^ 2 by ring]
    exact abs_rhoTilde_le_of_le hρ hx₂.1 hle hx₁.2

/-- Pointwise off-diagonal estimate for `\mathcal{K}(x₁, x₂)` (`\label{eq:color}`, L319–320). -/
theorem abs_kKernel_le {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (0 : ℝ) 1) :
    |kKernel ρ x₁ x₂| ≤ (2 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) +
      Real.sqrt 2 * π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
  rw [kKernel_eq_rhoTilde_two_mul hρ x₁ x₂]
  have h := abs_rhoTilde_le (by positivity : 0 < 2 * ρ) hx₁ hx₂
  refine h.trans_eq ?_
  rw [show π * (2 * ρ) = 2 * π * ρ by ring, show 4 * (2 * ρ) = 8 * ρ by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le, Real.sqrt_eq_rpow]
  ring

/-- Short-time diagonal limit `\sqrt{4\pi\rho}\,\tilde{\rho}(x, x) \to 1` as `\rho \to 0⁺`. -/
theorem tendsto_sqrt_mul_rhoTilde_self_raw {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ρ ↦ Real.sqrt (4 * π * ρ) * rhoTilde ρ x x) (𝓝[>] 0) (𝓝 1) := by
  have hinv_top : Tendsto (fun ρ : ℝ ↦ ρ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hexp_zero : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun ρ : ℝ ↦ Real.exp (-c / ρ)) (𝓝[>] 0) (𝓝 0) := fun {c} hc ↦ by
    have hmul : Tendsto (fun ρ : ℝ ↦ -(c * ρ⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atBot_iff.mpr (hinv_top.const_mul_atTop hc)
    exact (Real.tendsto_exp_atBot.comp hmul).congr fun ρ ↦ by
      dsimp; rw [← neg_mul, ← div_eq_mul_inv]
  have hlin_zero : Tendsto (fun ρ : ℝ ↦ π ^ 2 * ρ / 3) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous fun ρ : ℝ ↦ π ^ 2 * ρ / 3 := by fun_prop
    simpa using ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have heq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Real.sqrt (4 * π * ρ) * rhoTilde ρ x x =
        ((1 - Real.exp (-x ^ 2 / ρ)) + (Real.exp (-1 / ρ) - Real.exp (-(1 - x) ^ 2 / ρ))) +
          (∑' k : ℕ, (Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) -
            Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ)) +
          ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) -
            Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ))) := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have h4piρ : 0 < 4 * π * ρ := by positivity
    have hsqrt : Real.sqrt (4 * π * ρ) * (4 * π * ρ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h4piρ]; norm_num
    rw [rhoTilde_apply, ← mul_assoc, hsqrt, one_mul]
    let f : ℤ → ℝ := fun n ↦ Real.exp (-(2 * (n : ℝ) + x - x) ^ 2 / (4 * ρ)) -
      Real.exp (-(2 * (n : ℝ) + x + x) ^ 2 / (4 * ρ))
    have hs : Summable f := summable_rhoTilde_term hρ x x
    rw [tsum_int_split f hs]
    have hf0 : f 0 = 1 - Real.exp (-x ^ 2 / ρ) := by
      dsimp [f]
      simp only [Int.cast_zero, mul_zero, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero]
      congr 2; ring
    have hf_neg1 : f (-1) = Real.exp (-1 / ρ) - Real.exp (-(1 - x) ^ 2 / ρ) := by
      dsimp [f]
      simp only [Int.cast_neg, Int.cast_one]
      congr 2 <;> ring
    have hpos : ∑' k : ℕ, f ((k : ℤ) + 1) = ∑' k : ℕ, (Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ)) := by
      refine tsum_congr fun k ↦ ?_
      dsimp [f]; push_cast; congr 2 <;> ring
    have hneg : ∑' k : ℕ, f (-((k : ℤ) + 2)) = ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ)) := by
      refine tsum_congr fun k ↦ ?_
      dsimp [f]; push_cast; congr 2 <;> ring
    rw [hf0, hf_neg1, hpos, hneg]
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun ρ : ℝ ↦ (1 - Real.exp (-x ^ 2 / ρ)) +
      (Real.exp (-1 / ρ) - Real.exp (-(1 - x) ^ 2 / ρ))) (𝓝[>] 0) (𝓝 1) := by
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx.2)
    simpa using (tendsto_const_nhds.sub (hexp_zero hx2)).add
      ((hexp_zero one_pos).sub (hexp_zero h1x2))
  have htail : Tendsto (fun ρ : ℝ ↦
      ∑' k : ℕ, (Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) - Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ)) +
      ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) - Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ)))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlin_zero
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [Real.norm_eq_abs]
    have hs_exp : Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) :=
      summable_exp_neg_succ_sq_div hρ
    have hbd1 : ∀ k : ℕ, 0 ≤ Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ) := fun k ↦ by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [sub_nonneg, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1 + x) ^ 2 := by nlinarith [hx.1]
      exact div_le_div_of_nonneg_right hsq hρ.le
    have hbd1_le : ∀ k : ℕ, Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ) ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := fun k ↦ by
      linarith [Real.exp_pos (-((k : ℝ) + 1 + x) ^ 2 / ρ)]
    have hs1 : Summable fun k : ℕ ↦
        Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) - Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ) :=
      Summable.of_nonneg_of_le hbd1 hbd1_le hs_exp
    have hbd2 : ∀ k : ℕ, 0 ≤ Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) := fun k ↦ by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [sub_nonneg, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hsq : ((k : ℝ) + 2 - x) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [hx.1, hx.2]
      exact div_le_div_of_nonneg_right hsq hρ.le
    have hbd2_le : ∀ k : ℕ, Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := fun k ↦ by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hexp2 : Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ) ≤
          Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2 - x) ^ 2 := by nlinarith [hx.1, hx.2]
        exact div_le_div_of_nonneg_right hsq hρ.le
      linarith [Real.exp_pos (-((k : ℝ) + 2) ^ 2 / ρ)]
    have hs2 : Summable fun k : ℕ ↦
        Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) - Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ) :=
      (Summable.of_nonneg_of_le hbd2 hbd2_le hs_exp).neg.congr fun k ↦ by ring
    have ht1 : |∑' k : ℕ, (Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ))| ≤ π ^ 2 * ρ / 6 := by
      rw [abs_of_nonneg (tsum_nonneg hbd1)]
      exact (hs1.tsum_le_tsum hbd1_le hs_exp).trans (tsum_exp_neg_succ_sq_div_le hρ)
    have ht2 : |∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) -
        Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ))| ≤ π ^ 2 * ρ / 6 := by
      have hneg_eq : -(∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) -
          Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ))) =
          ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ) -
            Real.exp (-((k : ℝ) + 2) ^ 2 / ρ)) := by
        rw [← tsum_neg]; exact tsum_congr fun k ↦ by ring
      have hsum2_nn : 0 ≤ ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ) -
          Real.exp (-((k : ℝ) + 2) ^ 2 / ρ)) := tsum_nonneg hbd2
      have hle0 : ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) -
          Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ)) ≤ 0 := by linarith [hsum2_nn, hneg_eq]
      rw [abs_of_nonpos hle0, hneg_eq]
      exact ((Summable.of_nonneg_of_le hbd2 hbd2_le hs_exp).tsum_le_tsum hbd2_le hs_exp).trans
        (tsum_exp_neg_succ_sq_div_le hρ)
    calc |∑' k : ℕ, (Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) - Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ)) +
          ∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) - Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ))|
        ≤ |∑' k : ℕ, (Real.exp (-((k : ℝ) + 1) ^ 2 / ρ) -
              Real.exp (-((k : ℝ) + 1 + x) ^ 2 / ρ))| +
            |∑' k : ℕ, (Real.exp (-((k : ℝ) + 2) ^ 2 / ρ) -
              Real.exp (-((k : ℝ) + 2 - x) ^ 2 / ρ))| := abs_add_le _ _
      _ ≤ π ^ 2 * ρ / 6 + π ^ 2 * ρ / 6 := add_le_add ht1 ht2
      _ = π ^ 2 * ρ / 3 := by ring
  simpa using h1.add htail

/-- Short-time diagonal limit `\sqrt{4\pi\rho}\,|\tilde{\rho}(x, x)| \to 1` as `\rho \to 0⁺`
(`\label{eq:color}`, L321). -/
theorem tendsto_sqrt_mul_rhoTilde_self {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ρ ↦ Real.sqrt (4 * π * ρ) * |rhoTilde ρ x x|) (𝓝[>] 0) (𝓝 1) := by
  have heq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Real.sqrt (4 * π * ρ) * |rhoTilde ρ x x| = |Real.sqrt (4 * π * ρ) * rhoTilde ρ x x| := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [tendsto_congr' heq]
  simpa using (tendsto_sqrt_mul_rhoTilde_self_raw hx).abs

/-- Short-time diagonal limit `\sqrt{8\pi\rho}\,|\mathcal{K}(x, x)| \to 1` as `\rho \to 0⁺`
(`\label{eq:color}`, L321). -/
theorem tendsto_sqrt_mul_kKernel_self {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ρ ↦ Real.sqrt (8 * π * ρ) * |kKernel ρ x x|) (𝓝[>] 0) (𝓝 1) := by
  have ht2 : Tendsto (fun ρ : ℝ ↦ 2 * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Continuous fun ρ : ℝ ↦ 2 * ρ := by fun_prop
      simpa using ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      change 0 < 2 * ρ; positivity
  have hcomp := (tendsto_sqrt_mul_rhoTilde_self hx).comp ht2
  have heq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Real.sqrt (8 * π * ρ) * |kKernel ρ x x| =
        Real.sqrt (4 * π * (2 * ρ)) * |rhoTilde (2 * ρ) x x| := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [kKernel_eq_rhoTilde_two_mul hρ x x, show 4 * π * (2 * ρ) = 8 * π * ρ by ring]
  exact (tendsto_congr' heq).mpr hcomp

end

end Papers.arxiv_2510_01950
