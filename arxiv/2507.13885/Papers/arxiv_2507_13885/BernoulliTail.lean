module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bernoulli-Hoeffding Tail Bounds

Elementary moment-generating-function and exponential tail bounds for `R` independent
Bernoulli(`p`) trials over `Fin R → Bool`, supporting majority amplification in
`Papers.arxiv_2507_13885.ThresholdCounting`.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.BitString

/-- Product Bernoulli(`p`) probability mass of a bitstring `v : Fin R → Bool`. -/
@[expose] def bernoulliWeight (p : ℝ) {R : ℕ} (v : Fin R → Bool) : ℝ :=
  ∏ i : Fin R, if v i then p else 1 - p

/-- Product formula for `bernoulliWeight`. -/
theorem bernoulliWeight_eq_prod (p : ℝ) {R : ℕ} (v : Fin R → Bool) :
    bernoulliWeight p v = ∏ i : Fin R, if v i then p else 1 - p := rfl

theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℕ} (v : Fin R → Bool) :
    0 ≤ bernoulliWeight p v :=
  prod_nonneg fun i _ => by cases v i <;> simp <;> linarith

/-- The Bernoulli weights sum to `1` over all bitstrings `Fin R → Bool`. -/
theorem sum_bernoulliWeight (p : ℝ) (R : ℕ) :
    ∑ v : Fin R → Bool, bernoulliWeight p v = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b then p else 1 - p)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  simp

/-- Moment generating function of Hamming weight under i.i.d. Bernoulli(`p`) trials:
`∑ v, bernoulliWeight p v * exp (t * weight v) = (p * exp t + (1 - p)) ^ R`. -/
theorem sum_bernoulliWeight_mul_exp (p t : ℝ) (R : ℕ) :
    ∑ v : Fin R → Bool, bernoulliWeight p v * Real.exp (t * (weight v : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ R := by
  have hexp (v : Fin R → Bool) :
      Real.exp (t * (weight v : ℝ)) = ∏ i : Fin R, if v i then Real.exp t else 1 := by
    have hw : (weight v : ℝ) = ∑ i : Fin R, if v i then (1 : ℝ) else 0 := by
      simp only [weight, sum_boole]
    rw [hw, mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    cases v i <;> simp
  simp only [bernoulliWeight, hexp, ← prod_mul_distrib]
  have hterm :
      (fun (v : Fin R → Bool) =>
        ∏ i : Fin R, (if v i then p else 1 - p) * (if v i then Real.exp t else 1)) =
      (fun (v : Fin R → Bool) =>
        ∏ i : Fin R, if v i then p * Real.exp t else 1 - p) := by
    funext v
    refine prod_congr rfl fun i _ => ?_
    cases v i <;> simp
  rw [hterm, ← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) =>
    if b then p * Real.exp t else 1 - p)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, prod_const, card_univ,
    Fintype.card_fin]

/-- Upper Bernoulli-Hoeffding tail bound: for `0 ≤ p < τ ≤ 1`,
`Pr[weight v ≥ τ * R] ≤ exp (-R * (τ - p)^2 / 4)`. -/
theorem bernoulliTail_upper_le {p τ : ℝ} (hp0 : 0 ≤ p) (hpt : p < τ) (hτ1 : τ ≤ 1) (R : ℕ) :
    ∑ v ∈ (univ : Finset (Fin R → Bool)).filter (fun v => τ * R ≤ (weight v : ℝ)),
        bernoulliWeight p v ≤
      Real.exp (-(R : ℝ) * (τ - p) ^ 2 / 4) := by
  have hp1 : p ≤ 1 := hpt.le.trans hτ1
  set t := (τ - p) / 2 with ht_def
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hexp_t : Real.exp t ≤ 1 + t + t ^ 2 := by
    have h := Real.exp_neg_le_one_sub_add_sq (y := -t) (by linarith)
    simpa only [neg_neg, sub_neg_eq_add, neg_sq] using h
  have hbase : Real.exp (-t * τ) * (p * Real.exp t + (1 - p)) ≤
      Real.exp (-((τ - p) ^ 2 / 4)) := by
    have h1 : p * Real.exp t + (1 - p) ≤ 1 + p * (t + t ^ 2) := by
      nlinarith [hexp_t]
    have h2 : 1 + p * (t + t ^ 2) ≤ Real.exp (p * (t + t ^ 2)) := by
      linarith [Real.add_one_le_exp (p * (t + t ^ 2))]
    have h3 : p * (t + t ^ 2) - t * τ ≤ -((τ - p) ^ 2 / 4) := by
      have hpt2 : p * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      rw [ht_def]
      nlinarith
    calc Real.exp (-t * τ) * (p * Real.exp t + (1 - p))
        ≤ Real.exp (-t * τ) * Real.exp (p * (t + t ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
      _ = Real.exp (p * (t + t ^ 2) - t * τ) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-((τ - p) ^ 2 / 4)) := Real.exp_le_exp.mpr h3
  have hmarkov :
      ∑ v ∈ (univ : Finset (Fin R → Bool)).filter (fun v => τ * R ≤ (weight v : ℝ)),
          bernoulliWeight p v ≤
        Real.exp (-t * τ * R) *
          ∑ v : Fin R → Bool, bernoulliWeight p v * Real.exp (t * (weight v : ℝ)) := by
    rw [mul_sum]
    calc ∑ v ∈ univ.filter (fun v => τ * R ≤ (weight v : ℝ)), bernoulliWeight p v
        ≤ ∑ v ∈ univ.filter (fun v => τ * R ≤ (weight v : ℝ)),
            Real.exp (-t * τ * R) * (bernoulliWeight p v * Real.exp (t * (weight v : ℝ))) := by
          refine sum_le_sum fun v hv => ?_
          have hwt : τ * R ≤ (weight v : ℝ) := (mem_filter.mp hv).2
          have hmul : 1 ≤ Real.exp (-t * τ * R) * Real.exp (t * (weight v : ℝ)) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith
          have hw0 : 0 ≤ bernoulliWeight p v := bernoulliWeight_nonneg hp0 hp1 v
          nlinarith
      _ ≤ ∑ v : Fin R → Bool,
            Real.exp (-t * τ * R) * (bernoulliWeight p v * Real.exp (t * (weight v : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
            mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (bernoulliWeight_nonneg hp0 hp1 v) (Real.exp_pos _).le)
  calc ∑ v ∈ univ.filter (fun v => τ * R ≤ (weight v : ℝ)), bernoulliWeight p v
      ≤ Real.exp (-t * τ * R) * (p * Real.exp t + (1 - p)) ^ R := by
        rwa [sum_bernoulliWeight_mul_exp] at hmarkov
    _ = (Real.exp (-t * τ) * (p * Real.exp t + (1 - p))) ^ R := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
    _ ≤ (Real.exp (-((τ - p) ^ 2 / 4))) ^ R := by
        refine pow_le_pow_left₀ ?_ hbase R
        exact mul_nonneg (Real.exp_pos _).le (by nlinarith [Real.exp_pos t])
    _ = Real.exp (-(R : ℝ) * (τ - p) ^ 2 / 4) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- Lower Bernoulli-Hoeffding tail bound: for `0 ≤ τ < p ≤ 1`,
`Pr[weight v ≤ τ * R] ≤ exp (-R * (p - τ)^2 / 4)`. -/
theorem bernoulliTail_lower_le {p τ : ℝ} (hτ0 : 0 ≤ τ) (hτp : τ < p) (hp1 : p ≤ 1) (R : ℕ) :
    ∑ v ∈ (univ : Finset (Fin R → Bool)).filter (fun v => (weight v : ℝ) ≤ τ * R),
        bernoulliWeight p v ≤
      Real.exp (-(R : ℝ) * (p - τ) ^ 2 / 4) := by
  let flip : (Fin R → Bool) ≃ (Fin R → Bool) :=
    { toFun := fun v i => !(v i)
      invFun := fun v i => !(v i)
      left_inv := fun v => funext fun i => Bool.not_not (v i)
      right_inv := fun v => funext fun i => Bool.not_not (v i) }
  have hweight_flip (v : Fin R → Bool) : (weight (flip v) : ℝ) = (R : ℝ) - (weight v : ℝ) := by
    have hsum : weight (flip v) + weight v = R := by
      have h1 : weight (flip v) = #{i : Fin R | v i = false} := by
        simp [weight, flip]
      rw [h1]
      have h2 := card_filter_eq_false_eq_card_sub_weight v
      have hle := weight_le_length v
      simp only [Fintype.card_fin] at h2
      omega
    have hcast : (weight (flip v) : ℝ) + (weight v : ℝ) = R := by exact_mod_cast hsum
    linarith
  have hber_flip (v : Fin R → Bool) : bernoulliWeight p v = bernoulliWeight (1 - p) (flip v) := by
    unfold bernoulliWeight
    refine prod_congr rfl fun i _ => ?_
    cases h : v i <;> simp [flip, h]
  have hsum_eq :
      ∑ v ∈ (univ : Finset (Fin R → Bool)).filter (fun v => (weight v : ℝ) ≤ τ * R),
          bernoulliWeight p v =
      ∑ w ∈ (univ : Finset (Fin R → Bool)).filter (fun w => (1 - τ) * R ≤ (weight w : ℝ)),
          bernoulliWeight (1 - p) w := by
    refine sum_bij (fun v _ => flip v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [hweight_flip]
      linarith
    · intro a _ b _ hab
      exact flip.injective hab
    · intro w hw
      refine ⟨flip w, ?_, flip.apply_symm_apply w⟩
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have hfw := hweight_flip w
      have hff : flip (flip w) = w := flip.apply_symm_apply w
      have hwf := hweight_flip (flip w)
      rw [hff] at hwf
      linarith
    · intro v _
      exact hber_flip v
  rw [hsum_eq]
  have h := bernoulliTail_upper_le (p := 1 - p) (τ := 1 - τ) (by linarith) (by linarith)
    (by linarith) R
  simpa only [sub_sub_sub_cancel_left] using h

end Papers.arxiv_2507_13885
