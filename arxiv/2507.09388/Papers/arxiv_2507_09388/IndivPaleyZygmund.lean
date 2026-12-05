module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.IndivParametricUpper

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Literal-Regularization Refutation for Individual-DP Perturbed MLE

Proves the Paley--Zygmund lower bound on the sum of i.i.d. Laplace coordinates, the
literal-regularization refutation `not_thm_idp_linf_literal_gamma` of literal Theorem 3.1
(`thm:idp-linf`) at `γ = 8 * L * κ₂ / ε` under all standing and local hypotheses, and the joint
standing-hypothesis non-vacuity witness `nonvacuity_logisticLink`. The repaired Theorem 3.1 and
its downstream recovery corollaries live in `Papers.arxiv_2507_09388.IndivParametricUpper`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

private lemma le_of_sq_le_sq_nn {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma log_gt_one_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn3)
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma iIndepFun_pi_id {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun (fun (i : Fin n) (w : Fin n → ℝ) ↦ w i)
      (laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) := by
  have _ : IsProbabilityMeasure (laplaceMeasure (0 : ℝ) lam) :=
    isProbabilityMeasure_laplaceMeasure hlam 0
  rw [laplacePiMeasure_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma measurePreserving_eval_laplacePi {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    MeasurePreserving (Function.eval i : (Fin n → ℝ) → ℝ)
      (laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) (laplaceMeasure (0 : ℝ) lam) := by
  have _ : IsProbabilityMeasure (laplaceMeasure (0 : ℝ) lam) :=
    isProbabilityMeasure_laplaceMeasure hlam 0
  rw [laplacePiMeasure_def]
  exact measurePreserving_eval (fun _ : Fin n ↦ laplaceMeasure (0 : ℝ) lam) i

private lemma integral_coord_laplacePi {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    ∫ w : Fin n → ℝ, w i ∂(laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) = 0 := by
  have hmp := (measurePreserving_eval_laplacePi hlam i).map_eq
  have h_eq : (∫ y : ℝ, y ∂(laplaceMeasure (0 : ℝ) lam)) =
      ∫ w : Fin n → ℝ, w i ∂(laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) := by
    conv_lhs => rw [← hmp]
    exact integral_map (measurable_pi_apply i).aemeasurable
      (hmp ▸ measurable_id.aestronglyMeasurable)
  exact h_eq.symm.trans (integral_id_laplaceMeasure hlam 0)

private lemma integral_coord_sq_laplacePi {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    ∫ w : Fin n → ℝ, w i ^ 2 ∂(laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) =
      2 * lam ^ 2 := by
  simpa using integral_sq_sub_laplacePiMeasure hlam (fun _ : Fin n ↦ (0 : ℝ)) i

private lemma integral_coord_pow_four_laplacePi {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    ∫ w : Fin n → ℝ, w i ^ 4 ∂(laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) =
      24 * lam ^ 4 := by
  have hmp := (measurePreserving_eval_laplacePi hlam i).map_eq
  have hint : Integrable (fun y : ℝ ↦ y ^ 4) (laplaceMeasure (0 : ℝ) lam) := by
    have habs : Integrable (fun x : ℝ ↦ |x - 0| ^ 4) (laplaceMeasure (0 : ℝ) lam) :=
      integrable_pow_abs_sub_laplaceMeasure 0 4
    refine Integrable.mono' habs (measurable_id.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, sub_zero]
  have h_eq : (∫ y : ℝ, y ^ 4 ∂(laplaceMeasure (0 : ℝ) lam)) =
      ∫ w : Fin n → ℝ, w i ^ 4 ∂(laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) := by
    conv_lhs => rw [← hmp]
    exact integral_map (measurable_pi_apply i).aemeasurable
      (hmp ▸ (measurable_id.pow_const 4).aestronglyMeasurable)
  have h4 := integral_pow_abs_sub_laplaceMeasure hlam 0 4
  have hpow : ∀ y : ℝ, |y - 0| ^ 4 = y ^ 4 := fun y ↦ by
    rw [sub_zero, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hpow] at h4
  exact h_eq.symm.trans h4

private lemma integral_quad_distinct_pair_eq_zero {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (p q : Pair n) (hpq : p ≠ q) :
    ∫ w : Fin n → ℝ, (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2)
      ∂(laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) = 0 := by
  let P := laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam
  have hp_lt : p.1.1 < p.1.2 := p.2
  have hq_lt : q.1.1 < q.1.2 := q.2
  have huniq : ∃ v : Fin n,
      (v = p.1.1 ∧ v ≠ p.1.2 ∧ v ≠ q.1.1 ∧ v ≠ q.1.2) ∨
      (v = p.1.2 ∧ v ≠ p.1.1 ∧ v ≠ q.1.1 ∧ v ≠ q.1.2) ∨
      (v = q.1.1 ∧ v ≠ p.1.1 ∧ v ≠ p.1.2 ∧ v ≠ q.1.2) ∨
      (v = q.1.2 ∧ v ≠ p.1.1 ∧ v ≠ p.1.2 ∧ v ≠ q.1.1) := by
    by_cases h1 : p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2
    · exact ⟨p.1.1, Or.inl ⟨rfl, hp_lt.ne, h1.1, h1.2⟩⟩
    · by_cases h2 : p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2
      · exact ⟨p.1.2, Or.inr (Or.inl ⟨rfl, hp_lt.ne', h2.1, h2.2⟩)⟩
      · exfalso
        have hp1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 := not_and_or.mp h1 |>.imp not_not.mp not_not.mp
        have hp2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 := not_and_or.mp h2 |>.imp not_not.mp not_not.mp
        apply hpq; ext : 1
        rcases hp1 with h11 | h12 <;> rcases hp2 with h21 | h22
        · exact False.elim (hp_lt.ne (h11.trans h21.symm))
        · exact Prod.ext h11 h22
        · exact False.elim (lt_asymm hp_lt (h21 ▸ h12 ▸ hq_lt))
        · exact False.elim (hp_lt.ne (h12.trans h22.symm))
  have indep_one_of_three : ∀ (v a b c : Fin n), v ≠ a → v ≠ b → v ≠ c →
      ∫ w : Fin n → ℝ, w v * (w a * (w b * w c)) ∂P = 0 := by
    intro v a b c hva hvb hvc
    have hi := iIndepFun_pi_id (n := n) hlam
    have hdisj : Disjoint ({v} : Finset (Fin n)) {a, b, c} :=
      Finset.disjoint_singleton_left.mpr (by simp [hva, hvb, hvc])
    have hsub := hi.indepFun_finset ({v} : Finset (Fin n)) {a, b, c} hdisj
      fun i ↦ measurable_pi_apply i
    have h_eq1 : (fun w : Fin n → ℝ ↦ w v) =
        (fun g : ({v} : Finset (Fin n)) → ℝ ↦ g ⟨v, Finset.mem_singleton_self v⟩) ∘
          fun w j ↦ w j.1 := rfl
    have h_eq2 : (fun w : Fin n → ℝ ↦ w a * (w b * w c)) =
        (fun g : ({a, b, c} : Finset (Fin n)) → ℝ ↦
          g ⟨a, by simp⟩ * (g ⟨b, by simp⟩ * g ⟨c, by simp⟩)) ∘
          fun w j ↦ w j.1 := rfl
    have hind : IndepFun (fun w : Fin n → ℝ ↦ w v) (fun w : Fin n → ℝ ↦ w a * (w b * w c)) P := by
      rw [h_eq1, h_eq2]
      exact hsub.comp (measurable_pi_apply _)
        ((measurable_pi_apply _).mul ((measurable_pi_apply _).mul (measurable_pi_apply _)))
    have hm1 : AEStronglyMeasurable (fun w : Fin n → ℝ ↦ w v) P :=
      (measurable_pi_apply v).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun w : Fin n → ℝ ↦ w a * (w b * w c)) P :=
      ((measurable_pi_apply a).mul
        ((measurable_pi_apply b).mul (measurable_pi_apply c))).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2, integral_coord_laplacePi hlam v, zero_mul]
  rcases huniq with ⟨v, ⟨hv, h1, h2, h3⟩ | ⟨hv, h1, h2, h3⟩ |
      ⟨hv, h1, h2, h3⟩ | ⟨hv, h1, h2, h3⟩⟩
  · have hrew : (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2)) =
        fun w ↦ w v * (w p.1.2 * (w q.1.1 * w q.1.2)) := by ext w; rw [hv]; ring
    rw [hrew]
    exact indep_one_of_three v p.1.2 q.1.1 q.1.2 h1 h2 h3
  · have hrew : (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2)) =
        fun w ↦ w v * (w p.1.1 * (w q.1.1 * w q.1.2)) := by ext w; rw [hv]; ring
    rw [hrew]
    exact indep_one_of_three v p.1.1 q.1.1 q.1.2 h1 h2 h3
  · have hrew : (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2)) =
        fun w ↦ w v * (w p.1.1 * (w p.1.2 * w q.1.2)) := by ext w; rw [hv]; ring
    rw [hrew]
    exact indep_one_of_three v p.1.1 p.1.2 q.1.2 h1 h2 h3
  · have hrew : (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2)) =
        fun w ↦ w v * (w p.1.1 * (w p.1.2 * w q.1.1)) := by ext w; rw [hv]; ring
    rw [hrew]
    exact indep_one_of_three v p.1.1 p.1.2 q.1.1 h1 h2 h3

private lemma integrable_coord_pow_laplacePi {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (i : Fin n)
    (k : ℕ) :
    Integrable (fun w : Fin n → ℝ ↦ w i ^ k)
      (laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) := by
  have _ : IsProbabilityMeasure (laplaceMeasure (0 : ℝ) lam) :=
    isProbabilityMeasure_laplaceMeasure hlam 0
  let μ : Fin n → Measure ℝ := fun _ ↦ laplaceMeasure (0 : ℝ) lam
  have hp_pres : MeasurePreserving (Function.eval i : (Fin n → ℝ) → ℝ)
      (laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) (laplaceMeasure (0 : ℝ) lam) := by
    rw [laplacePiMeasure_def]; exact measurePreserving_eval μ i
  have hintk : Integrable (fun x : ℝ ↦ x ^ k) (laplaceMeasure (0 : ℝ) lam) := by
    have habs : Integrable (fun x : ℝ ↦ |x - 0| ^ k) (laplaceMeasure (0 : ℝ) lam) :=
      integrable_pow_abs_sub_laplaceMeasure 0 k
    refine Integrable.mono' habs (measurable_id.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, sub_zero]
  exact hp_pres.integrable_comp (measurable_id.pow_const k).aestronglyMeasurable |>.mpr hintk

private lemma integrable_pair_prod_laplacePi {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (p q : Pair n) :
    Integrable (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2))
      (laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam) := by
  let P := laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam
  have hmeas : AEStronglyMeasurable
      (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2)) P :=
    (((measurable_pi_apply p.1.1).mul (measurable_pi_apply p.1.2)).mul
      ((measurable_pi_apply q.1.1).mul (measurable_pi_apply q.1.2))).aestronglyMeasurable
  have hdom : Integrable (fun w : Fin n → ℝ ↦
      w p.1.1 ^ 4 + w p.1.2 ^ 4 + w q.1.1 ^ 4 + w q.1.2 ^ 4) P :=
    (((integrable_coord_pow_laplacePi hlam p.1.1 4).add
      (integrable_coord_pow_laplacePi hlam p.1.2 4)).add
      (integrable_coord_pow_laplacePi hlam q.1.1 4)).add
      (integrable_coord_pow_laplacePi hlam q.1.2 4)
  refine Integrable.mono' hdom hmeas (ae_of_all _ fun w ↦ ?_)
  have h4 : ∀ a b c d : ℝ, |a * b * (c * d)| ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := fun a b c d ↦ by
    have h1 : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have h2 : c ^ 2 * d ^ 2 ≤ (c ^ 4 + d ^ 4) / 2 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
    have h3 : |a * b * (c * d)| = |a * b| * |c * d| := by rw [abs_mul]
    have h4' : |a * b| * |c * d| ≤ ((a * b) ^ 2 + (c * d) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a * b| - |c * d|), sq_abs (a * b), sq_abs (c * d)]
    have h5 : (a * b) ^ 2 + (c * d) ^ 2 = a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 := by ring
    linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      show (a ^ 4 + b ^ 4) / 2 + (c ^ 4 + d ^ 4) / 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 by
        linarith [pow_two_nonneg (a ^ 2), pow_two_nonneg (b ^ 2),
          pow_two_nonneg (c ^ 2), pow_two_nonneg (d ^ 2)]]
  rw [Real.norm_eq_abs]
  exact h4 (w p.1.1) (w p.1.2) (w q.1.1) (w q.1.2)

/-- Paley--Zygmund lower bound for the coordinate sum of i.i.d. `Laplace(0, lam)` variables:
for any `n ≥ 1` and `lam > 0`, `P(|∑ i, w i| ≥ √n * lam) ≥ 1 / 64`. -/
theorem laplacePiMeasure_abs_sum_ge_prob {n : ℕ} (_hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    (1 / 64 : ℝ) ≤ (laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam).real
      { w : Fin n → ℝ | Real.sqrt n * lam ≤ |∑ i : Fin n, w i| } := by
  have _ : IsProbabilityMeasure (laplaceMeasure (0 : ℝ) lam) :=
    isProbabilityMeasure_laplaceMeasure hlam 0
  let P := laplacePiMeasure (fun _ : Fin n ↦ (0 : ℝ)) lam
  have _ : IsProbabilityMeasure P := by
    dsimp only [P]; rw [laplacePiMeasure_def]; infer_instance
  let S : (Fin n → ℝ) → ℝ := fun w ↦ ∑ i : Fin n, w i
  let Z : (Fin n → ℝ) → ℝ := fun w ↦ S w ^ 2
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hZ_meas : Measurable Z := hS_meas.pow_const 2
  have hZ_nn : 0 ≤ᵐ[P] Z := ae_of_all _ fun w ↦ sq_nonneg (S w)
  have hS_int4 : Integrable (fun w ↦ ‖S w‖ ^ (4 : ℝ)) P := by
    have hdom : Integrable (fun w : Fin n → ℝ ↦ (n : ℝ) ^ 3 * ∑ i : Fin n, w i ^ 4) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_coord_pow_laplacePi hlam i 4).const_mul ((n : ℝ) ^ 3)
    refine Integrable.mono' hdom
      (hS_meas.norm.pow_const (4 : ℝ)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, abs_pow, abs_abs]
    have hcs1 : (∑ i : Fin n, |w i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, w i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun i ↦ |w i|)
      simpa [sq_abs] using h
    have hcs2 : (∑ i : Fin n, w i ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, w i ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun i ↦ w i ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      refine h.trans_eq ?_
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : |∑ i : Fin n, w i| ^ 4 ≤ (∑ i : Fin n, |w i|) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4
    have h2 : (∑ i : Fin n, |w i|) ^ 4 ≤ (n : ℝ) ^ 2 * (∑ i : Fin n, w i ^ 2) ^ 2 := by
      calc (∑ i : Fin n, |w i|) ^ 4
          = ((∑ i : Fin n, |w i|) ^ 2) ^ 2 := by ring
        _ ≤ ((n : ℝ) * ∑ i : Fin n, w i ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (n : ℝ) ^ 2 * (∑ i : Fin n, w i ^ 2) ^ 2 := by ring
    have h3 : (n : ℝ) ^ 2 * (∑ i : Fin n, w i ^ 2) ^ 2 ≤
        (n : ℝ) ^ 3 * ∑ i : Fin n, w i ^ 4 := by
      calc (n : ℝ) ^ 2 * (∑ i : Fin n, w i ^ 2) ^ 2
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) * ∑ i : Fin n, w i ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (n : ℝ) ^ 3 * ∑ i : Fin n, w i ^ 4 := by ring
    exact h1.trans (h2.trans h3)
  have hS_pow4_int : Integrable (fun w ↦ S w ^ 4) P := by
    refine hS_int4.congr (ae_of_all _ fun w ↦ ?_)
    simp only [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  have hZ_int2 : Integrable (fun w ↦ Z w ^ 2) P := by
    refine hS_pow4_int.congr (ae_of_all _ fun w ↦ ?_)
    simp only [Z]; ring
  have hZ_memLp : MemLp Z 2 P :=
    (memLp_two_iff_integrable_sq hZ_meas.aestronglyMeasurable).mpr hZ_int2
  have hZ_expand (w : Fin n → ℝ) :
      Z w = (∑ i : Fin n, w i ^ 2) + 2 * ∑ p : Pair n, w p.1.1 * w p.1.2 := by
    have hsq : (∑ i : Fin n, w i) ^ 2 =
        (∑ i : Fin n, w i ^ 2) + 2 * ∑ p : Pair n, w p.1.1 * w p.1.2 := by
      have h_all : (∑ i : Fin n, w i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, w i * w j := by
        rw [sq, Finset.sum_mul_sum]
      have h_split : (∑ i : Fin n, ∑ j : Fin n, w i * w j) =
          (∑ i : Fin n, w i ^ 2) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq, add_comm]
      have h_off : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j) =
          2 * ∑ p : Pair n, w p.1.1 * w p.1.2 := by
        have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j) =
            (∑ p : Pair n, w p.1.1 * w p.1.2) + ∑ p : Pair n, w p.1.2 * w p.1.1 := by
          have h_ind : ∀ i j : Fin n, (if i ≠ j then w i * w j else 0) =
              (if i < j then w i * w j else 0) + (if j < i then w i * w j else 0) := fun i j ↦ by
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [hlt, hlt.ne, hlt.not_gt]
            · simp
            · simp [hgt, hgt.ne', hgt.not_gt]
          have hL : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j) =
              ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then w i * w j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp [Finset.mem_erase, ne_comm]) fun _ _ ↦ rfl
          have hR1 : (∑ p : Pair n, w p.1.1 * w p.1.2) =
              ∑ i : Fin n, ∑ j : Fin n, if i < j then w i * w j else 0 := by
            have hsub : (∑ p : Pair n, w p.1.1 * w p.1.2) =
                ∑ p : Fin n × Fin n, if p.1 < p.2 then w p.1 * w p.2 else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun p _ ↦ p.1)
                (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
                (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
                (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [hsub]
            exact Fintype.sum_prod_type _
          have hR2 : (∑ p : Pair n, w p.1.2 * w p.1.1) =
              ∑ i : Fin n, ∑ j : Fin n, if j < i then w i * w j else 0 := by
            have hsub : (∑ p : Pair n, w p.1.2 * w p.1.1) =
                ∑ p : Fin n × Fin n, if p.1 < p.2 then w p.2 * w p.1 else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun p _ ↦ p.1)
                (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
                (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
                (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [hsub, Fintype.sum_prod_type, Finset.sum_comm]
          rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ h_ind i j
        have h2 : (∑ p : Pair n, w p.1.2 * w p.1.1) = ∑ p : Pair n, w p.1.1 * w p.1.2 :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        linarith
      linarith
    exact hsq
  have h_pair_int (p : Pair n) :
      Integrable (fun w : Fin n → ℝ ↦ w p.1.1 * w p.1.2) P := by
    have h1 := integrable_coord_pow_laplacePi (n := n) hlam p.1.1 2
    have h2 := integrable_coord_pow_laplacePi (n := n) hlam p.1.2 2
    refine Integrable.mono' (h1.add h2)
      ((measurable_pi_apply p.1.1).mul (measurable_pi_apply p.1.2)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|w p.1.1| - |w p.1.2|), abs_mul (w p.1.1) (w p.1.2),
      sq_abs (w p.1.1), sq_abs (w p.1.2)]
  have h_pair_zero (p : Pair n) :
      ∫ w : Fin n → ℝ, w p.1.1 * w p.1.2 ∂P = 0 := by
    have hind : IndepFun (fun w : Fin n → ℝ ↦ w p.1.1) (fun w : Fin n → ℝ ↦ w p.1.2) P :=
      (iIndepFun_pi_id (n := n) hlam).indepFun p.2.ne
    rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply p.1.1).aestronglyMeasurable
      (measurable_pi_apply p.1.2).aestronglyMeasurable, integral_coord_laplacePi hlam p.1.1,
      zero_mul]
  have hEZ : ∫ w : Fin n → ℝ, Z w ∂P = 2 * (n : ℝ) * lam ^ 2 := by
    have h1 : Integrable (fun w : Fin n → ℝ ↦ ∑ i : Fin n, w i ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_pow_laplacePi hlam i 2
    have h2 : Integrable (fun w : Fin n → ℝ ↦ 2 * ∑ p : Pair n, w p.1.1 * w p.1.2) P :=
      (integrable_finsetSum Finset.univ fun p _ ↦ h_pair_int p).const_mul 2
    simp_rw [hZ_expand]
    rw [integral_add h1 h2, integral_finsetSum Finset.univ fun i _ ↦
        integrable_coord_pow_laplacePi hlam i 2,
      integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ h_pair_int p]
    simp_rw [integral_coord_sq_laplacePi hlam, h_pair_zero, Finset.sum_const_zero, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hEZ_pos : 0 < ∫ w : Fin n → ℝ, Z w ∂P := by
    rw [hEZ]
    have hn_pos : (0 : ℝ) < n := by positivity
    positivity
  have hEZ2 : ∫ w : Fin n → ℝ, Z w ^ 2 ∂P ≤ 64 * (n : ℝ) ^ 2 * lam ^ 4 := by
    have hpt (w : Fin n → ℝ) :
        Z w ^ 2 ≤ 2 * (∑ i : Fin n, w i ^ 2) ^ 2 +
          8 * (∑ p : Pair n, w p.1.1 * w p.1.2) ^ 2 := by
      rw [hZ_expand w]
      nlinarith [sq_nonneg ((∑ i : Fin n, w i ^ 2) - 2 * ∑ p : Pair n, w p.1.1 * w p.1.2)]
    have hdiag_pt (w : Fin n → ℝ) :
        (∑ i : Fin n, w i ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, w i ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun i ↦ w i ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      refine hcs.trans_eq ?_
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_diag : Integrable (fun w : Fin n → ℝ ↦ (∑ i : Fin n, w i ^ 2) ^ 2) P := by
      refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_coord_pow_laplacePi hlam i 4).const_mul (n : ℝ))
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i).pow_const 2).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdiag_pt w
    have hint_off : Integrable (fun w : Fin n → ℝ ↦ (∑ p : Pair n, w p.1.1 * w p.1.2) ^ 2) P := by
      have hrew : (fun w : Fin n → ℝ ↦ (∑ p : Pair n, w p.1.1 * w p.1.2) ^ 2) =
          fun w ↦ ∑ p : Pair n, ∑ q : Pair n, (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2) := by
        ext w; rw [sq, Finset.sum_mul_sum]
      rw [hrew]
      exact integrable_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ integrable_pair_prod_laplacePi hlam p q
    have hE_diag : ∫ w : Fin n → ℝ, (∑ i : Fin n, w i ^ 2) ^ 2 ∂P ≤
        24 * (n : ℝ) ^ 2 * lam ^ 4 := by
      refine (integral_mono hint_diag ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_coord_pow_laplacePi hlam i 4).const_mul (n : ℝ)) hdiag_pt).trans ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_coord_pow_laplacePi hlam i 4]
      simp_rw [integral_coord_pow_four_laplacePi hlam, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hE_off : ∫ w : Fin n → ℝ, (∑ p : Pair n, w p.1.1 * w p.1.2) ^ 2 ∂P ≤
        2 * (n : ℝ) ^ 2 * lam ^ 4 := by
      have hrew : (fun w : Fin n → ℝ ↦ (∑ p : Pair n, w p.1.1 * w p.1.2) ^ 2) =
          fun w ↦ ∑ p : Pair n, ∑ q : Pair n, (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2) := by
        ext w; rw [sq, Finset.sum_mul_sum]
      rw [hrew, integral_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ integrable_pair_prod_laplacePi hlam p q]
      have hterm (p : Pair n) :
          (∫ w : Fin n → ℝ, ∑ q : Pair n, (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2) ∂P) =
            4 * lam ^ 4 := by
        rw [integral_finsetSum Finset.univ fun q _ ↦ integrable_pair_prod_laplacePi hlam p q,
          Finset.sum_eq_single p
            (fun q _ hqp ↦ integral_quad_distinct_pair_eq_zero hlam p q hqp.symm)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hrew_sq : (fun w : Fin n → ℝ ↦ (w p.1.1 * w p.1.2) * (w p.1.1 * w p.1.2)) =
            fun w ↦ (w p.1.1 ^ 2) * (w p.1.2 ^ 2) := by ext w; ring
        have hind : IndepFun (fun w : Fin n → ℝ ↦ w p.1.1 ^ 2)
            (fun w : Fin n → ℝ ↦ w p.1.2 ^ 2) P :=
          ((iIndepFun_pi_id (n := n) hlam).indepFun p.2.ne).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [hrew_sq, hind.integral_fun_mul_eq_mul_integral
            ((measurable_pi_apply p.1.1).pow_const 2).aestronglyMeasurable
            ((measurable_pi_apply p.1.2).pow_const 2).aestronglyMeasurable,
          integral_coord_sq_laplacePi hlam p.1.1, integral_coord_sq_laplacePi hlam p.1.2]
        ring
      have hsum_const :
          (∑ p : Pair n,
            ∫ w : Fin n → ℝ, ∑ q : Pair n, (w p.1.1 * w p.1.2) * (w q.1.1 * w q.1.2) ∂P) =
          (Fintype.card (Pair n) : ℝ) * (4 * lam ^ 4) := by
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_const, card_pair_real]
      have hn1 : (n : ℝ) - 1 ≤ n := by linarith
      have hcard_le : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
        gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg n)
      calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * (4 * lam ^ 4)
          ≤ ((n : ℝ) ^ 2 / 2) * (4 * lam ^ 4) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * (n : ℝ) ^ 2 * lam ^ 4 := by ring
    refine (integral_mono hZ_int2 ((hint_diag.const_mul 2).add (hint_off.const_mul 8)) hpt).trans ?_
    change ∫ w : Fin n → ℝ,
        2 * (∑ i : Fin n, w i ^ 2) ^ 2 + 8 * (∑ p : Pair n, w p.1.1 * w p.1.2) ^ 2 ∂P ≤
      64 * (n : ℝ) ^ 2 * lam ^ 4
    rw [integral_add (hint_diag.const_mul 2) (hint_off.const_mul 8), integral_const_mul,
      integral_const_mul]
    linarith only [hE_diag, hE_off]
  have hpz := ProbabilityTheory.paley_zygmund_ge hZ_memLp hZ_nn hEZ_pos (θ := 1 / 2)
    (by norm_num) (by norm_num)
  have hsub : { w : Fin n → ℝ | (1 / 2 : ℝ) * (∫ x, Z x ∂P) ≤ Z w } ⊆
      { w : Fin n → ℝ | Real.sqrt n * lam ≤ |∑ i : Fin n, w i| } := by
    intro w hw
    simp only [Set.mem_ofPred_eq, Z, S] at hw ⊢
    rw [hEZ] at hw
    have hsq : (Real.sqrt n * lam) ^ 2 ≤ (∑ i : Fin n, w i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith only [hw]
    exact le_of_sq_le_sq_nn (by simpa [sq_abs] using hsq) (abs_nonneg _)
  have hratio : (1 / 64 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ 2 * (∫ w, Z w ∂P) ^ 2 / ∫ w, Z w ^ 2 ∂P := by
    rw [hEZ]
    have hnum : (1 - 1 / 2 : ℝ) ^ 2 * (2 * (n : ℝ) * lam ^ 2) ^ 2 =
        (n : ℝ) ^ 2 * lam ^ 4 := by ring
    rw [hnum]
    have hden_pos : 0 < ∫ w, Z w ^ 2 ∂P :=
      ProbabilityTheory.integral_sq_pos_of_integral_pos hZ_memLp hEZ_pos
    rw [le_div_iff₀ hden_pos]
    nlinarith only [hEZ2]
  exact hratio.trans (hpz.trans (measureReal_mono hsub))

/-- The origin `0` belongs to `ParamBall n` for every `n`. -/
theorem zero_mem_paramBall (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ ParamBall n := by
  rw [mem_paramBall_iff]
  refine ⟨fun i ↦ by simp, by simp⟩

/-- Pathwise coordinatewise $\ell_\infty$ lower bound for `indivPerturbedMLE` under the literal
regularization parameter `γ = 8 * L * κ₂ / ε` and noise scale `lam = 8 * L * κ₁ / ε`. -/
theorem indivPerturbedMLE_literal_gamma_lower {n m L : ℕ} (hn : 1 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hL : 1 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (D : IndivDataset n m L) {w : EuclideanSpace ℝ (Fin n)}
    (hw : Real.sqrt n * (8 * (L : ℝ) * κ₁ / ε) ≤ |∑ i : Fin n, w i|) :
    κ₁ / (4 * κ₂ * Real.sqrt n) <
      ‖WithLp.ofLp
        (indivPerturbedMLE F (8 * (L : ℝ) * κ₂ / ε) D w - (0 : EuclideanSpace ℝ (Fin n)))‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_pos : (0 : ℝ) < L := by positivity
  have hγ_pos : 0 < 8 * (L : ℝ) * κ₂ / ε := by positivity [hF.κ₂_pos]
  let θhat := indivPerturbedMLE F (8 * (L : ℝ) * κ₂ / ε) D w
  have hsum : |∑ i : Fin n, θhat i| = |∑ i : Fin n, w i| / (8 * (L : ℝ) * κ₂ / ε) := by
    rw [sum_indivPerturbedMLE_eq hn hF hγ_pos D w, abs_div, abs_neg, abs_of_pos hγ_pos]
  have hsum_le : |∑ i : Fin n, θhat i| ≤ (n : ℝ) * ‖WithLp.ofLp (θhat - 0)‖ := by
    calc |∑ i : Fin n, θhat i|
        ≤ ∑ i : Fin n, |θhat i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ‖WithLp.ofLp (θhat - 0)‖ := Finset.sum_le_sum fun i _ ↦ by
          have h1 := norm_le_pi_norm (WithLp.ofLp (θhat - 0)) i
          rw [WithLp.ofLp_sub, Pi.sub_apply, show (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))) i = 0
            from rfl, sub_zero, Real.norm_eq_abs] at h1
          exact h1
      _ = (n : ℝ) * ‖WithLp.ofLp (θhat - 0)‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlow : κ₁ / (κ₂ * Real.sqrt n) ≤ ‖WithLp.ofLp (θhat - 0)‖ := by
    have hrtn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have h1 : (Real.sqrt n * (8 * (L : ℝ) * κ₁ / ε)) / (8 * (L : ℝ) * κ₂ / ε) ≤
        (n : ℝ) * ‖WithLp.ofLp (θhat - 0)‖ := by
      calc (Real.sqrt n * (8 * (L : ℝ) * κ₁ / ε)) / (8 * (L : ℝ) * κ₂ / ε)
          ≤ |∑ i : Fin n, w i| / (8 * (L : ℝ) * κ₂ / ε) :=
            div_le_div_of_nonneg_right hw hγ_pos.le
        _ = |∑ i : Fin n, θhat i| := hsum.symm
        _ ≤ (n : ℝ) * ‖WithLp.ofLp (θhat - 0)‖ := hsum_le
    have h2 : κ₁ / (κ₂ * Real.sqrt n) =
        ((Real.sqrt n * (8 * (L : ℝ) * κ₁ / ε)) / (8 * (L : ℝ) * κ₂ / ε)) / (n : ℝ) := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hn_pos.ne', hL_pos.ne', hF.κ₂_pos.ne', hε.ne', hrtn]
      rw [hsq]
    rw [h2]
    exact (div_le_div_of_nonneg_right h1 hn_pos.le).trans_eq (by
      field_simp [hn_pos.ne'])
  have hlt : κ₁ / (4 * κ₂ * Real.sqrt n) < κ₁ / (κ₂ * Real.sqrt n) := by
    rw [div_lt_div_iff₀ (by positivity [hF.κ₂_pos]) (by positivity [hF.κ₂_pos])]
    have hpos : 0 < κ₁ * (κ₂ * Real.sqrt n) := by positivity [hF.κ₁_pos, hF.κ₂_pos]
    linarith
  exact hlt.trans_le hlow

/-- **Literal-Regularization Refutation of Literal Theorem 3.1 (`thm:idp-linf`)**:
At the paper's literal regularization parameter $\gamma = 8 L \kappa_2 / \varepsilon$ and noise
scale $\lambda = 8 L \kappa_1 / \varepsilon$ (`3_Individual_Privacy.tex`, Theorem
`\label{thm:idp-linf}`), under **all** standing and local hypotheses of Theorem 3.1
(`IsRegularLink F κ₁ κ₂`, `1 ≤ L`, `c₂ / √(log n) < ε < 1`, `c₁ n log n / ε ≤ m`) and at the
valid parameter vector `θs = 0 ∈ ParamBall n`, the coordinate sum satisfies
`∑ i, θ̃_i = -(∑ i, w_i) / γ`, so by the Paley--Zygmund lower bound
`laplacePiMeasure_abs_sum_ge_prob` the $\ell_\infty$ estimation error exceeds
`κ₁ / (4 * κ₂ * √n)` with probability at least `1 / 64` uniformly in `m`. Hence no bound
vanishing as `m → ∞` (with failure probability `< 1 / 64`) can hold at literal `γ`. The repaired
statement `thm_idp_linf` and downstream recovery corollaries `indiv_parametric_exact_recovery` and
`indiv_parametric_full_ranking` are proved at `γ = c₀ * √((2 * m * L / n) * log n)` in
`IndivParametricUpper`. -/
theorem not_thm_idp_linf_literal_gamma :
    ¬ ∃ (L : ℕ) (_ : 1 ≤ L) (F : ℝ → ℝ) (κ₁ κ₂ : ℝ) (_ : IsRegularLink F κ₁ κ₂)
        (C c₁ c₂ C_prob : ℝ) (_ : 0 < C) (_ : 0 < c₁) (_ : 0 < c₂) (_ : 0 < C_prob),
        ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m →
          ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
            ∀ {ε : ℝ}, c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
              c₁ * (n : ℝ) * Real.log n / ε ≤ m →
              let γ := 8 * (L : ℝ) * κ₂ / ε
              let lam := 8 * (L : ℝ) * κ₁ / ε
              IsRelDifferentiallyPrivate IndivAdjacent
                  (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 ∧
                1 - C_prob * (n : ℝ) ^ (-5 : ℤ) ≤
                  ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
                      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
                    { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
                      ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤
                        C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
                          (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) } := by
  rintro ⟨L, hL, F, κ₁, κ₂, hF, C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, hclaim⟩
  have hL_pos : (0 : ℝ) < L := by positivity
  let n : ℕ := max 3 (max (Nat.ceil (Real.exp ((2 * c₂ + 2) ^ 2)))
    (Nat.ceil ((128 * C_prob) ^ (1 / 5 : ℝ)) + 1))
  have hn3 : 3 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_gt1 : 1 < Real.log n := log_gt_one_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  have hrt_log_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hexp_le : Real.exp ((2 * c₂ + 2) ^ 2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 3 _))
  have hsq_le_log : (2 * c₂ + 2) ^ 2 ≤ Real.log n :=
    (Real.log_exp ((2 * c₂ + 2) ^ 2)).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) hexp_le)
  have hc₂_lt_rt : 2 * c₂ < Real.sqrt (Real.log n) := by
    have h2 : 2 * c₂ + 2 ≤ Real.sqrt (Real.log n) :=
      Real.le_sqrt_of_sq_le hsq_le_log
    linarith
  have hCprob_pow : C_prob * (n : ℝ) ^ (-5 : ℤ) ≤ 1 / 128 := by
    have h1 : (128 * C_prob) ^ (1 / 5 : ℝ) ≤ n :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((Nat.le_succ _).trans (le_max_right _ _)).trans (le_max_right 3 _))
    have h2 : 128 * C_prob ≤ (n : ℝ) ^ 5 := by
      calc 128 * C_prob
          = ((128 * C_prob) ^ (1 / 5 : ℝ)) ^ (5 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (n : ℝ) ^ 5 := by norm_cast
    rw [zpow_neg, show (n : ℝ) ^ (5 : ℤ) = (n : ℝ) ^ 5 by norm_cast, mul_inv_le_iff₀
      (by positivity)]
    linarith
  let ε : ℝ := 1 / 2
  have hε_pos : (0 : ℝ) < ε := by norm_num
  have hε_hi : ε < 1 := by norm_num
  have hε_lo : c₂ / Real.sqrt (Real.log n) < ε := by
    rw [div_lt_iff₀ hrt_log_pos, show ε = 1 / 2 from rfl]; linarith
  let lam : ℝ := 8 * (L : ℝ) * κ₁ / ε
  let γ : ℝ := 8 * (L : ℝ) * κ₂ / ε
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity [hF.κ₁_pos]
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity [hF.κ₂_pos]
  set target : ℝ := κ₁ / (4 * κ₂ * Real.sqrt n)
  have htarget_pos : 0 < target := by
    dsimp [target]; positivity [hF.κ₁_pos, hF.κ₂_pos]
  set M_req : ℝ := max (c₁ * (n : ℝ) * Real.log n / ε)
    (max ((2 * C / target) ^ 2 * ((n : ℝ) * Real.log n / (L : ℝ)))
      ((2 * C / target) * ((n : ℝ) * Real.log n / ((L : ℝ) * ε))))
  let m : ℕ := max 1 (Nat.ceil M_req)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_le_m : M_req ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hm_sample : c₁ * (n : ℝ) * Real.log n / ε ≤ m :=
    (le_max_left _ _).trans hM_le_m
  have hm_t1 : (2 * C / target) ^ 2 * ((n : ℝ) * Real.log n / (L : ℝ)) ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_m
  have hm_t2 : (2 * C / target) * ((n : ℝ) * Real.log n / ((L : ℝ) * ε)) ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le_m
  have hrate_le_target :
      C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
        (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) ≤ target := by
    have h1_sq : (n : ℝ) * Real.log n / (m * L : ℝ) ≤ (target / (2 * C)) ^ 2 := by
      have hdiv_pos : 0 < (2 * C / target) ^ 2 := by positivity
      have h_mul : (n : ℝ) * Real.log n / (L : ℝ) ≤
          (m : ℝ) / (2 * C / target) ^ 2 := (le_div_iff₀' hdiv_pos).mpr hm_t1
      have h_eq1 : (n : ℝ) * Real.log n / (m * L : ℝ) =
          ((n : ℝ) * Real.log n / (L : ℝ)) / (m : ℝ) := by
        field_simp [hn_pos.ne', hm_pos.ne', hL_pos.ne']
      have h_eq2 : ((m : ℝ) / (2 * C / target) ^ 2) / (m : ℝ) = (target / (2 * C)) ^ 2 := by
        field_simp [hm_pos.ne', hC.ne', htarget_pos.ne']
      exact h_eq1 ▸ (div_le_div_of_nonneg_right h_mul hm_pos.le).trans_eq h_eq2
    have h1 : C * Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) ≤ target / 2 := by
      have hrt : Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) ≤ target / (2 * C) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, h1_sq⟩
      calc C * Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ))
          ≤ C * (target / (2 * C)) := mul_le_mul_of_nonneg_left hrt hC.le
        _ = target / 2 := by field_simp [hC.ne']
    have h2 : C * ((n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) ≤ target / 2 := by
      have hdiv_pos : 0 < 2 * C / target := by positivity
      have h_mul : (n : ℝ) * Real.log n / ((L : ℝ) * ε) ≤
          (m : ℝ) / (2 * C / target) := (le_div_iff₀' hdiv_pos).mpr hm_t2
      have h_eq1 : (n : ℝ) * Real.log n / ((m * L : ℝ) * ε) =
          ((n : ℝ) * Real.log n / ((L : ℝ) * ε)) / (m : ℝ) := by
        field_simp [hn_pos.ne', hm_pos.ne', hL_pos.ne', hε_pos.ne']
      have h_eq2 : ((m : ℝ) / (2 * C / target)) / (m : ℝ) = target / (2 * C) := by
        field_simp [hm_pos.ne', hC.ne', htarget_pos.ne']
      have hle : (n : ℝ) * Real.log n / ((m * L : ℝ) * ε) ≤ target / (2 * C) :=
        h_eq1 ▸ (div_le_div_of_nonneg_right h_mul hm_pos.le).trans_eq h_eq2
      calc C * ((n : ℝ) * Real.log n / ((m * L : ℝ) * ε))
          ≤ C * (target / (2 * C)) := mul_le_mul_of_nonneg_left hle hC.le
        _ = target / 2 := by field_simp [hC.ne']
    linarith [show C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
        (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) =
      C * Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
        C * ((n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) by ring]
  let θs : EuclideanSpace ℝ (Fin n) := 0
  have hθs : θs ∈ ParamBall n := zero_mem_paramBall n
  obtain ⟨_, hprob⟩ := hclaim hn3 hm1 hθs hε_lo hε_hi hm_sample
  let ρ := parametricProbMatrix F θs
  have hρ : IsPairwiseProbMatrix ρ := isPairwiseProbMatrix_parametric hF θs
  let μD := indivDataMeasure m L ρ
  let μw := laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam
  have _ : IsProbabilityMeasure μD := isProbabilityMeasure_indivDataMeasure (by omega) hρ
  have _ : IsProbabilityMeasure μw := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos 0
  let P := μD.prod μw
  let R : ℝ := C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
    (n : ℝ) * Real.log n / ((m * L : ℝ) * ε))
  let Good : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R }
  let BadW : Set (EuclideanSpace ℝ (Fin n)) :=
    { w | Real.sqrt n * lam ≤ |∑ i : Fin n, w i| }
  have hdisj : Good ⊆ (Prod.snd ⁻¹' BadW)ᶜ := by
    intro ⟨D, w⟩ hq hw
    have hlow : target < ‖WithLp.ofLp (indivPerturbedMLE F γ D w - θs)‖ :=
      indivPerturbedMLE_literal_gamma_lower hn1 hF hL hε_pos D hw
    have hle : ‖WithLp.ofLp (indivPerturbedMLE F γ D w - θs)‖ ≤ R := hq
    linarith only [hlow, hle, hrate_le_target]
  have hBadW_meas : MeasurableSet BadW := by
    have hcont : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ |∑ i : Fin n, w i| :=
      (continuous_sum Finset.univ fun i _ ↦ (EuclideanSpace.proj i).continuous).abs
    exact (isClosed_le continuous_const hcont).measurableSet
  have hpre_meas : MeasurableSet (Prod.snd ⁻¹' BadW :
      Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n))) :=
    hBadW_meas.preimage measurable_snd
  have hGood_le : P.real Good ≤ 1 - P.real (Prod.snd ⁻¹' BadW) := by
    have hPB_le : P (Prod.snd ⁻¹' BadW) ≤ 1 := prob_le_one
    calc P.real Good
        ≤ P.real (Prod.snd ⁻¹' BadW)ᶜ := measureReal_mono hdisj
      _ = 1 - P.real (Prod.snd ⁻¹' BadW) := by
          rw [Measure.real_def, Measure.real_def,
            measure_compl hpre_meas (measure_ne_top P (Prod.snd ⁻¹' BadW)),
            show P Set.univ = 1 from measure_univ,
            ENNReal.toReal_sub_of_le hPB_le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hBadW_prob : (1 / 64 : ℝ) ≤ P.real (Prod.snd ⁻¹' BadW) := by
    rw [(measurePreserving_snd (μ := μD) (ν := μw)).measureReal_preimage
      hBadW_meas.nullMeasurableSet]
    dsimp only [μw, laplaceEuclideanMeasure_def]
    have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    rw [Measure.real_def, Measure.map_apply htoLp hBadW_meas]
    have hpre_eq : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' BadW =
        { w : Fin n → ℝ | Real.sqrt n * lam ≤ |∑ i : Fin n, w i| } := by
      ext w; rfl
    rw [hpre_eq]
    exact laplacePiMeasure_abs_sum_ge_prob hn1 hlam_pos
  change 1 - C_prob * (n : ℝ) ^ (-5 : ℤ) ≤ P.real Good at hprob
  linarith only [hprob, hGood_le, hBadW_prob, hCprob_pow]

/-- **Standing-Hypothesis Non-Vacuity Witness**: the Bradley--Terry--Luce logistic link
`logisticLink` satisfies `IsRegularLink logisticLink 2 100` (with positive constants `2, 100, 1`),
and for every threshold `c₁, c₂ > 0` there exist valid `(n, m, L, θ*, ε)` with `3 ≤ n`, `1 ≤ m`,
`1 ≤ L`, `θ* ∈ ParamBall n`, `c₂ / √(log n) < ε < 1`, and `c₁ n log n / ε ≤ m`, confirming that
all hypotheses of `thm_idp_linf`, `thm_idp_linf_explicit`, and `not_thm_idp_linf_literal_gamma`
are jointly non-vacuous. -/
theorem nonvacuity_logisticLink (c₁ c₂ : ℝ) (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) :
    IsRegularLink logisticLink 2 100 ∧
      ∃ (L : ℕ) (_ : 1 ≤ L) (n m : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ m)
        (θs : EuclideanSpace ℝ (Fin n)) (_ : θs ∈ ParamBall n) (ε : ℝ),
        c₂ / Real.sqrt (Real.log n) < ε ∧ ε < 1 ∧ c₁ * (n : ℝ) * Real.log n / ε ≤ m := by
  refine ⟨isRegularLink_logisticLink, 1, le_rfl, ?_⟩
  let n : ℕ := max 3 (Nat.ceil (Real.exp ((2 * c₂ + 2) ^ 2)))
  have hn3 : 3 ≤ n := le_max_left _ _
  have hlog_gt1 : 1 < Real.log n := log_gt_one_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  have hrt_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hexp_le : Real.exp ((2 * c₂ + 2) ^ 2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
  have hsq_le_log : (2 * c₂ + 2) ^ 2 ≤ Real.log n :=
    (Real.log_exp ((2 * c₂ + 2) ^ 2)).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) hexp_le)
  have hc₂_lt_rt : 2 * c₂ < Real.sqrt (Real.log n) := by
    have h2 : 2 * c₂ + 2 ≤ Real.sqrt (Real.log n) :=
      Real.le_sqrt_of_sq_le hsq_le_log
    linarith
  let ε : ℝ := 1 / 2
  have hε_lo : c₂ / Real.sqrt (Real.log n) < ε := by
    rw [div_lt_iff₀ hrt_pos, show ε = 1 / 2 from rfl]
    linarith
  let m : ℕ := max 1 (Nat.ceil (c₁ * (n : ℝ) * Real.log n / ε))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_ge : c₁ * (n : ℝ) * Real.log n / ε ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  exact ⟨n, m, hn3, hm1, 0, zero_mem_paramBall n, ε, hε_lo, by norm_num, hm_ge⟩

end Papers.arxiv_2507_09388
