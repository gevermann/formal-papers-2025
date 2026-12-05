module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16253.Defs
public import Papers.arxiv_2506_16253.HermiteStirling

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Roots of Probabilists' Hermite Polynomials and Largest-Root Convergence

This module formalizes the real-root structure, radical special values, and largest-root
convergence for probabilists' Hermite polynomials $\mathrm{He}_K$ under standard Lean axioms:

1. **Interlacing real roots and largest root $\beta_K$**: existence of $K$ strictly increasing
   interlacing real roots of $\mathrm{He}_K$, identification of `hermiteLargestRoot K` with
   `largestRealRoot (TauCeti.hermiteℝ K)`, strict monotonicity $\beta_K < \beta_{K+1}$, and closed
   forms for $K = 1, 2, 3, 4, 5$.
2. **Convergence of the largest real root**: if $P_T$ is a sequence of monic degree-$K$ polynomials
   converging coefficientwise to $\mathrm{He}_K$, then $\arg\max\mathrm{Roots}(P_T) \to \beta_K$.

## Main declarations

- `Papers.arxiv_2506_16253.exists_strictMono_roots_hermiteℝ`,
  `Papers.arxiv_2506_16253.hermiteLargestRoot`,
  `Papers.arxiv_2506_16253.isLargestRealRoot_hermiteLargestRoot`,
  `Papers.arxiv_2506_16253.hermiteLargestRoot_strictMono`,
  `Papers.arxiv_2506_16253.hermiteLargestRoot_three`,
  `Papers.arxiv_2506_16253.hermiteLargestRoot_four`,
  `Papers.arxiv_2506_16253.hermiteLargestRoot_five`.
- `Papers.arxiv_2506_16253.tendsto_largestRealRoot_of_tendsto_coeff_hermiteℝ`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)

- Section 3 (`\label{eq:regret_factor}`, $K = 4, 5$ radical
  formulas).
- Appendix D.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Polynomial Finset Filter Topology

/-! ### 1. Interlacing Real Roots and Largest Root $\beta_K$ -/

private theorem continuous_eval (p : Polynomial ℝ) : Continuous (fun x : ℝ ↦ p.eval x) := by
  simp_rw [p.eval_eq_sum_range]
  induction (Finset.range (p.natDegree + 1)) using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]; exact (continuous_const.mul (continuous_pow i)).add ih

private theorem tendsto_finset_sum {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {a : ι → ℝ}
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_cons.mpr (.inr hj)))

private theorem neg_one_pow_succ_mul (m : ℕ) :
    (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
  have h : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by rw [pow_succ]; ring
    _ = -1 := by rw [h]

private theorem mul_neg_of_neg_one_pow_succ_pos {m : ℕ} {u v : ℝ}
    (hu : 0 < (-1 : ℝ) ^ (m + 1) * u) (hv : 0 < (-1 : ℝ) ^ m * v) : u * v < 0 := by
  have h := mul_pos hu hv
  have heq : ((-1 : ℝ) ^ (m + 1) * u) * ((-1 : ℝ) ^ m * v) = -(u * v) := by
    calc ((-1 : ℝ) ^ (m + 1) * u) * ((-1 : ℝ) ^ m * v)
        = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) * (u * v) := by ring
      _ = -(u * v) := by rw [neg_one_pow_succ_mul]; ring
  linarith

/-- Factorization of a monic degree-$K$ real polynomial with $K$ strictly increasing real roots. -/
theorem eq_prod_X_sub_C_of_monic_of_eval_eq_zero {K : ℕ} {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = K) {r : Fin K → ℝ} (hr : StrictMono r)
    (heval : ∀ i : Fin K, p.eval (r i) = 0) : p = ∏ i : Fin K, (X - C (r i)) := by
  let q : Polynomial ℝ := ∏ i : Fin K, (X - C (r i))
  have hqmon : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)
  have hqdeg : q.natDegree = K := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (r i))]; simp
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (p - q).natDegree < Fintype.card (Fin K) := by
    rw [Fintype.card_fin]
    have hle : (p - q).natDegree ≤ K :=
      (Polynomial.natDegree_sub_le p q).trans (max_le (le_of_eq hdeg) (le_of_eq hqdeg))
    refine lt_of_le_of_ne hle fun hEq ↦ hsub_ne ?_
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, hEq, Polynomial.coeff_sub,
      ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, hdeg,
      ← hqdeg, Polynomial.coeff_natDegree, hqmon.leadingCoeff, sub_self]
  refine hsub_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q) hr.injective ?_
    hdeg_lt)
  intro i; simp [q, Polynomial.eval_prod, heval i, Finset.prod_eq_zero (Finset.mem_univ i)]

private theorem monic_eval_eq_sum_range_add_pow {K : ℕ} {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = K) (x : ℝ) :
    p.eval x = (∑ m ∈ Finset.range K, p.coeff m * x ^ m) + x ^ K := by
  have h1 := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hdeg)) x
  rw [Finset.sum_range_succ] at h1
  have hlead : p.coeff K = 1 := by rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]
  rw [hlead, one_mul] at h1; exact h1

private theorem monic_eval_sub_pow_abs_le {K : ℕ} (hK : 1 ≤ K) {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = K) {x : ℝ} (hx : 1 ≤ |x|) :
    |p.eval x - x ^ K| ≤ (∑ m ∈ Finset.range K, |p.coeff m|) * |x| ^ (K - 1) := by
  have heval := monic_eval_eq_sum_range_add_pow hmon hdeg x
  have hsub : p.eval x - x ^ K = ∑ m ∈ Finset.range K, p.coeff m * x ^ m := by linarith
  rw [hsub, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hmle : m ≤ K - 1 := by have := Finset.mem_range.mp hm; omega
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hmle) (abs_nonneg _)

private theorem monic_eval_ge_one_of_ge {K : ℕ} (hK : 1 ≤ K) {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = K) {x : ℝ}
    (hx : 1 + ∑ m ∈ Finset.range K, |p.coeff m| ≤ x) : 1 ≤ p.eval x := by
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range K, |p.coeff m| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx1 : 1 ≤ x := by linarith
  have habs : |x| = x := abs_of_pos (by linarith)
  have hbound := monic_eval_sub_pow_abs_le hK hmon hdeg (by linarith : 1 ≤ |x|)
  rw [habs] at hbound
  have hpow : x ^ K = x * x ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
  calc 1 = 1 * 1 := by ring
    _ ≤ (x - ∑ m ∈ Finset.range K, |p.coeff m|) * x ^ (K - 1) :=
        mul_le_mul (by linarith) (one_le_pow₀ hx1) zero_le_one (by linarith)
    _ = x ^ K - (∑ m ∈ Finset.range K, |p.coeff m|) * x ^ (K - 1) := by rw [hpow]; ring
    _ ≤ p.eval x := by linarith [(abs_le.mp hbound).1]

private theorem monic_neg_one_pow_mul_eval_ge_one_of_le {K : ℕ} (hK : 1 ≤ K) {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = K) {x : ℝ}
    (hx : x ≤ -(1 + ∑ m ∈ Finset.range K, |p.coeff m|)) : 1 ≤ (-1 : ℝ) ^ K * p.eval x := by
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range K, |p.coeff m| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnx1 : 1 ≤ -x := by linarith
  have habs : |x| = -x := by rw [← abs_neg]; exact abs_of_pos (by linarith)
  have hbound := monic_eval_sub_pow_abs_le hK hmon hdeg (by linarith : 1 ≤ |x|)
  have hbound' : |(-1 : ℝ) ^ K * p.eval x - (-x) ^ K| ≤
      (∑ m ∈ Finset.range K, |p.coeff m|) * (-x) ^ (K - 1) := by
    have heq : (-1 : ℝ) ^ K * p.eval x - (-x) ^ K = (-1 : ℝ) ^ K * (p.eval x - x ^ K) := by
      rw [neg_eq_neg_one_mul x, mul_pow]; ring
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa [habs] using hbound
  have hpow : (-x) ^ K = (-x) * (-x) ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
  calc 1 = 1 * 1 := by ring
    _ ≤ (-x - ∑ m ∈ Finset.range K, |p.coeff m|) * (-x) ^ (K - 1) :=
        mul_le_mul (by linarith) (one_le_pow₀ hnx1) zero_le_one (by linarith)
    _ = (-x) ^ K - (∑ m ∈ Finset.range K, |p.coeff m|) * (-x) ^ (K - 1) := by rw [hpow]; ring
    _ ≤ (-1 : ℝ) ^ K * p.eval x := by linarith [(abs_le.mp hbound').1]

private theorem monic_abs_le_of_eval_eq_zero {K : ℕ} (hK : 1 ≤ K) {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = K) {x : ℝ} (hx : p.eval x = 0) :
    |x| ≤ 1 + ∑ m ∈ Finset.range K, |p.coeff m| := by
  rw [abs_le]
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · have h1 := monic_neg_one_pow_mul_eval_ge_one_of_le hK hmon hdeg (le_of_not_ge hlt)
    rw [hx, mul_zero] at h1; linarith
  · have h1 := monic_eval_ge_one_of_ge hK hmon hdeg (le_of_not_ge hgt)
    rw [hx] at h1; linarith

private theorem exists_root_Ioo_of_mul_neg {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  have hcont : ContinuousOn (fun x ↦ p.eval x) (Set.Icc a b) := (continuous_eval p).continuousOn
  rcases lt_trichotomy (p.eval a) 0 with ha | ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    rcases intermediate_value_Icc (le_of_lt hab) hcont ⟨le_of_lt ha, le_of_lt hb⟩ with
      ⟨c, ⟨hac, hcb⟩, hc⟩
    refine ⟨c, ⟨lt_of_le_of_ne hac ?_, lt_of_le_of_ne hcb ?_⟩, hc⟩ <;> (rintro rfl; linarith)
  · exfalso; rw [ha, zero_mul] at hsign; exact lt_irrefl 0 hsign
  · have hb : p.eval b < 0 := by nlinarith
    rcases intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hb, le_of_lt ha⟩ with
      ⟨c, ⟨hac, hcb⟩, hc⟩
    refine ⟨c, ⟨lt_of_le_of_ne hac ?_, lt_of_le_of_ne hcb ?_⟩, hc⟩ <;> (rintro rfl; linarith)

private theorem sign_prod_sub_of_interlacing {K : ℕ} {r : Fin K → ℝ} {s : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hinter : ∀ i : Fin K, s i.castSucc < r i ∧ r i < s i.succ)
    (j : Fin (K + 1)) : 0 < (-1 : ℝ) ^ (K - (j : ℕ)) * ∏ i : Fin K, (s j - r i) := by
  have hsplit : (-1 : ℝ) ^ (K - (j : ℕ)) =
      ∏ i : Fin K, (if (i : ℕ) < (j : ℕ) then (1 : ℝ) else -1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; congr 1
    have hcard := Finset.card_filter_add_card_filter_not
      (fun i : Fin K ↦ (i : ℕ) < (j : ℕ)) (s := Finset.univ)
    have hlt : #(Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (j : ℕ))) = (j : ℕ) := by
      have hbij : #(Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < (j : ℕ))) =
          #(Finset.range (j : ℕ)) := by
        refine Finset.card_bij (fun (i : Fin K) _ ↦ (i : ℕ))
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
        have hmj : m < (j : ℕ) := Finset.mem_range.mp hm
        have hjK : (j : ℕ) ≤ K := Nat.lt_succ_iff.mp j.isLt
        exact ⟨⟨m, lt_of_lt_of_le hmj hjK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hlt, Finset.card_univ, Fintype.card_fin] at hcard; omega
  rw [hsplit, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs with hij
  · rw [one_mul, sub_pos]; exact lt_of_lt_of_le (hinter i).2 (hs.monotone hij)
  · rw [neg_one_mul, neg_sub, sub_pos]
    exact lt_of_le_of_lt (hs.monotone (not_lt.mp hij)) (hinter i).1

private theorem exists_interlacing_hermiteℝ_roots (K : ℕ) :
    ∃ (r : Fin K → ℝ) (s : Fin (K + 1) → ℝ),
      StrictMono r ∧ StrictMono s ∧
      (∀ i : Fin K, (TauCeti.hermiteℝ K).eval (r i) = 0) ∧
      (∀ j : Fin (K + 1), (TauCeti.hermiteℝ (K + 1)).eval (s j) = 0) ∧
      (∀ i : Fin K, s i.castSucc < r i ∧ r i < s i.succ) := by
  induction K with
  | zero =>
    refine ⟨Fin.elim0, fun _ ↦ 0, fun i ↦ Fin.elim0 i, fun i j hij ↦ by omega,
      fun i ↦ Fin.elim0 i, fun _ ↦ by simp [hermiteℝ_one], fun i ↦ Fin.elim0 i⟩
  | succ K ih =>
    rcases ih with ⟨r, s, hr, hs, heval_r, heval_s, hinter⟩
    have hfac : TauCeti.hermiteℝ K = ∏ i : Fin K, (X - C (r i)) :=
      eq_prod_X_sub_C_of_monic_of_eval_eq_zero (monic_hermiteℝ K) (natDegree_hermiteℝ K) hr heval_r
    have hsign_s : ∀ j : Fin (K + 1),
        0 < (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * (TauCeti.hermiteℝ (K + 2)).eval (s j) := fun j ↦ by
      rw [hermiteℝ_eval_add_two, heval_s j, mul_zero, zero_sub]
      have heval_K : (TauCeti.hermiteℝ K).eval (s j) = ∏ i : Fin K, (s j - r i) := by
        rw [hfac, Polynomial.eval_prod]; simp
      have hjle : (j : ℕ) ≤ K := Nat.lt_succ_iff.mp j.isLt
      rw [heval_K, show K + 1 - (j : ℕ) = (K - (j : ℕ)) + 1 by omega, pow_succ]
      have hpos := sign_prod_sub_of_interlacing hs hinter j
      have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      calc 0 < ((K + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (K - (j : ℕ)) * ∏ i : Fin K, (s j - r i)) :=
            mul_pos hK1 hpos
        _ = (-1 : ℝ) ^ (K - (j : ℕ)) * -1 * -(((K + 1 : ℕ) : ℝ) * ∏ i : Fin K, (s j - r i)) := by
            ring
    let B : ℝ := 1 + ∑ m ∈ Finset.range (K + 2), |(TauCeti.hermiteℝ (K + 2)).coeff m|
    let a : ℝ := min (-B) (s 0 - 1)
    have hleft : ∃ t₀ ∈ Set.Ioo a (s 0), (TauCeti.hermiteℝ (K + 2)).eval t₀ = 0 := by
      refine exists_root_Ioo_of_mul_neg (lt_of_le_of_lt (min_le_right _ _) (by linarith)) ?_
      have h1 := monic_neg_one_pow_mul_eval_ge_one_of_le (by omega) (monic_hermiteℝ (K + 2))
        (natDegree_hermiteℝ (K + 2)) (min_le_left (-B) (s 0 - 1))
      have h2 := hsign_s 0; simp only [Fin.val_zero, Nat.sub_zero] at h2
      exact mul_neg_of_neg_one_pow_succ_pos (m := K + 1) (by linarith) h2
    let b : ℝ := max B (s (Fin.last K) + 1)
    have hright : ∃ t_last ∈ Set.Ioo (s (Fin.last K)) b,
        (TauCeti.hermiteℝ (K + 2)).eval t_last = 0 := by
      refine exists_root_Ioo_of_mul_neg (lt_of_lt_of_le (by linarith) (le_max_right _ _)) ?_
      have h1 := monic_eval_ge_one_of_ge (by omega) (monic_hermiteℝ (K + 2))
        (natDegree_hermiteℝ (K + 2)) (le_max_left B (s (Fin.last K) + 1))
      have h2 := hsign_s (Fin.last K)
      simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_one, neg_one_mul, neg_pos] at h2
      nlinarith
    have hmid : ∀ i : Fin K,
        ∃ t ∈ Set.Ioo (s i.castSucc) (s i.succ), (TauCeti.hermiteℝ (K + 2)).eval t = 0 := fun i ↦ by
      refine exists_root_Ioo_of_mul_neg (hs Fin.castSucc_lt_succ) ?_
      have h1 := hsign_s i.castSucc; have h2 := hsign_s i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      have hile : (i : ℕ) < K := i.isLt
      rw [show K + 1 - (i : ℕ) = (K + 1 - ((i : ℕ) + 1)) + 1 by omega] at h1
      exact mul_neg_of_neg_one_pow_succ_pos h1 h2
    rcases hleft with ⟨t₀, ht₀_mem, ht₀_eval⟩
    rcases hright with ⟨t_last, htl_mem, htl_eval⟩
    choose t_mid ht_mid_mem ht_mid_eval using hmid
    let t_nat : ℕ → ℝ := fun n ↦
      if n = 0 then t₀ else if h : n - 1 < K then t_mid ⟨n - 1, h⟩ else t_last
    let t : Fin (K + 2) → ℝ := fun j ↦ t_nat (j : ℕ)
    have ht_eval : ∀ j : Fin (K + 2), (TauCeti.hermiteℝ (K + 2)).eval (t j) = 0 := fun j ↦ by
      dsimp only [t, t_nat]; split_ifs <;> [exact ht₀_eval; exact ht_mid_eval _; exact htl_eval]
    have ht_inter : ∀ j : Fin (K + 1), t j.castSucc < s j ∧ s j < t j.succ := fun j ↦ by
      constructor
      · change t_nat (j.castSucc : ℕ) < s j
        rw [Fin.val_castSucc]; dsimp only [t_nat]
        by_cases h0 : (j : ℕ) = 0
        · simp only [h0, ↓reduceIte]; rw [show j = 0 from Fin.ext h0]; exact ht₀_mem.2
        · have hlt : (j : ℕ) - 1 < K := by have := j.isLt; omega
          simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
          have hsucc : (⟨(j : ℕ) - 1, hlt⟩ : Fin K).succ = j := by ext; simp; omega
          rw [congrArg s hsucc.symm]; exact (ht_mid_mem _).2
      · change s j < t_nat (j.succ : ℕ)
        rw [Fin.val_succ]; dsimp only [t_nat]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hlt : (j : ℕ) < K
        · simp only [hlt, ↓reduceDIte]
          have hcast : (⟨(j : ℕ), hlt⟩ : Fin K).castSucc = j := by ext; simp
          rw [congrArg s hcast.symm]; exact (ht_mid_mem _).1
        · simp only [hlt, ↓reduceDIte]
          have hj_last : j = Fin.last K := by ext; simp; omega
          rw [hj_last]; exact htl_mem.1
    exact ⟨s, t, hs,
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ lt_trans (ht_inter j).1 (ht_inter j).2,
      heval_s, ht_eval, ht_inter⟩

/-- For every $K \in \mathbb{N}$, the $K$-th probabilists' Hermite polynomial $\mathrm{He}_K$ has
$K$ strictly increasing real roots. -/
theorem exists_strictMono_roots_hermiteℝ (K : ℕ) :
    ∃ r : Fin K → ℝ, StrictMono r ∧ ∀ i : Fin K, (TauCeti.hermiteℝ K).eval (r i) = 0 := by
  rcases exists_interlacing_hermiteℝ_roots K with ⟨r, _, hr, _, heval_r, _, _⟩
  exact ⟨r, hr, heval_r⟩

/-- The set of real roots of $\mathrm{He}_K$ is nonempty for every $K \ge 1$. -/
theorem hermiteℝ_rootSet_nonempty {K : ℕ} (hK : 1 ≤ K) :
    (realRoots (TauCeti.hermiteℝ K)).Nonempty := by
  rcases exists_strictMono_roots_hermiteℝ K with ⟨r, _, heval⟩
  exact ⟨r ⟨0, hK⟩, mem_realRoots_iff.mpr (heval ⟨0, hK⟩)⟩

/-- The set of real roots of $\mathrm{He}_K$ is bounded above for every $K \in \mathbb{N}$. -/
theorem hermiteℝ_rootSet_bddAbove (K : ℕ) :
    BddAbove (realRoots (TauCeti.hermiteℝ K)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨0, fun x hx ↦ ?_⟩; simp [mem_realRoots_iff, hermiteℝ_zero] at hx
  · refine ⟨1 + ∑ m ∈ Finset.range K, |(TauCeti.hermiteℝ K).coeff m|, fun x hx ↦ ?_⟩
    exact (le_abs_self x).trans
      (monic_abs_le_of_eval_eq_zero hK (monic_hermiteℝ K) (natDegree_hermiteℝ K)
        (mem_realRoots_iff.mp hx))

/-- The largest real root $\beta_K = \arg\max\mathrm{Roots}(\mathrm{He}_K)$ of the $K$-th
probabilists' Hermite polynomial $\mathrm{He}_K$. -/
noncomputable def hermiteLargestRoot (K : ℕ) : ℝ :=
  largestRealRoot (TauCeti.hermiteℝ K)

theorem hermiteLargestRoot_def (K : ℕ) :
    hermiteLargestRoot K = largestRealRoot (TauCeti.hermiteℝ K) := by rfl

private theorem hermiteLargestRoot_eq_last_of_strictMono_roots {K : ℕ} (hK : 1 ≤ K)
    {r : Fin K → ℝ} (hr : StrictMono r)
    (heval : ∀ i : Fin K, (TauCeti.hermiteℝ K).eval (r i) = 0) :
    hermiteLargestRoot K = r ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := by
  have hfac : TauCeti.hermiteℝ K = ∏ i : Fin K, (X - C (r i)) :=
    eq_prod_X_sub_C_of_monic_of_eval_eq_zero (monic_hermiteℝ K) (natDegree_hermiteℝ K) hr heval
  have hset : realRoots (TauCeti.hermiteℝ K) = Set.range r := by
    ext x; simp only [mem_realRoots_iff, Set.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ heval i⟩
    rw [hfac, Polynomial.eval_prod] at hx
    rcases Finset.prod_eq_zero_iff.mp hx with ⟨i, _, hi⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact ⟨i, hi.symm⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [hermiteLargestRoot_def, largestRealRoot_def, hset]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty r) ?_ ?_
  · rintro _ ⟨i, rfl⟩; exact hr.monotone (by simp [Fin.le_iff_val_le_val]; omega)
  · intro w hw; exact ⟨r ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, Set.mem_range_self _, hw⟩

/-- For every $K \ge 1$, $\beta_K$ is a real root of $\mathrm{He}_K$. -/
theorem hermiteℝ_eval_hermiteLargestRoot {K : ℕ} (hK : 1 ≤ K) :
    (TauCeti.hermiteℝ K).eval (hermiteLargestRoot K) = 0 := by
  rcases exists_strictMono_roots_hermiteℝ K with ⟨r, hr, heval⟩
  rw [hermiteLargestRoot_eq_last_of_strictMono_roots hK hr heval]; exact heval _

/-- Every real root of $\mathrm{He}_K$ is at most $\beta_K$. -/
theorem le_hermiteLargestRoot_of_eval_eq_zero {K : ℕ} {x : ℝ}
    (hx : (TauCeti.hermiteℝ K).eval x = 0) : x ≤ hermiteLargestRoot K := by
  rw [hermiteLargestRoot_def, largestRealRoot_def]
  exact le_csSup (hermiteℝ_rootSet_bddAbove K) (mem_realRoots_iff.mpr hx)

/-- For $1 \le K$, $\beta_K$ is the largest real root (`IsLargestRealRoot`) of $\mathrm{He}_K$. -/
theorem isLargestRealRoot_hermiteLargestRoot {K : ℕ} (hK : 1 ≤ K) :
    IsLargestRealRoot (TauCeti.hermiteℝ K) (hermiteLargestRoot K) :=
  isLargestRealRoot_iff.mpr ⟨hermiteℝ_eval_hermiteLargestRoot hK,
    fun _ ↦ le_hermiteLargestRoot_of_eval_eq_zero⟩

/-- Characterization of $\beta_K$ as the unique root of $\mathrm{He}_K$ that bounds all real roots
of $\mathrm{He}_K$ from above. -/
theorem hermiteLargestRoot_eq_iff {K : ℕ} (hK : 1 ≤ K) (r : ℝ) :
    hermiteLargestRoot K = r ↔
      (TauCeti.hermiteℝ K).eval r = 0 ∧
        ∀ x : ℝ, (TauCeti.hermiteℝ K).eval x = 0 → x ≤ r := by
  rw [← isLargestRealRoot_iff]
  exact ⟨fun h ↦ h ▸ isLargestRealRoot_hermiteLargestRoot hK,
    fun h ↦ (isLargestRealRoot_hermiteLargestRoot hK).unique h⟩

/-- For all $x > \beta_K$ (with $K \ge 1$), $\mathrm{He}_K(x) > 0$. -/
theorem hermiteℝ_eval_pos_of_gt_hermiteLargestRoot {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : hermiteLargestRoot K < x) : 0 < (TauCeti.hermiteℝ K).eval x := by
  rcases exists_strictMono_roots_hermiteℝ K with ⟨r, hr, heval⟩
  have hfac : TauCeti.hermiteℝ K = ∏ i : Fin K, (X - C (r i)) :=
    eq_prod_X_sub_C_of_monic_of_eval_eq_zero (monic_hermiteℝ K) (natDegree_hermiteℝ K) hr heval
  rw [hermiteLargestRoot_eq_last_of_strictMono_roots hK hr heval] at hx
  rw [hfac, Polynomial.eval_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_pos]
  exact lt_of_le_of_lt (hr.monotone (by simp [Fin.le_iff_val_le_val]; omega)) hx

/-- $\mathrm{He}_K$ changes sign at its largest root $\beta_K$: in every left neighborhood
$(\beta_K - \varepsilon, \beta_K)$, $\mathrm{He}_K$ takes strictly negative values. -/
theorem exists_hermiteℝ_eval_neg_Ioo_hermiteLargestRoot {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo (hermiteLargestRoot K - ε) (hermiteLargestRoot K),
      (TauCeti.hermiteℝ K).eval x < 0 := by
  rcases exists_strictMono_roots_hermiteℝ K with ⟨r, hr, heval⟩
  have hfac : TauCeti.hermiteℝ K = ∏ i : Fin K, (X - C (r i)) :=
    eq_prod_X_sub_C_of_monic_of_eval_eq_zero (monic_hermiteℝ K) (natDegree_hermiteℝ K) hr heval
  have hlast := hermiteLargestRoot_eq_last_of_strictMono_roots hK hr heval
  let i_last : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  rcases eq_or_lt_of_le hK with rfl | hK2
  · refine ⟨hermiteLargestRoot 1 - ε / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have h1 : hermiteLargestRoot 1 = 0 := by
      rw [hermiteLargestRoot_eq_iff le_rfl]; simp [hermiteℝ_one]
    simp [h1, hermiteℝ_one, hε]
  · let i_prev : Fin K := ⟨K - 2, by omega⟩
    have hlt_prev : r i_prev < r i_last := hr (by simp [i_prev, i_last]; omega)
    let a : ℝ := max (r i_last - ε) (r i_prev)
    let x : ℝ := (a + r i_last) / 2
    have hx_mem : x ∈ Set.Ioo (hermiteLargestRoot K - ε) (hermiteLargestRoot K) := by
      have : a < r i_last := max_lt (by linarith) hlt_prev
      have : r i_last - ε ≤ a := le_max_left _ _
      rw [hlast]; exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    refine ⟨x, hx_mem, ?_⟩
    have hx_gt_prev : r i_prev < x := by
      have : a < r i_last := max_lt (by linarith) hlt_prev
      have : r i_prev ≤ a := le_max_right _ _; dsimp [x]; linarith
    have hx_lt_last : x < r i_last := by
      have : a < r i_last := max_lt (by linarith) hlt_prev; dsimp [x]; linarith
    rw [hfac, Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_last)]
    have hneg : (X - C (r i_last)).eval x < 0 := by simp [hx_lt_last]
    have hpos : 0 < ∏ i ∈ Finset.univ.erase i_last, (X - C (r i)).eval x := by
      refine Finset.prod_pos fun i hi ↦ ?_
      have hne : i ≠ i_last := (Finset.mem_erase.mp hi).1
      have hi_le : i ≤ i_prev := by
        simp only [Fin.le_iff_val_le_val, i_prev]
        have : (i : ℕ) ≠ K - 1 := fun h ↦ hne (Fin.ext h)
        omega
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_pos]
      exact lt_of_le_of_lt (hr.monotone hi_le) hx_gt_prev
    exact mul_neg_of_neg_of_pos hneg hpos

/-- For every $K \ge 1$, $\beta_K < \beta_{K+1}$. -/
theorem hermiteLargestRoot_lt_succ {K : ℕ} (hK : 1 ≤ K) :
    hermiteLargestRoot K < hermiteLargestRoot (K + 1) := by
  rcases exists_interlacing_hermiteℝ_roots K with ⟨r, s, hr, hs, heval_r, heval_s, hinter⟩
  rw [hermiteLargestRoot_eq_last_of_strictMono_roots hK hr heval_r,
    hermiteLargestRoot_eq_last_of_strictMono_roots (by omega) hs heval_s]
  convert (hinter ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩).2 using 2
  ext; simp; omega

/-- The largest root $\beta_K$ of $\mathrm{He}_K$ is strictly increasing in $K$ for $K \ge 1$. -/
theorem hermiteLargestRoot_strictMono :
    StrictMonoOn hermiteLargestRoot (Set.Ici 1) := by
  intro a ha b hb hab; rw [Set.mem_Ici] at ha hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab; clear hab hb
  induction d with
  | zero => exact hermiteLargestRoot_lt_succ ha
  | succ d ih =>
    rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega]
    exact lt_trans ih (hermiteLargestRoot_lt_succ (by omega))

/-- For $K = 1$, $\mathrm{He}_1(x) = x$ has largest root $\beta_1 = 0$. -/
@[simp]
theorem hermiteLargestRoot_one : hermiteLargestRoot 1 = 0 := by
  rw [hermiteLargestRoot_eq_iff le_rfl]; simp [hermiteℝ_one]

/-- For $K = 2$, $\mathrm{He}_2(x) = x^2 - 1$ has largest root $\beta_2 = 1$. -/
@[simp]
theorem hermiteLargestRoot_two : hermiteLargestRoot 2 = 1 := by
  rw [hermiteLargestRoot_eq_iff (by omega)]
  have heval : ∀ x : ℝ, (TauCeti.hermiteℝ 2).eval x = x ^ 2 - 1 := fun x ↦ by
    rw [hermiteℝ_eval_add_two 0 x]; simp [hermiteℝ_zero, hermiteℝ_one, sq]
  simp only [heval]; exact ⟨by ring, fun x hx ↦ by nlinarith [sq_nonneg (x + 1)]⟩

private theorem le_sqrt_of_sq_sub_eq_zero {x a b : ℝ}
    (h : (x ^ 2 - a) ^ 2 - b = 0) : x ≤ Real.sqrt (a + Real.sqrt b) := by
  have h1 : |x ^ 2 - a| = Real.sqrt b := by
    rw [← Real.sqrt_sq_eq_abs, show (x ^ 2 - a) ^ 2 = b by linarith]
  have h2 : x ^ 2 ≤ a + Real.sqrt b := by linarith [le_abs_self (x ^ 2 - a)]
  exact (le_abs_self x).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)

/-- For $K = 3$, $\mathrm{He}_3(x) = x^3 - 3x$ has largest root $\beta_3 = \sqrt{3}$. -/
theorem hermiteLargestRoot_three : hermiteLargestRoot 3 = Real.sqrt 3 := by
  rw [hermiteLargestRoot_eq_iff (by omega)]
  have heval : ∀ x : ℝ, (TauCeti.hermiteℝ 3).eval x = x * (x ^ 2 - 3) := fun x ↦ by
    rw [hermiteℝ_eval_add_two 1 x, hermiteℝ_eval_add_two 0 x]
    simp [hermiteℝ_zero, hermiteℝ_one]; ring
  simp only [heval]
  refine ⟨by rw [Real.sq_sqrt (by norm_num)]; ring, fun x hx ↦ ?_⟩
  rcases mul_eq_zero.mp hx with rfl | hx2
  · positivity
  · simpa using le_sqrt_of_sq_sub_eq_zero (a := 3) (b := 0) (by nlinarith)

/-- For $K = 4$, $\mathrm{He}_4(x) = x^4 - 6x^2 + 3$ has largest root
$\beta_4 = \sqrt{3 + \sqrt{6}}$. -/
theorem hermiteLargestRoot_four : hermiteLargestRoot 4 = Real.sqrt (3 + Real.sqrt 6) := by
  rw [hermiteLargestRoot_eq_iff (by omega)]
  have heval : ∀ x : ℝ, (TauCeti.hermiteℝ 4).eval x = (x ^ 2 - 3) ^ 2 - 6 := fun x ↦ by
    rw [hermiteℝ_eval_add_two 2 x, hermiteℝ_eval_add_two 1 x, hermiteℝ_eval_add_two 0 x]
    simp [hermiteℝ_zero, hermiteℝ_one]; ring
  simp only [heval]
  exact ⟨by rw [Real.sq_sqrt (by positivity), add_sub_cancel_left,
    Real.sq_sqrt (by norm_num), sub_self], fun _ hx ↦ le_sqrt_of_sq_sub_eq_zero hx⟩

/-- For $K = 5$, $\mathrm{He}_5(x) = x^5 - 10x^3 + 15x$ has largest root
$\beta_5 = \sqrt{5 + \sqrt{10}}$. -/
theorem hermiteLargestRoot_five : hermiteLargestRoot 5 = Real.sqrt (5 + Real.sqrt 10) := by
  rw [hermiteLargestRoot_eq_iff (by omega)]
  have heval : ∀ x : ℝ, (TauCeti.hermiteℝ 5).eval x = x * ((x ^ 2 - 5) ^ 2 - 10) := fun x ↦ by
    rw [hermiteℝ_eval_add_two 3 x, hermiteℝ_eval_add_two 2 x, hermiteℝ_eval_add_two 1 x,
      hermiteℝ_eval_add_two 0 x]
    simp [hermiteℝ_zero, hermiteℝ_one]; ring
  simp only [heval]
  refine ⟨by rw [Real.sq_sqrt (by positivity), add_sub_cancel_left,
    Real.sq_sqrt (by norm_num), sub_self, mul_zero], fun x hx ↦ ?_⟩
  rcases mul_eq_zero.mp hx with rfl | hx2
  · positivity
  · exact le_sqrt_of_sq_sub_eq_zero hx2

/-! ### 2. Convergence of the Largest Real Root -/

private theorem tendsto_eval_of_tendsto_coeff_hermiteℝ {K : ℕ} {P : ℕ → Polynomial ℝ}
    (hdeg : ∀ T ≥ 1, (P T).natDegree = K)
    (hcoeff : ∀ m ≤ K,
      Tendsto (fun T : ℕ ↦ (P T).coeff m) atTop (nhds ((TauCeti.hermiteℝ K).coeff m)))
    (x : ℝ) :
    Tendsto (fun T : ℕ ↦ (P T).eval x) atTop (nhds ((TauCeti.hermiteℝ K).eval x)) := by
  have hsum : Tendsto (fun T : ℕ ↦ ∑ m ∈ Finset.range (K + 1), (P T).coeff m * x ^ m) atTop
      (nhds (∑ m ∈ Finset.range (K + 1), (TauCeti.hermiteℝ K).coeff m * x ^ m)) :=
    tendsto_finset_sum fun m hm ↦
      (hcoeff m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).mul_const (x ^ m)
  rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (natDegree_hermiteℝ K))) x]
    at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (hdeg T hT))) x).symm

/-- Convergence of the largest real root: if $P_T \in \mathbb{R}[X]$ is a sequence of monic
polynomials of degree $K \ge 1$ whose coefficients converge to those of $\mathrm{He}_K$ as
$T \to \infty$, then $\arg\max\mathrm{Roots}(P_T) \to \beta_K$. -/
theorem tendsto_largestRealRoot_of_tendsto_coeff_hermiteℝ {K : ℕ} (hK : 1 ≤ K)
    {P : ℕ → Polynomial ℝ} (hmonic : ∀ T ≥ 1, (P T).Monic)
    (hdeg : ∀ T ≥ 1, (P T).natDegree = K)
    (hcoeff : ∀ m ≤ K,
      Tendsto (fun T : ℕ ↦ (P T).coeff m) atTop (nhds ((TauCeti.hermiteℝ K).coeff m))) :
    Tendsto (fun T : ℕ ↦ largestRealRoot (P T)) atTop (nhds (hermiteLargestRoot K)) := by
  have hne : ∀ᶠ T in atTop, (realRoots (P T)).Nonempty := by
    rcases exists_hermiteℝ_eval_neg_Ioo_hermiteLargestRoot hK zero_lt_one with ⟨x₁, hx₁_mem, hx₁_n⟩
    let x₂ : ℝ := hermiteLargestRoot K + 1
    have hx₁_lt : x₁ < x₂ := lt_trans hx₁_mem.2 (by dsimp [x₂]; linarith)
    have hx₂_p : 0 < (TauCeti.hermiteℝ K).eval x₂ :=
      hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK (by dsimp [x₂]; linarith)
    filter_upwards [(tendsto_eval_of_tendsto_coeff_hermiteℝ hdeg hcoeff x₁).eventually
      (eventually_lt_nhds hx₁_n),
      (tendsto_eval_of_tendsto_coeff_hermiteℝ hdeg hcoeff x₂).eventually
      (eventually_gt_nhds hx₂_p)] with T h₁ h₂
    rcases exists_root_Ioo_of_mul_neg hx₁_lt (mul_neg_of_neg_of_pos h₁ h₂) with ⟨z, _, hz⟩
    exact ⟨z, mem_realRoots_iff.mpr hz⟩
  rw [tendsto_order]; constructor
  · intro a ha
    rcases exists_hermiteℝ_eval_neg_Ioo_hermiteLargestRoot hK (sub_pos.mpr ha) with
      ⟨x₁, hx₁_mem, hx₁_neg⟩
    have hx₁_gt : a < x₁ := by have := hx₁_mem.1; linarith
    let x₂ : ℝ := hermiteLargestRoot K + 1
    have hx₁_lt_x₂ : x₁ < x₂ := lt_trans hx₁_mem.2 (by dsimp [x₂]; linarith)
    have hx₂_pos : 0 < (TauCeti.hermiteℝ K).eval x₂ :=
      hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK (by dsimp [x₂]; linarith)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_eval_of_tendsto_coeff_hermiteℝ hdeg hcoeff x₁).eventually
        (eventually_lt_nhds hx₁_neg),
      (tendsto_eval_of_tendsto_coeff_hermiteℝ hdeg hcoeff x₂).eventually
        (eventually_gt_nhds hx₂_pos)] with T hT hPT₁ hPT₂
    rcases exists_root_Ioo_of_mul_neg hx₁_lt_x₂ (mul_neg_of_neg_of_pos hPT₁ hPT₂) with
      ⟨z, hz_mem, hz_root⟩
    have hbdd : BddAbove (realRoots (P T)) :=
      ⟨1 + ∑ m ∈ Finset.range K, |(P T).coeff m|, fun x hx ↦
        (le_abs_self x).trans (monic_abs_le_of_eval_eq_zero hK (hmonic T hT) (hdeg T hT)
          (mem_realRoots_iff.mp hx))⟩
    rw [largestRealRoot_def]
    exact lt_of_lt_of_le (lt_trans hx₁_gt hz_mem.1) (le_csSup hbdd (mem_realRoots_iff.mpr hz_root))
  · intro b hb
    let b' : ℝ := (hermiteLargestRoot K + b) / 2
    have hb'_gt : hermiteLargestRoot K < b' := by dsimp [b']; linarith
    have hb'_lt : b' < b := by dsimp [b']; linarith
    let B : ℝ := max b' (2 + ∑ m ∈ Finset.range K, |(TauCeti.hermiteℝ K).coeff m|)
    rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_max_left b' _))
      (continuous_eval (TauCeti.hermiteℝ K)).continuousOn with ⟨x₀, hx₀_mem, hx₀_min⟩
    let δ : ℝ := (TauCeti.hermiteℝ K).eval x₀
    have hδ_pos : 0 < δ :=
      hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK (lt_of_lt_of_le hb'_gt hx₀_mem.1)
    let M : ℝ := max |b'| |B|
    have herr_lim : Tendsto (fun T : ℕ ↦
        ∑ m ∈ Finset.range K, |(P T).coeff m - (TauCeti.hermiteℝ K).coeff m| * M ^ m)
        atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ m ∈ Finset.range K, (0 : ℝ) * M ^ m by simp]
      refine tendsto_finset_sum fun m hm ↦ ?_
      have hsub := (hcoeff m (le_of_lt (Finset.mem_range.mp hm))).sub
        (tendsto_const_nhds (x := (TauCeti.hermiteℝ K).coeff m))
      rw [sub_self] at hsub
      have habs := (continuous_abs.tendsto 0).comp hsub
      rw [abs_zero] at habs; exact habs.mul_const (M ^ m)
    have hbound_lim : Tendsto (fun T : ℕ ↦ 1 + ∑ m ∈ Finset.range K, |(P T).coeff m|) atTop
        (nhds (1 + ∑ m ∈ Finset.range K, |(TauCeti.hermiteℝ K).coeff m|)) :=
      tendsto_const_nhds.add (tendsto_finset_sum fun m hm ↦
        (continuous_abs.tendsto _).comp (hcoeff m (le_of_lt (Finset.mem_range.mp hm))))
    have hB_gt : 1 + ∑ m ∈ Finset.range K, |(TauCeti.hermiteℝ K).coeff m| < B :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    filter_upwards [eventually_ge_atTop 1, hne,
      herr_lim.eventually (eventually_lt_nhds (half_pos hδ_pos)),
      hbound_lim.eventually (eventually_lt_nhds hB_gt)] with T hT hneT herrT hboundT
    have hle_b' : largestRealRoot (P T) ≤ b' := by
      rw [largestRealRoot_def]
      refine csSup_le hneT fun x hx ↦ ?_
      by_contra hgt; push Not at hgt
      have hx_le_B : x ≤ B :=
        ((le_abs_self x).trans
          (monic_abs_le_of_eval_eq_zero hK (hmonic T hT) (hdeg T hT)
            (mem_realRoots_iff.mp hx))).trans (le_of_lt hboundT)
      have hx_mem : x ∈ Set.Icc b' B := ⟨le_of_lt hgt, hx_le_B⟩
      have hH_ge : δ ≤ (TauCeti.hermiteℝ K).eval x := isMinOn_iff.mp hx₀_min x hx_mem
      have hx_abs : |x| ≤ M := by
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left |b'| |B|)) (le_trans (neg_abs_le b') hx_mem.1),
          le_trans hx_mem.2 (le_trans (le_abs_self B) (le_max_right |b'| |B|))⟩
      have hdiff_eq : (P T).eval x - (TauCeti.hermiteℝ K).eval x =
          ∑ m ∈ Finset.range K, ((P T).coeff m - (TauCeti.hermiteℝ K).coeff m) * x ^ m := by
        rw [monic_eval_eq_sum_range_add_pow (hmonic T hT) (hdeg T hT) x,
          monic_eval_eq_sum_range_add_pow (monic_hermiteℝ K) (natDegree_hermiteℝ K) x,
          add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hdiff_le : |(P T).eval x - (TauCeti.hermiteℝ K).eval x| ≤
          ∑ m ∈ Finset.range K, |(P T).coeff m - (TauCeti.hermiteℝ K).coeff m| * M ^ m := by
        rw [hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_abs m) (abs_nonneg _)
      have hPT_pos : 0 < (P T).eval x := by
        have := (abs_le.mp (hdiff_le.trans (le_of_lt herrT))).1; linarith
      rw [mem_realRoots_iff.mp hx] at hPT_pos; exact lt_irrefl 0 hPT_pos
    exact lt_of_le_of_lt hle_b' hb'_lt

end Papers.arxiv_2506_16253
