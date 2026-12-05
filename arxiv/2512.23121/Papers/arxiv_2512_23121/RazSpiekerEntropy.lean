module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sum Information Theory Toolkit for `arxiv-2512.23121`

This module develops a self-contained elementary finite-sum information theory toolkit used in our
unconditional proof of Lemma 4.2 (`lem:raz_spieker`, Raz & Spieker 1995):

* `finEntropy` and `finKL`: natural-logarithm Shannon entropy and Kullback–Leibler divergence on
  finite types.
* Uniform chain rule (`log_card_eq_finEntropy_add_cond`), subset entropy bound
  (`finEntropy_subset_bound`), log-sum inequality (`log_sum_ineq`), and finite-sum Pinsker's
  inequality (`finPinsker`).
-/

public section

namespace Papers.arxiv_2512_23121

open Finset

/-- Natural-logarithm Shannon entropy of a real-valued weight function `p` on a finite type. -/
noncomputable def finEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, -(p x * Real.log (p x))

/-- Natural-logarithm Kullback–Leibler divergence `∑ x, p x * log (p x / q x)`. -/
noncomputable def finKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.log (p x / q x)

lemma finEntropy_eq_sum {α : Type*} [Fintype α] (p : α → ℝ) :
    finEntropy p = ∑ x : α, -(p x * Real.log (p x)) := by rfl

lemma finKL_eq_sum {α : Type*} [Fintype α] (p q : α → ℝ) :
    finKL p q = ∑ x : α, p x * Real.log (p x / q x) := by rfl

lemma finEntropy_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) :
    finEntropy (p ∘ e) = finEntropy p := by
  simp only [finEntropy, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma finKL_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : β → ℝ) :
    finKL (p ∘ e) (q ∘ e) = finKL p q := by
  simp only [finKL, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma finEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) : 0 ≤ finEntropy p := by
  rw [finEntropy]
  refine Finset.sum_nonneg fun x _ => ?_
  have hle : p x ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
  by_cases hx : p x = 0
  · simp [hx]
  · have hpos : 0 < p x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
    have hlog : Real.log (p x) ≤ 0 := Real.log_nonpos hpos.le hle
    nlinarith

lemma finKL_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, p x = ∑ x, q x) (hac : ∀ x, p x ≠ 0 → 0 < q x) :
    0 ≤ finKL p q := by
  rw [finKL]
  have hterm : ∀ x : α, p x - q x ≤ p x * Real.log (p x / q x) := by
    intro x
    by_cases hx : p x = 0
    · simp only [hx, zero_sub, zero_mul, Left.neg_nonpos_iff]; exact hq x
    · have hpx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hqx : 0 < q x := hac x hx
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
      have hmul : p x * Real.log (q x / p x) ≤ q x - p x := by
        have h1 := mul_le_mul_of_nonneg_left hlog hpx.le
        have h2 : p x * (q x / p x - 1) = q x - p x := by field_simp
        linarith
      have hinv : Real.log (p x / q x) = -Real.log (q x / p x) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      linarith
  have hle : ∑ x : α, (p x - q x) ≤ ∑ x : α, p x * Real.log (p x / q x) :=
    Finset.sum_le_sum fun x _ => hterm x
  rw [Finset.sum_sub_distrib, hsum, sub_self] at hle
  exact hle

lemma finKL_eq_neg_finEntropy_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hac : ∀ x, p x ≠ 0 → 0 < q x) :
    finKL p q = -finEntropy p - ∑ x, p x * Real.log (q x) := by
  rw [finKL, finEntropy, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hpx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
    have hqx : 0 < q x := hac x hx
    rw [Real.log_div hpx.ne' hqx.ne']
    ring

lemma finEntropy_le_log_support {α : Type*} [Fintype α] {p : α → ℝ} {S : Finset α}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (hsupp : ∀ x, x ∉ S → p x = 0)
    (hS : S.Nonempty) : finEntropy p ≤ Real.log (S.card : ℝ) := by
  classical
  let q : α → ℝ := fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hq_nn : ∀ x, 0 ≤ q x := fun x => by dsimp only [q]; split_ifs <;> positivity
  have hq_sum : ∑ x, q x = 1 := by
    simp only [q, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hSpos.ne'
  have hac : ∀ x, p x ≠ 0 → 0 < q x := by
    intro x hx
    have hxS : x ∈ S := by by_contra h; exact hx (hsupp x h)
    simp only [q, hxS, ↓reduceIte]; positivity
  have hkl := finKL_nonneg hp hq_nn (hsum.trans hq_sum.symm) hac
  rw [finKL_eq_neg_finEntropy_sub hp hac] at hkl
  have hqlog : ∑ x, p x * Real.log (q x) = -Real.log (S.card : ℝ) := by
    calc ∑ x, p x * Real.log (q x)
        = ∑ x, p x * (-Real.log (S.card : ℝ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxS : x ∈ S
          · simp [q, hxS, Real.log_inv]
          · simp [hsupp x hxS]
      _ = (∑ x, p x) * (-Real.log (S.card : ℝ)) := (Finset.sum_mul ..).symm
      _ = -Real.log (S.card : ℝ) := by rw [hsum, one_mul]
  linarith

lemma finEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    finEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  simpa using finEntropy_le_log_support hp hsum (fun _ h => (h (Finset.mem_univ _)).elim)
    Finset.univ_nonempty

lemma finEntropy_uniform {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) :
    finEntropy (fun x : α => if x ∈ S then (S.card : ℝ)⁻¹ else 0) = Real.log (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [finEntropy]
  have hsum : ∑ x : α, -((if x ∈ S then (S.card : ℝ)⁻¹ else 0) *
      Real.log (if x ∈ S then (S.card : ℝ)⁻¹ else 0)) =
      ∑ x ∈ S, (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [hx, Real.log_inv]
    · intro x _ hx; simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul]

/-- Exact chain rule for the uniform distribution on a nonempty `Finset S` pushed along `f`. -/
lemma log_card_eq_finEntropy_add_cond {α β : Type*} [Fintype β] [DecidableEq β]
    {S : Finset α} (hS : S.Nonempty) (f : α → β) :
    let pf : β → ℝ := fun b => ((S.filter fun a => f a = b).card : ℝ) / (S.card : ℝ)
    Real.log (S.card : ℝ) =
      finEntropy pf + ∑ b : β, pf b * Real.log ((S.filter fun a => f a = b).card : ℝ) := by
  intro pf
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_pf : ∑ b : β, pf b = 1 := by
    simp only [pf, ← Finset.sum_div]
    have hcard : ∑ b : β, (S.filter fun a => f a = b).card = S.card := by
      simpa using Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
        (f := f) (fun _ _ => Finset.mem_univ _) |>.symm
    rw [← Nat.cast_sum, hcard, div_self hSpos.ne']
  rw [finEntropy, ← Finset.sum_add_distrib]
  have hterm : ∀ b : β,
      -(pf b * Real.log (pf b)) + pf b * Real.log ((S.filter fun a => f a = b).card : ℝ) =
        pf b * Real.log (S.card : ℝ) := by
    intro b
    by_cases hb : (S.filter fun a => f a = b).card = 0
    · simp [pf, hb]
    · have hbpos : (0 : ℝ) < ((S.filter fun a => f a = b).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      dsimp only [pf]
      rw [Real.log_div hbpos.ne' hSpos.ne']
      ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.sum_mul, hsum_pf, one_mul]

/-- Subset entropy bound: for any probability distribution `p` on a nonempty finite type `α` and
any `S : Finset α` with total mass `q = ∑ x ∈ S, p x`,
`finEntropy p ≤ 1 + q * log |S| + (1 - q) * log |α|`. -/
lemma finEntropy_subset_bound {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (S : Finset α) :
    let q : ℝ := ∑ x ∈ S, p x
    finEntropy p ≤ 1 + q * Real.log (S.card : ℝ) + (1 - q) * Real.log (Fintype.card α : ℝ) := by
  classical
  intro q
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun x _ => hp x
  have hq_le : q ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => hp x
  have h1mq_eq : 1 - q = ∑ x ∈ Sᶜ, p x := by
    have hadd := Finset.sum_add_sum_compl S p
    linarith
  by_cases hq0 : q = 0
  · have hle := finEntropy_le_log_card hp hsum
    rw [hq0]; linarith
  · by_cases hq1 : q = 1
    · have hS_ne : S.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have hq_zero : q = 0 := by dsimp only [q]; rw [hem, Finset.sum_empty]
        linarith
      have hsupp : ∀ x, x ∉ S → p x = 0 := by
        intro x hx
        have hsum_c : ∑ y ∈ Sᶜ, p y = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hp y).mp hsum_c x
          (Finset.mem_compl.mpr hx)
      have hle := finEntropy_le_log_support hp hsum hsupp hS_ne
      rw [hq1]; linarith
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have h1mq_pos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq_le hq1)
      have hS_ne : S.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have hq_zero : q = 0 := by dsimp only [q]; rw [hem, Finset.sum_empty]
        exact hq0 hq_zero
      let p1 : α → ℝ := fun x => if x ∈ S then p x / q else 0
      let p2 : α → ℝ := fun x => if x ∈ Sᶜ then p x / (1 - q) else 0
      have hp1_nn : ∀ x, 0 ≤ p1 x := fun x => by
        dsimp only [p1]; split_ifs
        · exact div_nonneg (hp x) hq_pos.le
        · exact le_rfl
      have hp1_sum : ∑ x, p1 x = 1 := by
        simp only [p1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
        exact div_self hq_pos.ne'
      have hp2_nn : ∀ x, 0 ≤ p2 x := fun x => by
        dsimp only [p2]; split_ifs
        · exact div_nonneg (hp x) h1mq_pos.le
        · exact le_rfl
      have hp2_sum : ∑ x, p2 x = 1 := by
        simp only [p2, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← h1mq_eq]
        exact div_self h1mq_pos.ne'
      have hH1 : finEntropy p1 ≤ Real.log (S.card : ℝ) :=
        finEntropy_le_log_support hp1_nn hp1_sum (fun x hx => by simp [p1, hx]) hS_ne
      have hH2 : finEntropy p2 ≤ Real.log (Fintype.card α : ℝ) :=
        finEntropy_le_log_card hp2_nn hp2_sum
      have hbin : -(q * Real.log q) + -((1 - q) * Real.log (1 - q)) ≤ 1 := by
        let pb : Bool → ℝ := fun b => if b then q else 1 - q
        have hpb_nn : ∀ b, 0 ≤ pb b := fun b => by cases b <;> simp [pb, hq_pos.le, h1mq_pos.le]
        have hpb_sum : ∑ b : Bool, pb b = 1 := by simp [pb]
        have hle := finEntropy_le_log_card hpb_nn hpb_sum
        have hcb : (Fintype.card Bool : ℝ) = 2 := by norm_num
        rw [hcb] at hle
        simp only [finEntropy, Fintype.sum_bool, pb, ↓reduceIte, Bool.false_eq_true] at hle
        linarith [Real.log_two_lt_d9]
      have hsplit1 : ∑ x ∈ S, -(p x * Real.log (p x)) =
          q * finEntropy p1 - q * Real.log q := by
        have h1 : finEntropy p1 = ∑ x ∈ S, -(p x / q * Real.log (p x / q)) := by
          rw [finEntropy, ← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun x hx => by simp only [p1, hx, ↓reduceIte]
          · intro x _ hx; simp only [p1, hx, ↓reduceIte, zero_mul, neg_zero]
        rw [h1, Finset.mul_sum]
        have h2 : ∑ x ∈ S, q * -(p x / q * Real.log (p x / q)) =
            ∑ x ∈ S, (-(p x * Real.log (p x)) + p x * Real.log q) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : p x = 0
          · simp [hx]
          · have hpx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
            rw [Real.log_div hpx.ne' hq_pos.ne']
            field_simp [hq_pos.ne']
            ring
        rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
        change _ = _ + q * Real.log q - q * Real.log q
        ring
      have hsplit2 : ∑ x ∈ Sᶜ, -(p x * Real.log (p x)) =
          (1 - q) * finEntropy p2 - (1 - q) * Real.log (1 - q) := by
        have h1 : finEntropy p2 = ∑ x ∈ Sᶜ, -(p x / (1 - q) * Real.log (p x / (1 - q))) := by
          rw [finEntropy, ← Finset.sum_subset (Finset.subset_univ Sᶜ)]
          · refine Finset.sum_congr rfl fun x hx => by simp only [p2, hx, ↓reduceIte]
          · intro x _ hx; simp only [p2, hx, ↓reduceIte, zero_mul, neg_zero]
        rw [h1, Finset.mul_sum]
        have h2 : ∑ x ∈ Sᶜ, (1 - q) * -(p x / (1 - q) * Real.log (p x / (1 - q))) =
            ∑ x ∈ Sᶜ, (-(p x * Real.log (p x)) + p x * Real.log (1 - q)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : p x = 0
          · simp [hx]
          · have hpx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
            rw [Real.log_div hpx.ne' h1mq_pos.ne']
            field_simp [h1mq_pos.ne']
            ring
        rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← h1mq_eq]
        ring
      have htot : finEntropy p =
          (∑ x ∈ S, -(p x * Real.log (p x))) + ∑ x ∈ Sᶜ, -(p x * Real.log (p x)) :=
        (Finset.sum_add_sum_compl S fun x => -(p x * Real.log (p x))).symm
      rw [htot, hsplit1, hsplit2]
      nlinarith

/-- Binary Pinsker inequality on `(0, 1) × (0, 1)`:
`2 * (a - b)^2 ≤ a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))`. -/
private lemma binary_pinsker_interior {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  let g : ℝ → ℝ := fun t =>
    t * Real.log (t / b) + (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2
  let g' : ℝ → ℝ := fun t =>
    Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
  have hdg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have h1mb : 0 < 1 - b := sub_pos.mpr hb1
    have hdlog1 : HasDerivAt (fun x => Real.log (x / b)) (t⁻¹) t := by
      have h := ((hasDerivAt_id' t).div_const b).log (div_pos ht0 hb0).ne'
      convert h using 1
      field_simp [ht0.ne', hb0.ne']
    have h1 : HasDerivAt (fun x => x * Real.log (x / b)) (Real.log (t / b) + 1) t := by
      have h := (hasDerivAt_id' t).mul hdlog1
      convert h using 1
      field_simp [ht0.ne']
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hdlog2 : HasDerivAt (fun x => Real.log ((1 - x) / (1 - b))) (-(1 - t)⁻¹) t := by
      have h := (hd1.div_const (1 - b)).log (div_pos h1mt h1mb).ne'
      convert h using 1
      field_simp [h1mt.ne', h1mb.ne']
    have h2 : HasDerivAt (fun x => (1 - x) * Real.log ((1 - x) / (1 - b)))
        (-(Real.log ((1 - t) / (1 - b)) + 1)) t := by
      have h := hd1.mul hdlog2
      convert h using 1
      field_simp [h1mt.ne']
      ring
    have h3 : HasDerivAt (fun x => 2 * (x - b) ^ 2) (4 * (t - b)) t := by
      have h := (((hasDerivAt_id' t).sub_const b).pow 2).const_mul (2 : ℝ)
      convert h using 1
      ring
    have hall := (h1.add h2).sub h3
    convert hall using 1
    dsimp only [g']; ring
  have hdg' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' ((1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have h1mb : 0 < 1 - b := sub_pos.mpr hb1
    have h1 : HasDerivAt (fun x => Real.log (x / b)) (t⁻¹) t := by
      have h := ((hasDerivAt_id' t).div_const b).log (div_pos ht0 hb0).ne'
      convert h using 1
      field_simp [ht0.ne', hb0.ne']
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x => Real.log ((1 - x) / (1 - b))) (-(1 - t)⁻¹) t := by
      have h := (hd1.div_const (1 - b)).log (div_pos h1mt h1mb).ne'
      convert h using 1
      field_simp [h1mt.ne', h1mb.ne']
    have h3 : HasDerivAt (fun x => 4 * (x - b)) 4 t := by
      have h := ((hasDerivAt_id' t).sub_const b).const_mul (4 : ℝ)
      convert h using 1
      ring
    have hall := (h1.sub h2).sub h3
    convert hall using 1
    field_simp [ht0.ne', h1mt.ne']
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun t ht => (hdg' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdg' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hdg' t ht').deriv]
      exact div_nonneg (sq_nonneg _) (mul_nonneg ht'.1.le (sub_pos.mpr ht'.2).le)
  have hg_b : g b = 0 := by
    simp [g, div_self hb0.ne', div_self (sub_pos.mpr hb1).ne']
  have hg'_b : g' b = 0 := by
    simp [g', div_self hb0.ne', div_self (sub_pos.mpr hb1).ne']
  suffices hge : 0 ≤ g a by dsimp only [g] at hge; linarith
  rcases le_total b a with hba | hab
  · have hmono : MonotoneOn g (Set.Icc b a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc b a)
      · exact fun t ht => (hdg t ⟨lt_of_lt_of_le hb0 ht.1,
          lt_of_le_of_lt ht.2 ha1⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hdg t ⟨lt_of_lt_of_le hb0 (interior_subset ht).1,
          lt_of_le_of_lt (interior_subset ht).2 ha1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hb0 (interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 ha1⟩
        rw [(hdg t ht').deriv, ← hg'_b]
        exact hg'_mono ⟨hb0, hb1⟩ ht' (interior_subset ht).1
    rw [← hg_b]
    exact hmono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
  · have hanti : AntitoneOn g (Set.Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact fun t ht => (hdg t ⟨lt_of_lt_of_le ha0 ht.1,
          lt_of_le_of_lt ht.2 hb1⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hdg t ⟨lt_of_lt_of_le ha0 (interior_subset ht).1,
          lt_of_le_of_lt (interior_subset ht).2 hb1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le ha0 (interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hb1⟩
        rw [(hdg t ht').deriv, ← hg'_b]
        exact hg'_mono ht' ⟨hb0, hb1⟩ (interior_subset ht).2
    rw [← hg_b]
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma binary_pinsker_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * b ^ 2 ≤ -Real.log (1 - b) := by
  let h : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
  have hdh : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h ((1 - 2 * t) ^ 2 / (1 - t)) t := by
    intro t ⟨_, ht1⟩
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hdlog : HasDerivAt (fun x => -Real.log (1 - x)) ((1 - t)⁻¹) t := by
      have h1 := (hd1.log h1mt.ne').neg
      convert h1 using 1
      field_simp [h1mt.ne']
    have hd2 : HasDerivAt (fun x => 2 * x ^ 2) (4 * t) t := by
      have h2 := ((hasDerivAt_id' t).pow 2).const_mul (2 : ℝ)
      convert h2 using 1
      ring
    have hall := hdlog.sub hd2
    convert hall using 1
    field_simp [h1mt.ne']; ring
  have hmono : MonotoneOn h (Set.Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    · exact fun t ht => (hdh t ⟨ht.1, lt_of_le_of_lt ht.2 hb1⟩).continuousAt.continuousWithinAt
    · exact fun t ht => (hdh t ⟨(interior_subset ht).1,
        lt_of_le_of_lt (interior_subset ht).2 hb1⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hb1⟩
      rw [(hdh t ht').deriv]
      exact div_nonneg (sq_nonneg _) (sub_pos.mpr ht'.2).le
  have h0 : h 0 = 0 := by simp [h]
  have hle : h 0 ≤ h b := hmono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  dsimp only [h] at h0 hle
  linarith

private lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hac1 : a ≠ 0 → 0 < b) (hac2 : a ≠ 1 → b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  by_cases ha_eq0 : a = 0
  · subst ha_eq0
    have hb1' : b < 1 := hac2 (by norm_num)
    simpa [Real.log_inv] using binary_pinsker_zero hb0 hb1'
  · by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hb0' : 0 < b := hac1 (by norm_num)
      have h := binary_pinsker_zero (b := 1 - b) (by linarith) (by linarith)
      have heq : 1 - (1 - b) = b := by ring
      rw [heq] at h
      simpa [Real.log_inv] using h
    · exact binary_pinsker_interior (lt_of_le_of_ne ha0 (Ne.symm ha_eq0))
        (lt_of_le_of_ne ha1 ha_eq1) (hac1 ha_eq0) (hac2 ha_eq1)

/-- Log-sum inequality on any `Finset S`. -/
lemma log_sum_ineq {α : Type*} (S : Finset α) {p q : α → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hac : ∀ x ∈ S, p x ≠ 0 → 0 < q x) :
    (∑ x ∈ S, p x) * Real.log ((∑ x ∈ S, p x) / (∑ x ∈ S, q x)) ≤
      ∑ x ∈ S, p x * Real.log (p x / q x) := by
  set P := ∑ x ∈ S, p x
  set Q := ∑ x ∈ S, q x
  have hP_nn : 0 ≤ P := Finset.sum_nonneg hp
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg hq
  by_cases hP0 : P = 0
  · have hp0 : ∀ x ∈ S, p x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0
    rw [hP0, zero_mul]
    rw [Finset.sum_eq_zero fun x hx => by simp [hp0 x hx]]
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
    have hQ_pos : 0 < Q := by
      have hex : ∃ x ∈ S, p x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hP0 (Finset.sum_eq_zero hall)
      obtain ⟨x₀, hx₀, hp₀⟩ := hex
      exact lt_of_lt_of_le (hac x₀ hx₀ hp₀) (Finset.single_le_sum hq hx₀)
    let p' : S → ℝ := fun x => p x.1 / P
    let q' : S → ℝ := fun x => q x.1 / Q
    have hp'_nn : ∀ x : S, 0 ≤ p' x := fun x => div_nonneg (hp x.1 x.2) hP_pos.le
    have hq'_nn : ∀ x : S, 0 ≤ q' x := fun x => div_nonneg (hq x.1 x.2) hQ_pos.le
    have hp'_sum : ∑ x : S, p' x = 1 := by
      simp only [p', ← Finset.sum_div, Finset.sum_coe_sort]
      exact div_self hP_pos.ne'
    have hq'_sum : ∑ x : S, q' x = 1 := by
      simp only [q', ← Finset.sum_div, Finset.sum_coe_sort]
      exact div_self hQ_pos.ne'
    have hac' : ∀ x : S, p' x ≠ 0 → 0 < q' x := by
      intro x hx
      have hpx : p x.1 ≠ 0 := fun h => hx (by simp [p', h])
      exact div_pos (hac x.1 x.2 hpx) hQ_pos
    have hkl := finKL_nonneg hp'_nn hq'_nn (hp'_sum.trans hq'_sum.symm) hac'
    have hmul := mul_nonneg hP_pos.le hkl
    rw [finKL, Finset.mul_sum] at hmul
    have hexpand : ∑ x : S, P * (p' x * Real.log (p' x / q' x)) =
        (∑ x ∈ S, p x * Real.log (p x / q x)) - P * Real.log (P / Q) := by
      rw [← Finset.sum_coe_sort S]
      have h1 : ∑ x : S, P * (p' x * Real.log (p' x / q' x)) =
          ∑ x : S, (p x.1 * Real.log (p x.1 / q x.1) - p x.1 * Real.log (P / Q)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hpx : p x.1 = 0
        · simp [p', hpx]
        · have hpx_pos : 0 < p x.1 := lt_of_le_of_ne (hp x.1 x.2) (Ne.symm hpx)
          have hqx_pos : 0 < q x.1 := hac x.1 x.2 hpx
          dsimp only [p', q']
          have hdiv : p x.1 / P / (q x.1 / Q) = (p x.1 / q x.1) / (P / Q) := by
            field_simp [hP_pos.ne', hQ_pos.ne', hqx_pos.ne']
          rw [hdiv, Real.log_div (div_pos hpx_pos hqx_pos).ne' (div_pos hP_pos hQ_pos).ne']
          field_simp [hP_pos.ne']
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_coe_sort]
    linarith

/-- Finite-sum Pinsker's inequality: `(∑ x, |p x - q x|)^2 ≤ 2 * finKL p q`. -/
theorem finPinsker {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x, p x = 1) (hq_sum : ∑ x, q x = 1)
    (hac : ∀ x, p x ≠ 0 → 0 < q x) :
    (∑ x : α, |p x - q x|) ^ 2 ≤ 2 * finKL p q := by
  classical
  let S : Finset α := Finset.univ.filter fun x => q x ≤ p x
  set a := ∑ x ∈ S, p x
  set b := ∑ x ∈ S, q x
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => hp x
  have ha1 : a ≤ 1 := by
    rw [← hp_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => hp x
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hq x
  have hb1 : b ≤ 1 := by
    rw [← hq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => hq x
  have h1ma : 1 - a = ∑ x ∈ Sᶜ, p x := by
    have := Finset.sum_add_sum_compl S p; linarith
  have h1mb : 1 - b = ∑ x ∈ Sᶜ, q x := by
    have := Finset.sum_add_sum_compl S q; linarith
  have hac1 : a ≠ 0 → 0 < b := by
    intro ha
    have hex : ∃ x ∈ S, p x ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (Finset.sum_eq_zero hall)
    obtain ⟨x₀, hx₀, hp₀⟩ := hex
    exact lt_of_lt_of_le (hac x₀ hp₀) (Finset.single_le_sum (fun x _ => hq x) hx₀)
  have hac2 : a ≠ 1 → b < 1 := by
    intro ha
    have h1ma_ne : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have hex : ∃ x ∈ Sᶜ, p x ≠ 0 := by
      by_contra hall; push Not at hall
      rw [h1ma] at h1ma_ne; exact h1ma_ne (Finset.sum_eq_zero hall)
    obtain ⟨x₀, hx₀, hp₀⟩ := hex
    have hpos : 0 < 1 - b := by
      rw [h1mb]
      exact lt_of_lt_of_le (hac x₀ hp₀) (Finset.single_le_sum (fun x _ => hq x) hx₀)
    linarith
  have htv : ∑ x : α, |p x - q x| = 2 * (a - b) := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ x ∈ S, |p x - q x| = a - b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hle : q x ≤ p x := (Finset.mem_filter.mp hx).2
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have h2 : ∑ x ∈ Sᶜ, |p x - q x| = (1 - b) - (1 - a) := by
      rw [h1mb, h1ma, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hlt : p x < q x := not_le.mp fun h =>
        (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [h1, h2]; ring
  have hls1 := log_sum_ineq S (fun x _ => hp x) (fun x _ => hq x) (fun x _ => hac x)
  have hls2 := log_sum_ineq Sᶜ (fun x _ => hp x) (fun x _ => hq x) (fun x _ => hac x)
  rw [← h1ma, ← h1mb] at hls2
  have hkl_split : finKL p q =
      (∑ x ∈ S, p x * Real.log (p x / q x)) + ∑ x ∈ Sᶜ, p x * Real.log (p x / q x) :=
    (Finset.sum_add_sum_compl S fun x => p x * Real.log (p x / q x)).symm
  have hbp := binary_pinsker ha0 ha1 hb0 hb1 hac1 hac2
  rw [htv, hkl_split]
  nlinarith

/-- Chain rule for the joint pushforward of the uniform distribution on a nonempty `Finset A`
under `(f, g) : α → β × γ`. -/
lemma finEntropy_push_pair {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {A : Finset α} (hA : A.Nonempty) (f : α → β) (g : α → γ) :
    let pfg : β × γ → ℝ := fun x =>
      ((A.filter fun a => f a = x.1 ∧ g a = x.2).card : ℝ) / (A.card : ℝ)
    let pf : β → ℝ := fun b => ((A.filter fun a => f a = b).card : ℝ) / (A.card : ℝ)
    let pg : β → γ → ℝ := fun b c =>
      (((A.filter fun a => f a = b).filter fun a => g a = c).card : ℝ) /
        ((A.filter fun a => f a = b).card : ℝ)
    finEntropy pfg = finEntropy pf + ∑ b : β, pf b * finEntropy (pg b) := by
  intro pfg pf pg
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [finEntropy, Fintype.sum_prod_type, finEntropy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  set Ab := A.filter fun a => f a = b
  by_cases hAb0 : Ab.card = 0
  · have hpf0 : pf b = 0 := by simp [pf, Ab, hAb0]
    have hpfg0 : ∀ c : γ, pfg (b, c) = 0 := by
      intro c
      have hcard0 : (A.filter fun a => f a = b ∧ g a = c).card = 0 := by
        have hsub : (A.filter fun a => f a = b ∧ g a = c) ⊆ Ab := fun a ha => by
          simp only [Finset.mem_filter] at ha
          exact Finset.mem_filter.mpr ⟨ha.1, ha.2.1⟩
        exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans hAb0.le)
      simp [pfg, hcard0]
    simp [hpf0, hpfg0]
  · have hAb_pos : (0 : ℝ) < (Ab.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAb0)
    have hpf_pos : 0 < pf b := div_pos hAb_pos hApos
    have hsum_pg : ∑ c : γ, pg b c = 1 := by
      simp only [pg, ← Finset.sum_div]
      have hcard : ∑ c : γ, (Ab.filter fun a => g a = c).card = Ab.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (s := Ab) (t := Finset.univ)
          (f := g) (fun _ _ => Finset.mem_univ _)).symm
      change (∑ c : γ, ((Ab.filter fun a => g a = c).card : ℝ)) / (Ab.card : ℝ) = 1
      rw [← Nat.cast_sum, hcard, div_self hAb_pos.ne']
    have hterm : ∀ c : γ, -(pfg (b, c) * Real.log (pfg (b, c))) =
        -(pf b * Real.log (pf b)) * pg b c + pf b * -(pg b c * Real.log (pg b c)) := by
      intro c
      have hfilt : (A.filter fun a => f a = b ∧ g a = c) = Ab.filter fun a => g a = c := by
        ext a; simp only [Ab, Finset.mem_filter, and_assoc]
      have hfac : pfg (b, c) = pf b * pg b c := by
        dsimp only [pfg, pf, pg]
        rw [hfilt]
        change ((Ab.filter fun a => g a = c).card : ℝ) / (A.card : ℝ) =
          (Ab.card : ℝ) / (A.card : ℝ) *
            (((Ab.filter fun a => g a = c).card : ℝ) / (Ab.card : ℝ))
        field_simp [hAb_pos.ne', hApos.ne']
      rw [hfac]
      by_cases hc : pg b c = 0
      · simp [hc]
      · have hpg_pos : 0 < pg b c := by
          have hnn : 0 ≤ pg b c := by dsimp only [pg]; positivity
          exact lt_of_le_of_ne hnn (Ne.symm hc)
        rw [Real.log_mul hpf_pos.ne' hpg_pos.ne']
        ring
    rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_pg, mul_one, ← Finset.mul_sum, finEntropy]

/-- Strong subadditivity of finite-sum Shannon entropy: for any joint probability distribution `p`
on `α × β × γ`, `H(A, B, C) + H(B) ≤ H(A, B) + H(B, C)`. -/
lemma finEntropy_strong_subadd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β × γ → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    let pAB : α × β → ℝ := fun x => ∑ c : γ, p (x.1, x.2, c)
    let pBC : β × γ → ℝ := fun x => ∑ a : α, p (a, x.1, x.2)
    let pB : β → ℝ := fun b => ∑ a : α, ∑ c : γ, p (a, b, c)
    finEntropy p + finEntropy pB ≤ finEntropy pAB + finEntropy pBC := by
  intro pAB pBC pB
  have hpAB_nn : ∀ x, 0 ≤ pAB x := fun _ => Finset.sum_nonneg fun _ _ => hp _
  have hpBC_nn : ∀ x, 0 ≤ pBC x := fun _ => Finset.sum_nonneg fun _ _ => hp _
  have hpB_nn : ∀ b, 0 ≤ pB b := fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hp _
  have hpB_sum : ∑ b : β, pB b = 1 := by
    rw [← hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  let q : α × β × γ → ℝ := fun x =>
    if pB x.2.1 = 0 then 0 else pAB (x.1, x.2.1) * pBC (x.2.1, x.2.2) / pB x.2.1
  have hq_nn : ∀ x, 0 ≤ q x := fun x => by
    dsimp only [q]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hpAB_nn _) (hpBC_nn _)) (hpB_nn _)
  have hq_sum : ∑ x, q x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc ∑ b : β, ∑ a : α, ∑ c : γ, q (a, b, c)
        = ∑ b : β, pB b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : pB b = 0
          · simp [q, hb]
          · simp only [q, hb, ↓reduceIte]
            have h1 : ∑ a : α, ∑ c : γ, pAB (a, b) * pBC (b, c) / pB b =
                (∑ a : α, pAB (a, b)) * (∑ c : γ, pBC (b, c)) / pB b := by
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
            rw [h1]
            have hA : ∑ a : α, pAB (a, b) = pB b := rfl
            have hC : ∑ c : γ, pBC (b, c) = pB b := by
              dsimp only [pBC, pB]; exact Finset.sum_comm
            rw [hA, hC, mul_div_cancel_right₀ _ hb]
      _ = 1 := hpB_sum
  have hac : ∀ x, p x ≠ 0 → 0 < q x := by
    intro ⟨a, b, c⟩ hx
    have hpx : 0 < p (a, b, c) := lt_of_le_of_ne (hp _) (Ne.symm hx)
    have hAB_pos : 0 < pAB (a, b) :=
      lt_of_lt_of_le hpx (Finset.single_le_sum (fun c' _ => hp (a, b, c')) (Finset.mem_univ c))
    have hBC_pos : 0 < pBC (b, c) :=
      lt_of_lt_of_le hpx (Finset.single_le_sum (fun a' _ => hp (a', b, c)) (Finset.mem_univ a))
    have hB_pos : 0 < pB b :=
      lt_of_lt_of_le hAB_pos (Finset.single_le_sum (fun a' _ => hpAB_nn (a',
        b)) (Finset.mem_univ a))
    simp only [q, hB_pos.ne', ↓reduceIte]
    exact div_pos (mul_pos hAB_pos hBC_pos) hB_pos
  have hkl := finKL_nonneg hp hq_nn (hsum.trans hq_sum.symm) hac
  rw [finKL_eq_neg_finEntropy_sub hp hac] at hkl
  have hlog_q : ∑ x, p x * Real.log (q x) =
      -finEntropy pAB - finEntropy pBC + finEntropy pB := by
    have hterm : ∀ x : α × β × γ, p x * Real.log (q x) =
        p x * Real.log (pAB (x.1, x.2.1)) + p x * Real.log (pBC (x.2.1, x.2.2)) -
          p x * Real.log (pB x.2.1) := by
      intro ⟨a, b, c⟩
      by_cases hx : p (a, b, c) = 0
      · simp [hx]
      · have hpx : 0 < p (a, b, c) := lt_of_le_of_ne (hp _) (Ne.symm hx)
        have hAB_pos : 0 < pAB (a, b) :=
          lt_of_lt_of_le hpx (Finset.single_le_sum (fun c' _ => hp (a, b, c')) (Finset.mem_univ c))
        have hBC_pos : 0 < pBC (b, c) :=
          lt_of_lt_of_le hpx (Finset.single_le_sum (fun a' _ => hp (a', b, c)) (Finset.mem_univ a))
        have hB_pos : 0 < pB b :=
          lt_of_lt_of_le hAB_pos (Finset.single_le_sum (fun a' _ => hpAB_nn (a', b))
            (Finset.mem_univ a))
        simp only [q, hB_pos.ne', ↓reduceIte]
        rw [Real.log_div (mul_pos hAB_pos hBC_pos).ne' hB_pos.ne',
          Real.log_mul hAB_pos.ne' hBC_pos.ne']
        ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hS1 : ∑ x : α × β × γ, p x * Real.log (pAB (x.1, x.2.1)) = -finEntropy pAB := by
      rw [finEntropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, neg_neg, ← Finset.sum_mul]
      rfl
    have hS2 : ∑ x : α × β × γ, p x * Real.log (pBC (x.2.1, x.2.2)) = -finEntropy pBC := by
      rw [finEntropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.sum_prod_type, neg_neg, ← Finset.sum_mul]
      rfl
    have hS3 : ∑ x : α × β × γ, p x * Real.log (pB x.2.1) = -finEntropy pB := by
      rw [finEntropy, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [neg_neg, ← Finset.sum_mul]
      rfl
    rw [hS1, hS2, hS3]; ring
  linarith

end Papers.arxiv_2512_23121
