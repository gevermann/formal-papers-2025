module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shapley Values, Sharp Thresholds, and Threshold Minors

This module proves Lemma 3.6 (`s.positive_polynomials.tex:75-81`, Brakensiek–Guruswami–Sandeep
2021, Lemma 3.4) unconditionally under standard Lean axioms: every monotone Boolean function whose
Shapley values are all sufficiently small admits a threshold function of arbitrarily large arity as
a minor. The proof combines the Shapley integral identity (`shapleyValue_eq_integral_pivotal`),
Kalai's sharp-threshold theorem via dyadic simulation and uniform Friedgut's Junta Theorem, and
random minor rounding across coprime grids `m` and `m + 1`.

## Main results

* `shapleyValue_eq_integral_pivotal`: integral representation of the combinatorial Shapley value.
* `lemma_small_shapley_gives_threshold_minor`: Lemma 3.6 (`s.positive_polynomials.tex:75-81`).
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib.BitString Finset MeasureTheory
open scoped BigOperators

private theorem weight_le_arity {M : ℕ} (x : Fin M → Bool) : weight x ≤ M := by
  simpa [weight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin M ↦ x i = true)

private theorem bitVal_le_bitVal_of_le {a b : Bool} (h : a ≤ b) : bitVal ℝ a ≤ bitVal ℝ b := by
  cases a <;> cases b <;> simp only [bitVal]
  exacts [le_rfl, by norm_num, absurd h (by decide), le_rfl]

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, Continuous (g a)) : Continuous (fun p : ℝ ↦ ∑ a ∈ s, g a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private theorem continuous_finset_prod_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, Continuous (g a)) : Continuous (fun p : ℝ ↦ ∏ a ∈ s, g a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private theorem intervalIntegral_finset_sum_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (a b : ℝ) (hg : ∀ x ∈ s, IntervalIntegrable (g x) volume a b) :
    (∫ p in a..b, ∑ x ∈ s, g x p) = ∑ x ∈ s, ∫ p in a..b, g x p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsum : IntervalIntegrable (fun p ↦ ∑ y ∈ s, g y p) volume a b :=
      (funext fun p ↦ Finset.sum_apply p s g) ▸
        IntervalIntegrable.sum s fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
    rw [intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s)) hsum,
      ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)]

private theorem continuous_bernoulliAverage {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    Continuous (fun p : ℝ ↦ bernoulliAverage p g) := by
  unfold bernoulliAverage bernoulliWeight
  refine continuous_finset_sum_real _ _ fun x _ ↦
    (continuous_finset_prod_real _ _ fun i _ ↦ ?_).mul continuous_const
  cases x i
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_const.sub continuous_id
  · simp only [↓reduceIte]; exact continuous_id

private theorem bernoulliAverage_bitVal_mono_p {n : ℕ} {g : (Fin n → Bool) → Bool}
    (hg : Monotone g) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    bernoulliAverage u (fun x ↦ bitVal ℝ (g x)) ≤
      bernoulliAverage v (fun x ↦ bitVal ℝ (g x)) := by
  have hanti : Antitone (fun x : Fin n → Bool ↦ -bitVal ℝ (g x)) := fun x y hxy ↦
    neg_le_neg (bitVal_le_bitVal_of_le (hg hxy))
  have h := bernoulliAverage_le_bernoulliAverage_of_antitone hanti hu huv hv
  have hneg : ∀ q : ℝ, bernoulliAverage q (fun x ↦ -bitVal ℝ (g x)) =
      -bernoulliAverage q (fun x ↦ bitVal ℝ (g x)) := fun q ↦ by
    simpa using bernoulliAverage_const_mul q (-1) (fun x ↦ bitVal ℝ (g x))
  rw [hneg u, hneg v] at h
  linarith

/-! ### Part 1: Beta Integral and Shapley Integral Formula -/

private theorem integral_pow_mul_one_sub_pow (a : ℕ) :
    ∀ b : ℕ, ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ) := by
  intro b
  induction b generalizing a with
  | zero =>
    have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (p ^ a) p := by
      intro p _
      have h1 := (hasDerivAt_pow (a + 1) p).div_const ((a + 1 : ℕ) : ℝ)
      have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel] at h1
      convert h1 using 1
      field_simp [hne]
    have hcont : Continuous (fun p : ℝ ↦ p ^ a) := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero] at hint ⊢
    rw [hint, one_pow, zero_pow (Nat.succ_ne_zero a), zero_div, sub_zero, Nat.factorial_succ]
    push_cast
    have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    field_simp [hfa]
  | succ b ih =>
    have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) * (1 - x) ^ (b + 1))
          (((a + 1 : ℕ) : ℝ) * (p ^ a * (1 - p) ^ (b + 1)) -
            ((b + 1 : ℕ) : ℝ) * (p ^ (a + 1) * (1 - p) ^ b)) p := by
      intro p _
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * p ^ a) p := by
        simpa using hasDerivAt_pow (a + 1) p
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b + 1))
          (-(((b + 1 : ℕ) : ℝ) * (1 - p) ^ b)) p := by
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := (hasDerivAt_id p).const_sub 1
        have hpow := (hasDerivAt_pow (b + 1) (1 - p)).comp p hsub
        simp only [Nat.add_sub_cancel] at hpow
        have hpow' : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b + 1))
            (((b + 1 : ℕ) : ℝ) * (1 - p) ^ b * -1) p := hpow
        convert hpow' using 1
        ring
      convert h1.mul h2 using 1
      ring
    have hcont1 : Continuous (fun p : ℝ ↦ p ^ a * (1 - p) ^ (b + 1)) := by fun_prop
    have hcont2 : Continuous (fun p : ℝ ↦ p ^ (a + 1) * (1 - p) ^ b) := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((hcont1.const_mul _).sub (hcont2.const_mul _)).intervalIntegrable 0 1)
    rw [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero,
      zero_pow (Nat.succ_ne_zero a), zero_mul, sub_zero,
      intervalIntegral.integral_sub
        ((hcont1.const_mul _).intervalIntegrable 0 1)
        ((hcont2.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hrec : ((a + 1 : ℕ) : ℝ) * (∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ (b + 1)) =
        ((b + 1 : ℕ) : ℝ) * (∫ p in (0 : ℝ)..1, p ^ (a + 1) * (1 - p) ^ b) := by linarith
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega] at hrec
    have hsol : ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ (b + 1) =
        (((b + 1 : ℕ) : ℝ) * (((a + 1).factorial * b.factorial : ℕ) : ℝ) /
          ((a + (b + 1) + 1).factorial : ℝ)) / ((a + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff ha1, mul_comm, hrec, mul_div_assoc]
    rw [hsol, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hden : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp [ha1, hden]

private theorem card_perm_prefix_eq {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      (Finset.univ.filter fun r : Fin n ↦ (σ.symm r).1 < (σ.symm i).1) = S).card =
    S.card.factorial * (n - 1 - S.card).factorial := by
  classical
  let k := S.card
  let T : Finset (Fin n) := (Finset.univ.erase i) \ S
  have hS_lt : k < n := by
    have hcard := Finset.card_le_card (Finset.subset_univ (insert i S))
    rw [Finset.card_insert_of_notMem hi, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hT_card : T.card = n - 1 - k := by
    have hSsub : S ⊆ Finset.univ.erase i := fun x hx ↦
      Finset.mem_erase.2 ⟨fun h ↦ hi (h ▸ hx), Finset.mem_univ x⟩
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have eS : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [k])).symm
  have eT : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (by simp)).symm
  let build (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin T.card)) : Equiv.Perm (Fin n) :=
    Equiv.ofBijective
      (fun j : Fin n ↦
        if hj1 : j.1 < k then (eS (p.1 ⟨j.1, hj1⟩)).1
        else if hj2 : j.1 = k then i
        else (eT (p.2 ⟨j.1 - k - 1, by omega⟩)).1)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun j₁ j₂ h ↦ by
        by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
        · simp only [h1, h2, ↓reduceDIte] at h
          have heq : (⟨j₁.1, h1⟩ : Fin k) = ⟨j₂.1, h2⟩ :=
            p.1.injective (eS.injective (Subtype.ext h))
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · simp only [h1, h2, ↓reduceDIte] at h
          have hmem : (eS (p.1 ⟨j₁.1, h1⟩)).1 ∈ S := (eS _).2
          split_ifs at h with h2'
          · exact absurd (h ▸ hmem) hi
          · exact absurd hmem (Finset.mem_sdiff.1 (h ▸ (eT _).2)).2
        · simp only [h1, h2, ↓reduceDIte] at h
          have hmem : (eS (p.1 ⟨j₂.1, h2⟩)).1 ∈ S := (eS _).2
          split_ifs at h with h1'
          · exact absurd (h.symm ▸ hmem) hi
          · exact absurd hmem (Finset.mem_sdiff.1 (h.symm ▸ (eT _).2)).2
        · simp only [h1, h2, ↓reduceDIte] at h
          by_cases h1' : j₁.1 = k <;> by_cases h2' : j₂.1 = k
          · exact Fin.ext (by omega)
          · simp only [h1', h2', ↓reduceDIte] at h
            exact absurd rfl (Finset.mem_erase.1 (Finset.mem_sdiff.1 (h ▸ (eT _).2)).1).1
          · simp only [h1', h2', ↓reduceDIte] at h
            exact absurd rfl (Finset.mem_erase.1 (Finset.mem_sdiff.1 (h.symm ▸ (eT _).2)).1).1
          · simp only [h1', h2', ↓reduceDIte] at h
            have hv := congrArg Fin.val (p.2.injective (eT.injective (Subtype.ext h)))
            dsimp only at hv; exact Fin.ext (by omega), rfl⟩)
  have hcard_prod : (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin T.card))).card =
      S.card.factorial * (n - 1 - S.card).factorial := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, hT_card]
  rw [← hcard_prod]
  refine (Finset.card_bij (fun p _ ↦ build p) ?_ ?_ ?_).symm
  · intro p _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hbuild_k : build p ⟨k, hS_lt⟩ = i := by
      change (if hk1 : k < k then _ else if hk2 : k = k then i else _) = i; simp
    have hsym_i : ((build p).symm i).1 = k :=
      congrArg Fin.val ((build p).symm_apply_eq.2 hbuild_k.symm)
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_i]
    constructor
    · intro hlt
      have hval : build p ((build p).symm r) = (eS (p.1 ⟨((build p).symm r).1, hlt⟩)).1 := by
        change (if h : ((build p).symm r).1 < k then _ else _) = _; simp [hlt]
      rw [← (build p).apply_symm_apply r, hval]; exact (eS _).2
    · intro hrS
      let j : Fin k := p.1.symm (eS.symm ⟨r, hrS⟩)
      have hbj : build p ⟨j.1, lt_trans j.2 hS_lt⟩ = r := by
        change (if h : j.1 < k then _ else _) = r; simp [j.2, j]
      rw [(build p).symm_apply_eq.2 hbj.symm]; exact j.2
  · intro p₁ _ p₂ _ heq
    refine Prod.ext (Equiv.ext fun j ↦ ?_) (Equiv.ext fun j ↦ ?_)
    · have h1 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨j.1, lt_trans j.2 hS_lt⟩) heq
      change (if h : j.1 < k then (eS (p₁.1 ⟨j.1, h⟩)).1 else _) =
        (if h : j.1 < k then (eS (p₂.1 ⟨j.1, h⟩)).1 else _) at h1
      simp only [j.2, ↓reduceDIte] at h1
      exact eS.injective (Subtype.ext h1)
    · have hj2 := j.2
      have hjlt : k + 1 + j.1 < n := by omega
      have h1 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨k + 1 + j.1, hjlt⟩) heq
      have hnot1 : ¬ k + 1 + j.1 < k := by omega
      have hnot2 : k + 1 + j.1 ≠ k := by omega
      change (if h : k + 1 + j.1 < k then _ else if h' : k + 1 + j.1 = k then _ else _) =
        (if h : k + 1 + j.1 < k then _ else if h' : k + 1 + j.1 = k then _ else _) at h1
      simp only [hnot1, hnot2, ↓reduceDIte] at h1
      have hidx : (⟨k + 1 + j.1 - k - 1, by omega⟩ : Fin T.card) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at h1
      exact eT.injective (Subtype.ext h1)
  · intro σ hσ
    have hpref : (Finset.univ.filter fun r : Fin n ↦ (σ.symm r).1 < (σ.symm i).1) = S :=
      (Finset.mem_filter.1 hσ).2
    have hsi : (σ.symm i).1 = k := by
      have hbij : (Finset.univ.filter fun r : Fin n ↦ (σ.symm r).1 < (σ.symm i).1).card =
          (Finset.univ.filter fun j : Fin n ↦ j.1 < (σ.symm i).1).card :=
        Finset.card_bij (fun r _ ↦ σ.symm r)
          (fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ _ _ h ↦ σ.symm.injective h)
          (fun j hj ↦ ⟨σ j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.1 hj).2⟩, by simp⟩)
      rw [hpref, Fin.card_filter_val_lt, min_eq_right (σ.symm i).2.le] at hbij
      exact hbij.symm
    have hmemS : ∀ j : Fin k, σ ⟨j.1, lt_trans j.2 hS_lt⟩ ∈ S := fun j ↦ by
      rw [← hpref]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hsi, j.2]⟩
    have hmemT : ∀ j : Fin T.card, σ ⟨k + 1 + j.1, by have := j.2; omega⟩ ∈ T := fun j ↦ by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro heq; have := congrArg (fun x ↦ (σ.symm x).1) heq; simp [hsi] at this; omega
      · intro hmem
        have hmem' : σ ⟨k + 1 + j.1, by have := j.2; omega⟩ ∈
            Finset.univ.filter (fun r : Fin n ↦ (σ.symm r).1 < (σ.symm i).1) := hpref.symm ▸ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          hsi] at hmem'
        omega
    let p₁ : Equiv.Perm (Fin k) := Equiv.ofBijective
      (fun j : Fin k ↦ eS.symm ⟨σ ⟨j.1, lt_trans j.2 hS_lt⟩, hmemS j⟩)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun j₁ j₂ h ↦ by
        have h1 := congrArg (fun x ↦ (eS x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        have hv := congrArg Fin.val (σ.injective h1)
        exact Fin.ext hv, rfl⟩)
    let p₂ : Equiv.Perm (Fin T.card) := Equiv.ofBijective
      (fun j : Fin T.card ↦ eT.symm ⟨σ ⟨k + 1 + j.1, by have := j.2; omega⟩, hmemT j⟩)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun j₁ j₂ h ↦ by
        have h1 := congrArg (fun x ↦ (eT x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        have hv := congrArg Fin.val (σ.injective h1)
        dsimp only at hv; exact Fin.ext (by omega), rfl⟩)
    refine ⟨(p₁, p₂), Finset.mem_univ _, Equiv.ext fun j ↦ ?_⟩
    change (if hj1 : j.1 < k then _ else if hj2 : j.1 = k then i else _) = σ j
    by_cases hj1 : j.1 < k
    · simp only [hj1, ↓reduceDIte, p₁, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    · by_cases hj2 : j.1 = k
      · rw [dite_eq_right_of_eq_false (eq_false hj1), dite_eq_left_of_eq_true (eq_true hj2)]
        have hj_eq : j = σ.symm i := Fin.ext (by omega)
        rw [hj_eq, Equiv.apply_symm_apply]
      · rw [dite_eq_right_of_eq_false (eq_false hj1), dite_eq_right_of_eq_false (eq_false hj2)]
        simp only [p₂, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
        congr 1; exact Fin.ext (by dsimp only; omega)

/-- **Shapley Integral Identity**: for every monotone Boolean function `f : (Fin n → Bool) → Bool`
and coordinate `i : Fin n`, the combinatorial Shapley value equals the integral of the `p`-biased
pivotal probability over `p ∈ [0, 1]`. -/
theorem shapleyValue_eq_integral_pivotal {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (i : Fin n) :
    shapleyValue f i =
      ∫ p in (0 : ℝ)..1,
        bernoulliAverage p (fun x : Fin n → Bool ↦
          if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) := by
  classical
  let piv (S : Finset (Fin n)) : Prop :=
    f (fun r ↦ decide (r ∈ S)) = false ∧ f (fun r ↦ decide (r ∈ insert i S)) = true
  have hber_eq : ∀ p : ℝ,
      bernoulliAverage p (fun x : Fin n → Bool ↦
        if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∉ S ∧ piv S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) := by
    intro p
    unfold bernoulliAverage
    let h (x : Fin n → Bool) : ℝ :=
      if f (Function.update x i true) ≠ f (Function.update x i false) then 1 else 0
    have hsplit : ∑ x : Fin n → Bool, bernoulliWeight p x * h x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∉ S),
          p ^ S.card * (1 - p) ^ (n - 1 - S.card) * h (fun r ↦ decide (r ∈ S)) := by
      let e : (Fin n → Bool) ≃ Bool × {S : Finset (Fin n) // i ∉ S} :=
        { toFun := fun x ↦ (x i, ⟨(Finset.univ.filter fun r ↦ x r = true).erase i,
            Finset.notMem_erase i _⟩)
          invFun := fun q r ↦ if r = i then q.1 else decide (r ∈ q.2.1)
          left_inv := fun x ↦ funext fun r ↦ by by_cases hr : r = i <;> simp [hr]
          right_inv := fun ⟨b, S, hS⟩ ↦ by
            refine Prod.ext (by simp) (Subtype.ext ?_)
            ext r; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hr : r = i
            · subst hr; simp [hS]
            · simp [hr] }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
      have hterm : ∀ S : {S : Finset (Fin n) // i ∉ S},
          ∑ b : Bool, bernoulliWeight p (e.symm (b, S)) * h (e.symm (b, S)) =
            p ^ S.1.card * (1 - p) ^ (n - 1 - S.1.card) * h (fun r ↦ decide (r ∈ S.1)) := by
        intro ⟨S, hS⟩
        have hh : ∀ b : Bool, h (e.symm (b, ⟨S, hS⟩)) = h (fun r ↦ decide (r ∈ S)) := by
          intro b
          have hu1 : Function.update (e.symm (b, ⟨S, hS⟩)) i true =
              Function.update (fun r ↦ decide (r ∈ S)) i true :=
            funext fun r ↦ by by_cases hr : r = i <;> simp [e, hr]
          have hu0 : Function.update (e.symm (b, ⟨S, hS⟩)) i false =
              Function.update (fun r ↦ decide (r ∈ S)) i false :=
            funext fun r ↦ by by_cases hr : r = i <;> simp [e, hr]
          simp only [h, hu1, hu0]
        have hw : ∀ b : Bool, bernoulliWeight p (e.symm (b, ⟨S, hS⟩)) =
            (if b then p else 1 - p) * (p ^ S.card * (1 - p) ^ (n - 1 - S.card)) := by
          intro b
          unfold bernoulliWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [show e.symm (b, ⟨S, hS⟩) i = b by simp [e]]
          congr 1
          have hSsub : S ⊆ Finset.univ.erase i := fun r hr ↦
            Finset.mem_erase.2 ⟨fun h ↦ hS (h ▸ hr), Finset.mem_univ r⟩
          rw [← Finset.prod_sdiff hSsub]
          have hp1 : ∏ r ∈ S, (if e.symm (b, ⟨S, hS⟩) r then p else 1 - p) = p ^ S.card :=
            (Finset.prod_congr rfl fun r hr ↦ by
              have hri : r ≠ i := fun h ↦ hS (h ▸ hr)
              simp [e, hri, hr]).trans (Finset.prod_const p)
          have hp2 : ∏ r ∈ Finset.univ.erase i \ S,
              (if e.symm (b, ⟨S, hS⟩) r then p else 1 - p) = (1 - p) ^ (n - 1 - S.card) := by
            calc _ = ∏ _r ∈ Finset.univ.erase i \ S, (1 - p) := Finset.prod_congr rfl fun r hr ↦ by
                    have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hr).1).1
                    simp [e, hri, (Finset.mem_sdiff.1 hr).2]
              _ = (1 - p) ^ (Finset.univ.erase i \ S).card := Finset.prod_const (1 - p)
              _ = (1 - p) ^ (n - 1 - S.card) := by
                    rw [Finset.card_sdiff_of_subset hSsub,
                      Finset.card_erase_of_mem (Finset.mem_univ i),
                      Finset.card_univ, Fintype.card_fin]
          rw [hp1, hp2, mul_comm]
        simp_rw [hh, hw, ← Finset.sum_mul, Fintype.sum_bool, ite_true, Bool.false_eq_true,
          ite_false]
        ring
      simp_rw [hterm]
      exact (Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∉ S)
        (p := fun S : Finset (Fin n) ↦ i ∉ S) (fun _ ↦ by simp)
        (fun S ↦ p ^ S.card * (1 - p) ^ (n - 1 - S.card) * h (fun r ↦ decide (r ∈ S)))).symm
    rw [hsplit]
    have hpiv_iff : ∀ S : Finset (Fin n), i ∉ S →
        (f (Function.update (fun r ↦ decide (r ∈ S)) i true) ≠
          f (Function.update (fun r ↦ decide (r ∈ S)) i false) ↔ piv S) := by
      intro S hS
      rw [show Function.update (fun r ↦ decide (r ∈ S)) i true =
            fun r ↦ decide (r ∈ insert i S) from
            funext fun r ↦ by by_cases hr : r = i <;> simp [hr],
        show Function.update (fun r ↦ decide (r ∈ S)) i false =
            fun r ↦ decide (r ∈ S) from funext fun r ↦ by by_cases hr : r = i <;> simp [hr, hS]]
      have hle : f (fun r ↦ decide (r ∈ S)) ≤ f (fun r ↦ decide (r ∈ insert i S)) :=
        hf fun r ↦ by by_cases hr : r ∈ S <;> simp [hr]
      simp only [piv]; revert hle
      cases f (fun r ↦ decide (r ∈ S)) <;> cases f (fun r ↦ decide (r ∈ insert i S)) <;> simp
    have hfil : Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∉ S ∧ piv S) =
        (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∉ S).filter piv := by ext S; simp
    conv_rhs => rw [hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    dsimp only [h]
    by_cases hp : piv S
    · have hne := (hpiv_iff S (Finset.mem_filter.1 hS).2).2 hp
      rw [ite_eq_left hne, ite_eq_left hp, mul_one]
    · have heq : ¬ f (Function.update (fun r ↦ decide (r ∈ S)) i true) ≠
          f (Function.update (fun r ↦ decide (r ∈ S)) i false) :=
        fun h' ↦ hp ((hpiv_iff S (Finset.mem_filter.1 hS).2).1 h')
      rw [ite_eq_right heq, ite_eq_right hp, mul_zero]
  simp_rw [hber_eq]
  rw [intervalIntegral_finset_sum_real
    (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∉ S ∧ piv S)
    (fun S p ↦ p ^ S.card * (1 - p) ^ (n - 1 - S.card)) 0 1 fun S _ ↦
    ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable 0 1]
  have hsum_int :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∉ S ∧ piv S),
        ∫ p in (0 : ℝ)..1, p ^ S.card * (1 - p) ^ (n - 1 - S.card) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∉ S ∧ piv S),
        ((S.card.factorial * (n - 1 - S.card).factorial : ℕ) : ℝ)) / (n.factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hiS : i ∉ S := (Finset.mem_filter.1 hS).2.1
    have hSlt : S.card < n := by
      have hcard := Finset.card_le_card (Finset.subset_univ (insert i S))
      rw [Finset.card_insert_of_notMem hiS, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rw [integral_pow_mul_one_sub_pow, show S.card + (n - 1 - S.card) + 1 = n by omega]
  rw [hsum_int, shapleyValue_eq]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      f (permPrefix σ (σ.symm i).1) = false ∧
      f (permPrefix σ ((σ.symm i).1 + 1)) = true) =
      (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∉ S ∧ piv S).biUnion fun S ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (Finset.univ.filter fun r : Fin n ↦ (σ.symm r).1 < (σ.symm i).1) = S := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    let S₀ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ (σ.symm r).1 < (σ.symm i).1
    have hpref0 : permPrefix σ (σ.symm i).1 = fun r ↦ decide (r ∈ S₀) :=
      funext fun r ↦ by simp [permPrefix_apply, S₀]
    have hpref1 : permPrefix σ ((σ.symm i).1 + 1) = fun r ↦ decide (r ∈ insert i S₀) := by
      funext r
      simp only [permPrefix_apply, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hiff : (σ.symm r).1 < (σ.symm i).1 + 1 ↔ r = i ∨ (σ.symm r).1 < (σ.symm i).1 :=
        ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.1 h).elim Or.inr fun heq ↦
            Or.inl (σ.symm.injective (Fin.ext heq)),
          fun h ↦ h.elim (fun hr ↦ by subst hr; omega) fun hlt ↦ by omega⟩
      simp [hiff]
    constructor
    · intro hp; exact ⟨S₀, ⟨by simp [S₀], by simpa only [piv, ← hpref0, ← hpref1] using hp⟩, rfl⟩
    · rintro ⟨S, ⟨_, hS⟩, hEq⟩
      have hEq' : S₀ = S := hEq; subst hEq'
      simpa only [piv, ← hpref0, ← hpref1] using hS
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S hS ↦ card_perm_prefix_eq i S (Finset.mem_filter.1 hS).2.1
  · intro S₁ _ S₂ _ hne
    exact Finset.disjoint_left.2 fun σ h1 h2 ↦
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

/-! ### Part 2: Dyadic Simulation and Uniform Friedgut Junta Reduction -/

private def binVal {s : ℕ} (u : Fin s → Bool) : ℕ :=
  ∑ j : Fin s, if u j then 2 ^ j.1 else 0

private theorem binVal_succ {s : ℕ} (u : Fin (s + 1) → Bool) :
    binVal u = (if u 0 then 1 else 0) + 2 * binVal (fun j : Fin s ↦ u j.succ) := by
  unfold binVal
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hu : u j.succ <;> simp [hu, pow_succ']

private theorem binVal_lt {s : ℕ} (u : Fin s → Bool) : binVal u < 2 ^ s := by
  induction s with
  | zero => simp [binVal]
  | succ s ih =>
    rw [binVal_succ, pow_succ']
    have := ih (fun j : Fin s ↦ u j.succ)
    cases u 0 <;> simp <;> omega

private theorem binVal_injective {s : ℕ} : Function.Injective (@binVal s) := by
  induction s with
  | zero => intro u v _; funext i; exact i.elim0
  | succ s ih =>
    intro u v h
    rw [binVal_succ, binVal_succ] at h
    have h0 : u 0 = v 0 := by cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
    have hrest := ih (by rw [h0] at h; omega :
      binVal (fun j : Fin s ↦ u j.succ) = binVal (fun j : Fin s ↦ v j.succ))
    exact funext (Fin.cases h0 fun j' ↦ congrFun hrest j')

private noncomputable def binValEquiv (s : ℕ) : (Fin s → Bool) ≃ Fin (2 ^ s) :=
  Equiv.ofBijective (fun u ↦ ⟨binVal u, binVal_lt u⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h ↦ binVal_injective (congrArg Fin.val h), by simp⟩)

private def dyadicThr {s : ℕ} (k : ℕ) (u : Fin s → Bool) : Bool :=
  decide (binVal u < k)

private theorem binVal_update_true_eq {s : ℕ} (u : Fin s → Bool) (j : Fin s) :
    binVal (Function.update u j true) = binVal (Function.update u j false) + 2 ^ j.1 := by
  unfold binVal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, zero_add]
  have hsum : ∑ i ∈ Finset.univ.erase j, (if Function.update u j true i then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if Function.update u j false i then 2 ^ i.1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsum, add_comm]

private theorem totalInfluence_dyadicThr_le {s : ℕ} (k : ℕ) :
    totalInfluence (fun u : Fin s → Bool ↦ signVal (dyadicThr k u)) ≤ 2 := by
  unfold totalInfluence
  have hcoord : ∀ j : Fin s,
      influence j (fun u : Fin s → Bool ↦ signVal (dyadicThr k u)) ≤
        2 * (2 : ℝ) ^ j.1 / (2 ^ s : ℝ) := by
    intro j
    rw [influence_signVal, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsum_eq : (∑ x : Fin s → Bool,
        if dyadicThr k (Function.update x j !x j) = dyadicThr k x then (0 : ℝ) else 1) =
        ((Finset.univ.filter fun x : Fin s → Bool ↦
          dyadicThr k (Function.update x j !x j) ≠ dyadicThr k x).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases h : dyadicThr k (Function.update x j !x j) = dyadicThr k x <;> simp [h]
    have hcard_le : (Finset.univ.filter fun x : Fin s → Bool ↦
        dyadicThr k (Function.update x j !x j) ≠ dyadicThr k x).card ≤ 2 * 2 ^ j.1 := by
      have hprop : ∀ x : Fin s → Bool,
          dyadicThr k (Function.update x j !x j) ≠ dyadicThr k x →
            binVal (Function.update x j false) < k ∧
            k ≤ binVal (Function.update x j false) + 2 ^ j.1 := by
        intro x hx
        have hne : dyadicThr k (Function.update x j false) ≠
            dyadicThr k (Function.update x j true) := by
          cases hxj : x j
          · simp only [hxj, Bool.not_false] at hx
            rw [show Function.update x j false = x from
              funext fun r ↦ by by_cases hr : r = j <;> simp [hr, hxj]]; exact hx.symm
          · simp only [hxj, Bool.not_true] at hx
            rw [show Function.update x j true = x from
              funext fun r ↦ by by_cases hr : r = j <;> simp [hr, hxj]]; exact hx
        simp only [dyadicThr, binVal_update_true_eq] at hne
        by_contra hnot
        by_cases hlt : binVal (Function.update x j false) < k
        · have hlt2 : binVal (Function.update x j false) + 2 ^ j.1 < k := by omega
          simp [hlt, hlt2] at hne
        · have hge2 : ¬ binVal (Function.update x j false) + 2 ^ j.1 < k := by
            have := Nat.two_pow_pos j.1; omega
          simp [hlt, hge2] at hne
      rw [← show Fintype.card (Bool × Fin (2 ^ j.1)) = 2 * 2 ^ j.1 by simp, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun x ↦ (x j, ⟨(k - 1 - binVal (Function.update x j false)) % 2 ^ j.1,
          Nat.mod_lt _ (by positivity)⟩))
        (fun _ _ ↦ Finset.mem_univ _) fun x hx y hy hxy ↦ ?_
      have hx' := hprop x (Finset.mem_filter.1 hx).2
      have hy' := hprop y (Finset.mem_filter.1 hy).2
      have hbit : x j = y j := congrArg Prod.fst hxy
      have hmod := congrArg (fun p : Bool × Fin (2 ^ j.1) ↦ p.2.1) hxy
      dsimp only at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      have hup := binVal_injective (by omega :
        binVal (Function.update x j false) = binVal (Function.update y j false))
      funext r
      by_cases hr : r = j
      · subst hr; exact hbit
      · have := congrFun hup r; rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    rw [hsum_eq]
    exact_mod_cast hcard_le
  calc ∑ j : Fin s, influence j (fun u : Fin s → Bool ↦ signVal (dyadicThr k u))
      ≤ ∑ j : Fin s, 2 * (2 : ℝ) ^ j.1 / (2 ^ s : ℝ) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 2 * (∑ j ∈ Finset.range s, (2 : ℝ) ^ j) / (2 ^ s : ℝ) := by
        rw [← Finset.sum_div, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2 : ℝ) ^ i) s]
    _ = 2 * ((2 : ℝ) ^ s - 1) / (2 ^ s : ℝ) := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    _ ≤ 2 := by rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ s)]; linarith

private theorem expect_dyadicLift_eq_bernoulliAverage {n s : ℕ} {k : ℕ} (hk : k ≤ 2 ^ s)
    (g : (Fin n → Bool) → ℝ) :
    (𝔼 U : Fin n × Fin s → Bool, g (fun i ↦ dyadicThr k (fun j ↦ U (i, j)))) =
      bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) g := by
  let e : (Fin n × Fin s → Bool) ≃ (Fin n → Fin (2 ^ s)) :=
    (Equiv.curry (Fin n) (Fin s) Bool).trans (Equiv.arrowCongr (Equiv.refl (Fin n)) (binValEquiv s))
  have h1 : (𝔼 U : Fin n × Fin s → Bool, g (fun i ↦ dyadicThr k (fun j ↦ U (i, j)))) =
      𝔼 m : Fin n → Fin (2 ^ s), g (fun i ↦ decide ((m i : ℕ) < k)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr e]
    congr 1; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [h1]
  simpa using expect_fin_lt_eq_bernoulliAverage (q := 2 ^ s) (a := k) (by positivity) hk g

private theorem totalInfluence_dyadicLift_le {n s : ℕ} {k : ℕ} (hk : k ≤ 2 ^ s)
    (f : (Fin n → Bool) → Bool) :
    totalInfluence (fun U : Fin n × Fin s → Bool ↦
        signVal (f (fun i ↦ dyadicThr k (fun j ↦ U (i, j))))) ≤
      2 * ∑ i : Fin n, bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
        if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) := by
  let F : (Fin n × Fin s → Bool) → Bool := fun U ↦ f (fun i ↦ dyadicThr k (fun j ↦ U (i, j)))
  unfold totalInfluence
  rw [Fintype.sum_prod_type]
  have hpair : ∀ (i : Fin n) (j : Fin s),
      influence (i, j) (fun U ↦ signVal (F U)) ≤
        bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
          if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) *
        influence j (fun u : Fin s → Bool ↦ signVal (dyadicThr k u)) := by
    intro i j
    rw [influence_signVal, influence_signVal]
    let pivF (U : Fin n × Fin s → Bool) : ℝ :=
      if f (Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i true) ≠
         f (Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i false) then 1 else 0
    let pivT (u : Fin s → Bool) : ℝ :=
      if dyadicThr k (Function.update u j !(u j)) = dyadicThr k u then 0 else 1
    have hpt : ∀ U : Fin n × Fin s → Bool,
        (if F (Function.update U (i, j) !(U (i, j))) = F U then (0 : ℝ) else 1) ≤
          pivF U * pivT (fun b ↦ U (i, b)) := by
      intro U
      by_cases hT : dyadicThr k (Function.update (fun b ↦ U (i, b)) j !(U (i, j))) =
          dyadicThr k (fun b ↦ U (i, b))
      · have harg : (fun r ↦ dyadicThr k (fun b ↦ (Function.update U (i, j) !(U (i, j))) (r, b))) =
            fun r ↦ dyadicThr k (fun b ↦ U (r, b)) := by
          funext r
          by_cases hr : r = i
          · subst hr; convert hT using 2; funext b; by_cases hb : b = j <;> simp [hb]
          · congr 1; funext b; simp [hr]
        have hFeq : F (Function.update U (i, j) !(U (i, j))) = F U := by dsimp only [F]; rw [harg]
        simp [hFeq, pivT, hT]
      · have hne_val : dyadicThr k (Function.update (fun b ↦ U (i, b)) j !(U (i, j))) =
            !(dyadicThr k (fun b ↦ U (i, b))) := by
          cases h1 : dyadicThr k (Function.update (fun b ↦ U (i, b)) j !(U (i, j))) <;>
            cases h2 : dyadicThr k (fun b ↦ U (i, b)) <;> simp_all
        have harg : (fun r ↦ dyadicThr k (fun b ↦ (Function.update U (i, j) !(U (i, j))) (r, b))) =
            Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i
              !(dyadicThr k (fun b ↦ U (i, b))) := by
          funext r
          by_cases hr : r = i
          · subst hr; simp only [Function.update_self]; rw [← hne_val]
            congr 1; funext b; by_cases hb : b = j <;> simp [hb]
          · simp only [Function.update_of_ne hr]; congr 1; funext b; simp [hr]
        by_cases hF : f (Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i true) =
            f (Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i false)
        · have hFeq : F (Function.update U (i, j) !(U (i, j))) = F U := by
            dsimp only [F]; rw [harg]
            cases hcur : dyadicThr k (fun b ↦ U (i, b))
            · have h1 : Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i false =
                  fun r ↦ dyadicThr k (fun b ↦ U (r, b)) :=
                funext fun r ↦ by by_cases hr : r = i <;> simp [hr, hcur]
              simpa [h1] using hF
            · have h1 : Function.update (fun r ↦ dyadicThr k (fun b ↦ U (r, b))) i true =
                  fun r ↦ dyadicThr k (fun b ↦ U (r, b)) :=
                funext fun r ↦ by by_cases hr : r = i <;> simp [hr, hcur]
              simpa [h1] using hF.symm
          simp [hFeq, pivF, hF]
        · simp only [pivF, pivT, hT, hF, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
          split_ifs <;> norm_num
    have hindep : (𝔼 U : Fin n × Fin s → Bool, pivF U * pivT (fun b ↦ U (i, b))) =
        (𝔼 U : Fin n × Fin s → Bool, pivF U) * (𝔼 u : Fin s → Bool, pivT u) := by
      let e : (Fin n × Fin s → Bool) ≃ (Fin s → Bool) × ({r : Fin n // r ≠ i} → Fin s → Bool) :=
        (Equiv.curry (Fin n) (Fin s) Bool).trans
          (Equiv.piSplitAt i (fun _ : Fin n ↦ Fin s → Bool))
      have hpivF_indep : ∀ (u₁ u₂ : Fin s → Bool) (rest : {r : Fin n // r ≠ i} → Fin s → Bool),
          pivF (e.symm (u₁, rest)) = pivF (e.symm (u₂, rest)) := by
        intro u₁ u₂ rest
        have harg : ∀ b : Bool,
            Function.update (fun r ↦ dyadicThr k (fun c ↦ e.symm (u₁, rest) (r, c))) i b =
            Function.update (fun r ↦ dyadicThr k (fun c ↦ e.symm (u₂, rest) (r, c))) i b := by
          intro b; funext r
          by_cases hr : r = i
          · subst hr; simp
          · simp only [Function.update_of_ne hr]; congr 1; funext c
            simp [e, Equiv.piSplitAt_symm_apply, hr]
        simp only [pivF, harg true, harg false]
      let gRest (rest : {r : Fin n // r ≠ i} → Fin s → Bool) : ℝ :=
        pivF (e.symm (fun _ ↦ false, rest))
      have hrew1 : (𝔼 U : Fin n × Fin s → Bool, pivF U * pivT (fun b ↦ U (i, b))) =
          𝔼 p : (Fin s → Bool) × ({r : Fin n // r ≠ i} → Fin s → Bool),
            gRest p.2 * pivT p.1 := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr e]
        congr 1
        refine (Fintype.sum_equiv e.symm _ _ fun p ↦ ?_).symm
        rw [show (fun b ↦ e.symm p (i, b)) = p.1 from
          funext fun b ↦ by simp [e, Equiv.piSplitAt_symm_apply]]
        exact congrArg (· * pivT p.1) (hpivF_indep p.1 (fun _ ↦ false) p.2).symm
      have hrew2 : (𝔼 U : Fin n × Fin s → Bool, pivF U) =
          𝔼 rest : {r : Fin n // r ≠ i} → Fin s → Bool, gRest rest := by
        have : (𝔼 U : Fin n × Fin s → Bool, pivF U) =
            𝔼 p : (Fin s → Bool) × ({r : Fin n // r ≠ i} → Fin s → Bool), gRest p.2 := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr e]
          congr 1
          exact (Fintype.sum_equiv e.symm _ _ fun p ↦
            (hpivF_indep p.1 (fun _ ↦ false) p.2).symm).symm
        rw [this, Fintype.expect_comp_snd]
      rw [hrew1, hrew2, Fintype.expect_prod_type]
      simp_rw [← Finset.expect_mul, ← Finset.mul_expect]
    calc (𝔼 U : Fin n × Fin s → Bool,
            if F (Function.update U (i, j) !(U (i, j))) = F U then (0 : ℝ) else 1)
        ≤ 𝔼 U : Fin n × Fin s → Bool, pivF U * pivT (fun b ↦ U (i, b)) :=
          Finset.expect_le_expect fun U _ ↦ hpt U
      _ = (𝔼 U : Fin n × Fin s → Bool, pivF U) * (𝔼 u : Fin s → Bool, pivT u) := hindep
      _ = bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
            if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) *
          𝔼 u : Fin s → Bool, pivT u := by
          congr 1
          exact expect_dyadicLift_eq_bernoulliAverage hk (fun x : Fin n → Bool ↦
            if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0)
  calc ∑ i : Fin n, ∑ j : Fin s, influence (i, j) (fun U ↦ signVal (F U))
      ≤ ∑ i : Fin n, ∑ j : Fin s,
          bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
            if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) *
          influence j (fun u : Fin s → Bool ↦ signVal (dyadicThr k u)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
    _ = (∑ i : Fin n, bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
          if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0)) *
        totalInfluence (fun u : Fin s → Bool ↦ signVal (dyadicThr k u)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, totalInfluence]
    _ ≤ (∑ i : Fin n, bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
          if f (Function.update x i true) ≠ f (Function.update x i false)
          then (1 : ℝ) else 0)) * 2 := by
        refine mul_le_mul_of_nonneg_left (totalInfluence_dyadicThr_le k)
          (Finset.sum_nonneg fun i _ ↦ ?_)
        have hp1 : (k : ℝ) / (2 ^ s : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).2 (by exact_mod_cast hk)
        simpa [bernoulliAverage_const] using bernoulliAverage_mono (by positivity) hp1
          (f := fun _ ↦ (0 : ℝ)) fun x ↦ by split_ifs <;> norm_num
    _ = 2 * ∑ i : Fin n, bernoulliAverage ((k : ℝ) / (2 ^ s : ℝ)) (fun x : Fin n → Bool ↦
          if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) :=
        mul_comm _ _

/-! ### Part 3: From a Constant-Size Separating Set `J` to a Large Shapley Value -/

private theorem exists_pivotal_in_finset {n : ℕ} {f : (Fin n → Bool) → Bool}
    (J : Finset (Fin n)) (y : Fin n → Bool)
    (h0 : f (fun r ↦ if r ∈ J then false else y r) = false)
    (h1 : f (fun r ↦ if r ∈ J then true else y r) = true) :
    ∃ (i : Fin n) (x : Fin n → Bool), i ∈ J ∧ (∀ r, r ∉ J → x r = y r) ∧
      f (Function.update x i false) = false ∧ f (Function.update x i true) = true := by
  classical
  induction J using Finset.induction generalizing y with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte] at h0 h1
    exact absurd (h0.symm.trans h1) Bool.false_ne_true
  | insert a s ha ih =>
    let z : Fin n → Bool := fun r ↦ if r = a then false else if r ∈ s then true else y r
    by_cases hz : f z = true
    · have h0' : f (fun r ↦ if r ∈ s then false else Function.update y a false r) = false := by
        convert h0 using 2; funext r
        by_cases hra : r = a
        · subst hra; simp [ha]
        · simp [hra]
      have h1' : f (fun r ↦ if r ∈ s then true else Function.update y a false r) = true := by
        convert hz using 2; funext r
        by_cases hra : r = a
        · subst hra; simp [ha, z]
        · simp [hra, z]
      obtain ⟨i, x, hi, hx_out, hf0, hf1⟩ := ih (Function.update y a false) h0' h1'
      refine ⟨i, x, Finset.mem_insert_of_mem hi, fun r hr ↦ ?_, hf0, hf1⟩
      have hra : r ≠ a := fun h ↦ hr (h ▸ Finset.mem_insert_self a s)
      have hrs : r ∉ s := fun h ↦ hr (Finset.mem_insert_of_mem h)
      rw [hx_out r hrs, Function.update_of_ne hra]
    · have hz0 : f z = false := Bool.eq_false_iff.2 hz
      refine ⟨a, z, Finset.mem_insert_self a s, fun r hr ↦ ?_, ?_, ?_⟩
      · have hra : r ≠ a := fun h ↦ hr (h ▸ Finset.mem_insert_self a s)
        have hrs : r ∉ s := fun h ↦ hr (Finset.mem_insert_of_mem h)
        simp [z, hra, hrs]
      · convert hz0 using 2; funext r; by_cases hra : r = a <;> simp [z, hra]
      · convert h1 using 2; funext r; by_cases hra : r = a <;> simp [z, hra]

private theorem sum_pivotal_ge_of_fix {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (J : Finset (Fin n)) {p c : ℝ} (hc : 0 < c) (hp1 : c ≤ p) (hp2 : p ≤ 1 - c) :
    c ^ J.card *
        (bernoulliAverage p (fun x : Fin n → Bool ↦
          bitVal ℝ (f (fun r ↦ if r ∈ J then true else x r))) -
         bernoulliAverage p (fun x : Fin n → Bool ↦
          bitVal ℝ (f (fun r ↦ if r ∈ J then false else x r)))) ≤
      ∑ i ∈ J, bernoulliAverage p (fun x : Fin n → Bool ↦
        if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun r : Fin n ↦ r ∈ J) (fun _ ↦ Bool)
  have hsplit_ber : ∀ g : (Fin n → Bool) → ℝ,
      bernoulliAverage p g =
        ∑ y : {r : Fin n // r ∉ J} → Bool, bernoulliWeight p y *
          ∑ xJ : {r : Fin n // r ∈ J} → Bool, bernoulliWeight p xJ * g (e.symm (xJ, y)) := by
    intro g
    unfold bernoulliAverage
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xJ _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    unfold bernoulliWeight
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun r : Fin n ↦ r ∈ J)]
    have hL : ∀ r : {r : Fin n // r ∈ J}, e.symm (xJ, y) r.1 = xJ r := fun r ↦
      congrFun (congrArg Prod.fst (e.apply_symm_apply (xJ, y))) r
    have hR : ∀ r : {r : Fin n // r ∉ J}, e.symm (xJ, y) r.1 = y r := fun r ↦
      congrFun (congrArg Prod.snd (e.apply_symm_apply (xJ, y))) r
    simp_rw [hL, hR]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
  have htotJ : ∑ xJ : {r : Fin n // r ∈ J} → Bool, bernoulliWeight p xJ = 1 := by
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := {r : Fin n // r ∈ J}) p 1
  rw [← bernoulliAverage_sub, ← bernoulliAverage_sum, hsplit_ber, hsplit_ber, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hwy : 0 ≤ bernoulliWeight p y :=
    Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
  rw [← mul_assoc, mul_comm (c ^ J.card), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hwy
  let yFull : Fin n → Bool := fun r ↦ if hr : r ∈ J then false else y ⟨r, hr⟩
  have hfix : ∀ (b : Bool) (xJ : {r : Fin n // r ∈ J} → Bool),
      (fun r ↦ if r ∈ J then b else e.symm (xJ, y) r) = (fun r ↦ if r ∈ J then b else yFull r) := by
    intro b xJ; funext r
    by_cases hr : r ∈ J
    · simp [hr]
    · have hR : e.symm (xJ, y) r = y ⟨r, hr⟩ :=
        congrFun (congrArg Prod.snd (e.apply_symm_apply (xJ, y))) ⟨r, hr⟩
      simp [hr, yFull, hR]
  have hlhs_eq :
      ∑ xJ : {r : Fin n // r ∈ J} → Bool, bernoulliWeight p xJ *
        (bitVal ℝ (f (fun r ↦ if r ∈ J then true else e.symm (xJ, y) r)) -
         bitVal ℝ (f (fun r ↦ if r ∈ J then false else e.symm (xJ, y) r))) =
      bitVal ℝ (f (fun r ↦ if r ∈ J then true else yFull r)) -
        bitVal ℝ (f (fun r ↦ if r ∈ J then false else yFull r)) := by
    simp_rw [hfix, ← Finset.sum_mul, htotJ, one_mul]
  rw [hlhs_eq]
  by_cases hgap : f (fun r ↦ if r ∈ J then false else yFull r) = false ∧
      f (fun r ↦ if r ∈ J then true else yFull r) = true
  · rw [hgap.1, hgap.2]
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
    obtain ⟨i₀, x₀, hi₀, hx₀_out, hf0, hf1⟩ := exists_pivotal_in_finset J yFull hgap.1 hgap.2
    let xJ₀ : {r : Fin n // r ∈ J} → Bool := fun r ↦ x₀ r.1
    have hx₀_eq : e.symm (xJ₀, y) = x₀ := by
      funext r
      by_cases hr : r ∈ J
      · exact congrFun (congrArg Prod.fst (e.apply_symm_apply (xJ₀, y))) ⟨r, hr⟩
      · have hR : e.symm (xJ₀, y) r = y ⟨r, hr⟩ :=
          congrFun (congrArg Prod.snd (e.apply_symm_apply (xJ₀, y))) ⟨r, hr⟩
        rw [hR, hx₀_out r hr]; simp [yFull, hr]
    have hterm_ge : c ^ J.card ≤ bernoulliWeight p xJ₀ *
        ∑ i ∈ J, if f (Function.update (e.symm (xJ₀, y)) i true) ≠
          f (Function.update (e.symm (xJ₀, y)) i false) then (1 : ℝ) else 0 := by
      have h1_le : (1 : ℝ) ≤ ∑ i ∈ J, if f (Function.update (e.symm (xJ₀, y)) i true) ≠
          f (Function.update (e.symm (xJ₀, y)) i false) then (1 : ℝ) else 0 := by
        rw [hx₀_eq]
        have hmem := Finset.single_le_sum
          (f := fun i ↦ if f (Function.update x₀ i true) ≠
            f (Function.update x₀ i false) then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) hi₀
        rw [hf0, hf1] at hmem
        simpa using hmem
      have hw_ge : c ^ J.card ≤ bernoulliWeight p xJ₀ := by
        unfold bernoulliWeight
        have hcard : Fintype.card {r : Fin n // r ∈ J} = J.card := Fintype.card_coe J
        calc c ^ J.card = ∏ _r : {r : Fin n // r ∈ J}, c := by
              rw [Finset.prod_const, Finset.card_univ, hcard]
          _ ≤ ∏ r : {r : Fin n // r ∈ J}, if xJ₀ r then p else 1 - p :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) fun r _ ↦ by split_ifs <;> linarith
      have hw_nn : 0 ≤ bernoulliWeight p xJ₀ :=
        Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
      calc c ^ J.card = c ^ J.card * 1 := (mul_one _).symm
        _ ≤ bernoulliWeight p xJ₀ * _ := mul_le_mul hw_ge h1_le zero_le_one hw_nn
    refine hterm_ge.trans (Finset.single_le_sum
      (f := fun xJ ↦ bernoulliWeight p xJ * ∑ i ∈ J,
        if f (Function.update (e.symm (xJ, y)) i true) ≠
          f (Function.update (e.symm (xJ, y)) i false) then (1 : ℝ) else 0)
      (fun xJ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
      (Finset.mem_univ xJ₀))
  · have hle : f (fun r ↦ if r ∈ J then false else yFull r) ≤
        f (fun r ↦ if r ∈ J then true else yFull r) :=
      hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr]
    have hdiff0 : bitVal ℝ (f (fun r ↦ if r ∈ J then true else yFull r)) -
        bitVal ℝ (f (fun r ↦ if r ∈ J then false else yFull r)) = 0 := by
      revert hle hgap
      cases f (fun r ↦ if r ∈ J then false else yFull r) <;>
        cases f (fun r ↦ if r ∈ J then true else yFull r) <;> simp [bitVal]
    rw [hdiff0, mul_zero]
    exact Finset.sum_nonneg fun xJ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private theorem exists_dyadic_in_Ioo {u v : ℝ} (huv : u < v) (hu0 : 0 ≤ u) (hv1 : v ≤ 1) :
    ∃ s k : ℕ, k ≤ 2 ^ s ∧ u < (k : ℝ) / (2 ^ s : ℝ) ∧ (k : ℝ) / (2 ^ s : ℝ) < v := by
  let s : ℕ := Nat.ceil (2 / (v - u)) + 1
  have h2s : 2 / (v - u) < (2 ^ s : ℝ) := by
    have h1 : 2 / (v - u) ≤ (Nat.ceil (2 / (v - u)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / (v - u)) : ℝ) < (s : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 / (v - u)) < s)
    have h3 : (s : ℝ) ≤ (2 ^ s : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
    linarith
  have hpos : (0 : ℝ) < 2 ^ s := by positivity
  have hgap : (2 : ℝ) < (v - u) * (2 ^ s : ℝ) := by
    have := mul_lt_mul_of_pos_right h2s (sub_pos.2 huv)
    rwa [div_mul_cancel₀ _ (sub_pos.2 huv).ne', mul_comm] at this
  let k : ℕ := Nat.floor (u * (2 ^ s : ℝ)) + 1
  have hk_eq : (k : ℝ) = (Nat.floor (u * (2 ^ s : ℝ)) : ℝ) + 1 := by
    dsimp only [k]; push_cast; rfl
  have hk_gt : u * (2 ^ s : ℝ) < (k : ℝ) := by
    rw [hk_eq]; exact Nat.lt_floor_add_one (u * (2 ^ s : ℝ))
  have hk_lt : (k : ℝ) < v * (2 ^ s : ℝ) := by
    have hfl : (Nat.floor (u * (2 ^ s : ℝ)) : ℝ) ≤ u * (2 ^ s : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hk_le : k ≤ 2 ^ s := by
    have : (k : ℝ) < (2 ^ s : ℝ) := lt_of_lt_of_le hk_lt (by nlinarith)
    exact_mod_cast this.le
  exact ⟨s, k, hk_le, (lt_div_iff₀ hpos).2 hk_gt, (div_lt_iff₀ hpos).2 hk_lt⟩

private theorem exists_shapleyValue_gt_of_wide_threshold {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : Monotone f) {ε η p₁ p₂ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hη : 0 < η) (hη_le : η ≤ 1 / 2)
    (hp1_nn : 0 ≤ p₁) (hp2_le1 : p₂ ≤ 1) (hwide : η ≤ p₂ - p₁)
    (hζ1 : bernoulliAverage p₁ (fun x ↦ bitVal ℝ (f x)) = ε)
    (hζ2 : bernoulliAverage p₂ (fun x ↦ bitVal ℝ (f x)) = 1 - ε) :
    let Cj : ℕ := Nat.ceil (3 * (2 : ℝ) ^ (192 / (η * ε ^ 2))) + 1
    ∃ i : Fin n, (η * ε / 8) * (η / 4) ^ Cj / (Cj : ℝ) < shapleyValue f i := by
  classical
  intro Cj
  let ζ (p : ℝ) : ℝ := bernoulliAverage p (fun x ↦ bitVal ℝ (f x))
  let ζ' (p : ℝ) : ℝ := ∑ i : Fin n, bernoulliAverage p (fun x : Fin n → Bool ↦
    if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0)
  have hderiv : ∀ p : ℝ, HasDerivAt ζ (ζ' p) p := hasDerivAt_bernoulliAverage_bitVal_of_monotone hf
  let a : ℝ := max p₁ (η / 4)
  let b : ℝ := min p₂ (1 - η / 4)
  have hab_len : η / 2 ≤ b - a := by
    dsimp only [a, b]
    rcases le_total p₁ (η / 4) with h1 | h1 <;> rcases le_total p₂ (1 - η / 4) with h2 | h2 <;>
      simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h1, h2] <;> linarith
  have hab : a < b := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) (le_max_right p₁ (η / 4))
  have hb1 : b ≤ 1 := le_trans (min_le_right p₂ (1 - η / 4)) (by linarith)
  have hζa_ge : ε ≤ ζ a :=
    hζ1 ▸ bernoulliAverage_bitVal_mono_p hf hp1_nn (le_max_left _ _) (hab.le.trans hb1)
  have hζb_le : ζ b ≤ 1 - ε :=
    hζ2 ▸ bernoulliAverage_bitVal_mono_p hf (ha0.trans hab.le) (min_le_left _ _) hp2_le1
  obtain ⟨pstar, hpstar_mem, hpstar_eq⟩ := exists_hasDerivAt_eq_slope ζ ζ' hab
    (fun p _ ↦ (hderiv p).continuousAt.continuousWithinAt) (fun p _ ↦ hderiv p)
  have hζ'_star : ζ' pstar < 3 / η := by
    have hslope : (ζ b - ζ a) / (b - a) ≤ 2 / η := by
      calc (ζ b - ζ a) / (b - a) ≤ 1 / (b - a) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 1 / (η / 2) := one_div_le_one_div_of_le (by positivity) hab_len
        _ = 2 / η := by field_simp [hη.ne']
    have hlt : 2 / η < 3 / η := div_lt_div_of_pos_right (by norm_num) hη
    linarith
  have hζ'_cont : Continuous ζ' :=
    continuous_finset_sum_real _ _ fun i _ ↦ continuous_bernoulliAverage _
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.eventually_nhds_iff.1 (hζ'_cont.continuousAt.eventually (Iio_mem_nhds hζ'_star))
  let u := max a (pstar - r / 2)
  let v := min b (pstar + r / 2)
  have huv : u < v :=
    max_lt (lt_min hab (by linarith [hpstar_mem.1]))
      (lt_min (by linarith [hpstar_mem.2]) (by linarith))
  obtain ⟨s, k, hk_le, hp0_gt, hp0_lt⟩ :=
    exists_dyadic_in_Ioo huv (ha0.trans (le_max_left _ _)) ((min_le_left _ _).trans hb1)
  let p₀ : ℝ := (k : ℝ) / (2 ^ s : ℝ)
  have hp0_ab : p₀ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hp0_gt, lt_of_lt_of_le hp0_lt (min_le_left _ _)⟩
  have hζ'_p0 : ζ' p₀ ≤ 3 / η := (hr_ball (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right a (pstar - r / 2)],
      by linarith [min_le_right b (pstar + r / 2)]⟩)).le
  let F : (Fin n × Fin s → Bool) → Bool := fun U ↦ f (fun i ↦ dyadicThr k (fun j ↦ U (i, j)))
  have hIF : totalInfluence (fun U ↦ signVal (F U)) ≤ 6 / η := by
    have h := totalInfluence_dyadicLift_le hk_le f
    change totalInfluence (fun U ↦ signVal (F U)) ≤ 2 * ζ' p₀ at h
    have h23 : 2 * (3 / η) = 6 / η := by ring
    linarith
  obtain ⟨J', G, hJ'_card, hG_dep, hFG_dist⟩ :=
    exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le F
      (by positivity : 0 < ε ^ 2 / 4) (by nlinarith : ε ^ 2 / 4 ≤ 1) hIF
  let J : Finset (Fin n) := J'.image Prod.fst
  have hJ_card_le : J.card ≤ Cj := by
    have h1 : (J.card : ℝ) ≤ (J'.card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [show 8 * (6 / η) / (ε ^ 2 / 4) = 192 / (η * ε ^ 2) by field_simp [hη.ne', hε.ne']; ring]
      at hJ'_card
    have h3 : (J.card : ℝ) ≤ (Nat.ceil (3 * (2 : ℝ) ^ (192 / (η * ε ^ 2))) : ℝ) :=
      (h1.trans hJ'_card).trans (Nat.le_ceil _)
    have h4 : J.card ≤ Nat.ceil (3 * (2 : ℝ) ^ (192 / (η * ε ^ 2))) := by exact_mod_cast h3
    omega
  have hFG_exp : (𝔼 U : Fin n × Fin s → Bool, if F U ≠ G U then (1 : ℝ) else 0) ≤ ε ^ 2 / 4 := by
    have heq : (𝔼 U : Fin n × Fin s → Bool, if F U ≠ G U then (1 : ℝ) else 0) =
        (hammingDist F G : ℝ) / 2 ^ Fintype.card (Fin n × Fin s) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, hammingDist, Finset.card_filter, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun U _ ↦ by split_ifs <;> simp
    rwa [heq]
  let eJ := Equiv.piEquivPiSubtypeProd (fun p : Fin n × Fin s ↦ p.1 ∈ J) (fun _ ↦ Bool)
  let hFib (uJ : {p : Fin n × Fin s // p.1 ∈ J} → Bool) : ℝ :=
    𝔼 uC : {p : Fin n × Fin s // p.1 ∉ J} → Bool, bitVal ℝ (F (eJ.symm (uJ, uC)))
  have hExp_h : (𝔼 uJ, hFib uJ) = ζ p₀ := by
    have h1 : (𝔼 uJ, hFib uJ) = 𝔼 U : Fin n × Fin s → Bool, bitVal ℝ (F U) := by
      dsimp only [hFib]
      rw [← Fintype.expect_prod_type (f := fun p : ({p : Fin n × Fin s // p.1 ∈ J} → Bool) ×
        ({p : Fin n × Fin s // p.1 ∉ J} → Bool) ↦ bitVal ℝ (F (eJ.symm p)))]
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr eJ]
      congr 1; exact Fintype.sum_equiv eJ.symm _ _ fun _ ↦ rfl
    rw [h1]; exact expect_dyadicLift_eq_bernoulliAverage hk_le (fun x ↦ bitVal ℝ (f x))
  have hG_const : ∀ uJ uC₁ uC₂, G (eJ.symm (uJ, uC₁)) = G (eJ.symm (uJ, uC₂)) := by
    intro uJ uC₁ uC₂
    refine hG_dep fun p hp ↦ ?_
    have hpJ : p.1 ∈ J := Finset.mem_image.2 ⟨p, hp, rfl⟩
    exact (congrFun (congrArg Prod.fst (eJ.apply_symm_apply (uJ, uC₁))) ⟨p, hpJ⟩).trans
      (congrFun (congrArg Prod.fst (eJ.apply_symm_apply (uJ, uC₂))) ⟨p, hpJ⟩).symm
  have hMin_exp : (𝔼 uJ, min (hFib uJ) (1 - hFib uJ)) ≤ ε ^ 2 / 4 := by
    have hrew : (𝔼 U : Fin n × Fin s → Bool, if F U ≠ G U then (1 : ℝ) else 0) =
        𝔼 uJ, 𝔼 uC, if F (eJ.symm (uJ, uC)) ≠ G (eJ.symm (uJ, uC)) then (1 : ℝ) else 0 := by
      symm
      rw [← Fintype.expect_prod_type (f := fun p : ({p : Fin n × Fin s // p.1 ∈ J} → Bool) ×
        ({p : Fin n × Fin s // p.1 ∉ J} → Bool) ↦
          if F (eJ.symm p) ≠ G (eJ.symm p) then (1 : ℝ) else 0)]
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr eJ]
      congr 1; exact Fintype.sum_equiv eJ.symm _ _ fun _ ↦ rfl
    rw [hrew] at hFG_exp
    refine (Finset.expect_le_expect fun uJ _ ↦ ?_).trans hFG_exp
    let gVal : Bool := G (eJ.symm (uJ, fun _ ↦ false))
    simp_rw [show ∀ uC, G (eJ.symm (uJ, uC)) = gVal from fun uC ↦ hG_const uJ uC _]
    cases gVal
    · exact (min_le_left _ _).trans (le_of_eq (Finset.expect_congr rfl fun uC _ ↦ by
        cases F (eJ.symm (uJ, uC)) <;> simp [bitVal]))
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      have h1sub : 1 - hFib uJ = 𝔼 uC, (1 - bitVal ℝ (F (eJ.symm (uJ, uC)))) := by
        simp only [hFib, Finset.expect_sub_distrib, Fintype.expect_const]
      rw [h1sub]
      exact Finset.expect_congr rfl fun uC _ ↦ by cases F (eJ.symm (uJ, uC)) <;> simp [bitVal]
  have hζp0_ge : ε ≤ ζ p₀ :=
    hζa_ge.trans (bernoulliAverage_bitVal_mono_p hf ha0 hp0_ab.1.le (hp0_ab.2.le.trans hb1))
  have hζp0_le : ζ p₀ ≤ 1 - ε :=
    (bernoulliAverage_bitVal_mono_p hf (ha0.trans hp0_ab.1.le) hp0_ab.2.le hb1).trans hζb_le
  have hFib01 : ∀ uJ, 0 ≤ hFib uJ ∧ hFib uJ ≤ 1 := fun uJ ↦
    ⟨Finset.expect_nonneg fun _ _ ↦ by cases F _ <;> simp [bitVal],
      (Finset.expect_le_expect fun _ _ ↦ by cases F _ <;> simp [bitVal]).trans_eq
        (Fintype.expect_const (1 : ℝ))⟩
  have hex_lo : ∃ uJ, hFib uJ ≤ ε / 2 := by
    by_contra hall; push Not at hall
    have haux : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ε / 2 < v → (ε / 2) * (1 - v) ≤ min v (1 - v) :=
      fun v hv0 hv1 hlt ↦ le_min (by nlinarith only [hε, hε_le, hv0, hv1, hlt])
        (by nlinarith only [hε, hε_le, hv0, hv1, hlt])
    have hle : (𝔼 uJ, (ε / 2) * (1 - hFib uJ)) ≤ 𝔼 uJ, min (hFib uJ) (1 - hFib uJ) :=
      Finset.expect_le_expect fun uJ _ ↦ haux (hFib uJ) (hFib01 uJ).1 (hFib01 uJ).2 (hall uJ)
    rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const, hExp_h] at hle
    nlinarith only [hle, hMin_exp, hζp0_le, hε, hε_le]
  have hex_hi : ∃ uJ, 1 - ε / 2 ≤ hFib uJ := by
    by_contra hall; push Not at hall
    have haux : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → v < 1 - ε / 2 → (ε / 2) * v ≤ min v (1 - v) :=
      fun v hv0 hv1 hlt ↦ le_min (by nlinarith only [hε, hε_le, hv0, hv1, hlt])
        (by nlinarith only [hε, hε_le, hv0, hv1, hlt])
    have hle : (𝔼 uJ, (ε / 2) * hFib uJ) ≤ 𝔼 uJ, min (hFib uJ) (1 - hFib uJ) :=
      Finset.expect_le_expect fun uJ _ ↦ haux (hFib uJ) (hFib01 uJ).1 (hFib01 uJ).2 (hall uJ)
    rw [← Finset.mul_expect, hExp_h] at hle
    nlinarith only [hle, hMin_exp, hζp0_ge, hε, hε_le]
  let f0 (x : Fin n → Bool) : Bool := f (fun r ↦ if r ∈ J then false else x r)
  let f1 (x : Fin n → Bool) : Bool := f (fun r ↦ if r ∈ J then true else x r)
  have hf0_mono : Monotone f0 := fun x y hxy ↦
    hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr, hxy r]
  have hf1_mono : Monotone f1 := fun x y hxy ↦
    hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr, hxy r]
  have hber_fix : ∀ (uJ : {p : Fin n × Fin s // p.1 ∈ J} → Bool) (b : Bool),
      bernoulliAverage p₀ (fun x ↦ bitVal ℝ (f (fun r ↦ if r ∈ J then b else x r))) =
        𝔼 uC : {p : Fin n × Fin s // p.1 ∉ J} → Bool,
          bitVal ℝ (f (fun r ↦
            if r ∈ J then b else dyadicThr k (fun j ↦ eJ.symm (uJ, uC) (r, j)))) := by
    intro uJ b
    rw [← expect_dyadicLift_eq_bernoulliAverage hk_le]
    have hrew : (𝔼 U : Fin n × Fin s → Bool,
        bitVal ℝ (f (fun r ↦ if r ∈ J then b else dyadicThr k (fun j ↦ U (r, j))))) =
        𝔼 p : ({p : Fin n × Fin s // p.1 ∈ J} → Bool) × ({p : Fin n × Fin s // p.1 ∉ J} → Bool),
          bitVal ℝ (f (fun r ↦ if r ∈ J then b else dyadicThr k (fun j ↦ eJ.symm p (r, j)))) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr eJ]
      congr 1; exact (Fintype.sum_equiv eJ.symm _ _ fun _ ↦ rfl).symm
    rw [hrew, Fintype.expect_prod_type]
    have hind : ∀ vJ uC,
        bitVal ℝ (f (fun r ↦ if r ∈ J then b else dyadicThr k (fun j ↦ eJ.symm (vJ, uC) (r, j)))) =
        bitVal ℝ (f (fun r ↦
          if r ∈ J then b else dyadicThr k (fun j ↦ eJ.symm (uJ, uC) (r, j)))) := by
      intro vJ uC; congr 2; funext r
      by_cases hr : r ∈ J
      · simp [hr]
      · simp only [hr, ↓reduceIte]; congr 1; funext j
        exact (congrFun (congrArg Prod.snd (eJ.apply_symm_apply (vJ, uC))) ⟨(r, j), hr⟩).trans
          (congrFun (congrArg Prod.snd (eJ.apply_symm_apply (uJ, uC))) ⟨(r, j), hr⟩).symm
    simp_rw [hind, Fintype.expect_const]
  have hf0_p0 : bernoulliAverage p₀ (fun x ↦ bitVal ℝ (f0 x)) ≤ ε / 2 := by
    obtain ⟨uJ, huJ⟩ := hex_lo
    rw [show (fun x ↦ bitVal ℝ (f0 x)) = fun x ↦ bitVal ℝ (f (fun r ↦ if r ∈ J then false else x r))
      from rfl, hber_fix uJ false]
    refine (Finset.expect_le_expect fun uC _ ↦ ?_).trans huJ
    exact bitVal_le_bitVal_of_le (hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr])
  have hf1_p0 : 1 - ε / 2 ≤ bernoulliAverage p₀ (fun x ↦ bitVal ℝ (f1 x)) := by
    obtain ⟨uJ, huJ⟩ := hex_hi
    rw [show (fun x ↦ bitVal ℝ (f1 x)) = fun x ↦ bitVal ℝ (f (fun r ↦ if r ∈ J then true else x r))
      from rfl, hber_fix uJ true]
    refine huJ.trans (Finset.expect_le_expect fun uC _ ↦ ?_)
    exact bitVal_le_bitVal_of_le (hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr])
  have hgap_ab : ∀ p ∈ Set.Icc a b,
      ε / 2 ≤ bernoulliAverage p (fun x ↦ bitVal ℝ (f1 x)) -
        bernoulliAverage p (fun x ↦ bitVal ℝ (f0 x)) := by
    intro p hp
    have hp0_nn : 0 ≤ p := ha0.trans hp.1
    have hp1_le : p ≤ 1 := hp.2.trans hb1
    rcases le_total p p₀ with hle | hge
    · have h0 := (bernoulliAverage_bitVal_mono_p hf0_mono hp0_nn hle
        (hp0_ab.2.le.trans hb1)).trans hf0_p0
      have h1 : ε ≤ bernoulliAverage p (fun x ↦ bitVal ℝ (f1 x)) :=
        hζa_ge.trans ((bernoulliAverage_bitVal_mono_p hf ha0 hp.1 hp1_le).trans
          (bernoulliAverage_mono hp0_nn hp1_le fun x ↦
            bitVal_le_bitVal_of_le (hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr])))
      linarith
    · have h1 := hf1_p0.trans
        (bernoulliAverage_bitVal_mono_p hf1_mono (ha0.trans hp0_ab.1.le) hge hp1_le)
      have h0 : bernoulliAverage p (fun x ↦ bitVal ℝ (f0 x)) ≤ 1 - ε :=
        ((bernoulliAverage_mono hp0_nn hp1_le fun x ↦
            bitVal_le_bitVal_of_le (hf fun r ↦ by by_cases hr : r ∈ J <;> simp [hr])).trans
          (bernoulliAverage_bitVal_mono_p hf hp0_nn hp.2 hb1)).trans hζb_le
      linarith
  let pivSum (p : ℝ) : ℝ := ∑ i ∈ J, bernoulliAverage p (fun x : Fin n → Bool ↦
    if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0)
  have hpivSum_cont : Continuous pivSum :=
    continuous_finset_sum_real _ _ fun i _ ↦ continuous_bernoulliAverage _
  have hpivSum_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pivSum p := fun p hp ↦
    Finset.sum_nonneg fun i _ ↦ by
      simpa [bernoulliAverage_const] using bernoulliAverage_mono hp.1 hp.2
        (f := fun _ ↦ (0 : ℝ)) fun x ↦ by split_ifs <;> norm_num
  have hpivSum_ab : ∀ p ∈ Set.Icc a b, (η / 4) ^ Cj * (ε / 2) ≤ pivSum p := fun p hp ↦
    calc (η / 4) ^ Cj * (ε / 2)
        ≤ (η / 4) ^ J.card * (ε / 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by linarith) hJ_card_le)
            (by positivity)
      _ ≤ (η / 4) ^ J.card * (bernoulliAverage p (fun x ↦ bitVal ℝ (f1 x)) -
            bernoulliAverage p (fun x ↦ bitVal ℝ (f0 x))) :=
          mul_le_mul_of_nonneg_left (hgap_ab p hp) (by positivity)
      _ ≤ pivSum p := sum_pivotal_ge_of_fix hf J (by positivity : 0 < η / 4)
            ((le_max_right p₁ (η / 4)).trans hp.1) (hp.2.trans (min_le_right p₂ (1 - η / 4)))
  have hsum_shap : (η * ε / 4) * (η / 4) ^ Cj ≤ ∑ i ∈ J, shapleyValue f i := by
    simp_rw [shapleyValue_eq_integral_pivotal hf]
    rw [← intervalIntegral_finset_sum_real J (fun i p ↦ bernoulliAverage p fun x : Fin n → Bool ↦
        if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0)
      0 1 fun i _ ↦ (continuous_bernoulliAverage _).intervalIntegrable 0 1]
    change (η * ε / 4) * (η / 4) ^ Cj ≤ ∫ p in (0 : ℝ)..1, pivSum p
    rw [(intervalIntegral.integral_add_adjacent_intervals
          (hpivSum_cont.intervalIntegrable 0 a) (hpivSum_cont.intervalIntegrable a 1)).symm,
      (intervalIntegral.integral_add_adjacent_intervals
          (hpivSum_cont.intervalIntegrable a b) (hpivSum_cont.intervalIntegrable b 1)).symm]
    have h0a : 0 ≤ ∫ p in (0 : ℝ)..a, pivSum p := intervalIntegral.integral_nonneg ha0 fun p hp ↦
      hpivSum_nn p ⟨hp.1, hp.2.trans (hab.le.trans hb1)⟩
    have hb1_int : 0 ≤ ∫ p in b..1, pivSum p := intervalIntegral.integral_nonneg hb1 fun p hp ↦
      hpivSum_nn p ⟨(ha0.trans hab.le).trans hp.1, hp.2⟩
    have hab_int : (b - a) * ((η / 4) ^ Cj * (ε / 2)) ≤ ∫ p in a..b, pivSum p := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hab.le
        (continuous_const.intervalIntegrable a b)
        (hpivSum_cont.intervalIntegrable a b) hpivSum_ab
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h
    have hlow : (η * ε / 4) * (η / 4) ^ Cj ≤ (b - a) * ((η / 4) ^ Cj * (ε / 2)) :=
      calc (η * ε / 4) * (η / 4) ^ Cj = (η / 2) * ((η / 4) ^ Cj * (ε / 2)) := by ring
        _ ≤ (b - a) * ((η / 4) ^ Cj * (ε / 2)) := mul_le_mul_of_nonneg_right hab_len (by positivity)
    linarith
  by_contra hall; push Not at hall
  have hle_sum : ∑ i ∈ J, shapleyValue f i ≤
      (J.card : ℝ) * ((η * ε / 8) * (η / 4) ^ Cj / (Cj : ℝ)) :=
    (Finset.sum_le_sum fun i _ ↦ hall i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hupper : (J.card : ℝ) * ((η * ε / 8) * (η / 4) ^ Cj / (Cj : ℝ)) ≤
      (η * ε / 8) * (η / 4) ^ Cj :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_card_le) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity : (0 : ℝ) < (Cj : ℝ)).ne')
  have hpos_val : (0 : ℝ) < (η * ε / 8) * (η / 4) ^ Cj := by positivity
  linarith

/-! ### Part 4: Random Minor Rounding and Lemma 3.6 -/

private theorem expect_minor_eq_bernoulliAverage {n M : ℕ} (hM : 0 < M)
    (f : (Fin n → Bool) → Bool) (x : Fin M → Bool) :
    (𝔼 π : Fin n → Fin M, bitVal ℝ (minor f π x)) =
      bernoulliAverage ((weight x : ℝ) / (M : ℝ)) (fun y ↦ bitVal ℝ (f y)) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hdigit : ∀ b : Bool,
      (∑ j : Fin M, if x j = b then (1 : ℝ) else 0) =
        (M : ℝ) * if b then (weight x : ℝ) / (M : ℝ) else 1 - (weight x : ℝ) / (M : ℝ) := by
    intro b
    have htrue : (∑ j : Fin M, if x j = true then (1 : ℝ) else 0) = (weight x : ℝ) := by
      rw [Finset.sum_boole]; rfl
    cases b
    · have hnot : ∀ j : Fin M, (if x j = false then (1 : ℝ) else 0) =
          1 - if x j = true then 1 else 0 := fun j ↦ by cases x j <;> simp
      simp only [hnot, Finset.sum_sub_distrib, htrue, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Bool.false_eq_true, ↓reduceIte]
      field_simp [hM']
    · simp only [htrue, ↓reduceIte]; field_simp [hM']
  have hmask : ∀ y : Fin n → Bool,
      (∑ π : Fin n → Fin M, if (fun i ↦ x (π i)) = y then (1 : ℝ) else 0) =
        (M : ℝ) ^ n * bernoulliWeight ((weight x : ℝ) / (M : ℝ)) y := by
    intro y
    have hprod_ind : ∀ π : Fin n → Fin M,
        (if (fun i ↦ x (π i)) = y then (1 : ℝ) else 0) =
          ∏ i : Fin n, if x (π i) = y i then (1 : ℝ) else 0 := fun π ↦ by
      by_cases h : (fun i ↦ x (π i)) = y
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun i _ ↦ ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ : ∃ i, x (π i) ≠ y i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    simp_rw [hprod_ind]
    rw [← Fintype.prod_sum fun (i : Fin n) (j : Fin M) ↦ if x j = y i then (1 : ℝ) else 0]
    simp only [hdigit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, bernoulliWeight]
  have hfiber : (∑ π : Fin n → Fin M, bitVal ℝ (f (x ∘ π))) =
      ∑ y : Fin n → Bool,
        (∑ π : Fin n → Fin M, if (fun i ↦ x (π i)) = y then (1 : ℝ) else 0) * bitVal ℝ (f y) := by
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ ↦ by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]; rfl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, show (∑ π : Fin n → Fin M, bitVal ℝ (minor f π x)) =
      ∑ π : Fin n → Fin M, bitVal ℝ (f (x ∘ π)) from rfl, hfiber,
    div_eq_mul_inv, Finset.sum_mul, bernoulliAverage]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hmask y]; field_simp [hM']

private theorem exists_grid_separation {m : ℕ} (hm : 2 ≤ m) {q : ℝ}
    (hq1 : 1 / (2 * (m : ℝ)) < q) (hq2 : q < 1 - 1 / (2 * (m : ℝ))) :
    ∃ M : ℕ, (M = m ∨ M = m + 1) ∧
      ∀ k : ℕ, k ≤ M → 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) ≤ |q - (k : ℝ) / (M : ℝ)| := by
  by_contra hall; push Not at hall
  obtain ⟨k, hkm, hk_lt⟩ := hall m (Or.inl rfl)
  obtain ⟨j, hjm, hj_lt⟩ := hall (m + 1) (Or.inr rfl)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiff : |(k : ℝ) / (m : ℝ) - (j : ℝ) / ((m + 1 : ℕ) : ℝ)| <
      1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
    calc |(k : ℝ) / (m : ℝ) - (j : ℝ) / ((m + 1 : ℕ) : ℝ)|
        = |(q - (j : ℝ) / ((m + 1 : ℕ) : ℝ)) - (q - (k : ℝ) / (m : ℝ))| := by congr 1; ring
      _ ≤ |q - (j : ℝ) / ((m + 1 : ℕ) : ℝ)| + |q - (k : ℝ) / (m : ℝ)| := abs_sub _ _
      _ < 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) + 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) :=
          add_lt_add hj_lt hk_lt
      _ = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by field_simp [hm_pos.ne', hm1_pos.ne']; ring
  have hint_lt : |((k * (m + 1) : ℤ) - (j * m : ℤ) : ℝ)| < 1 := by
    have hmul := mul_lt_mul_of_pos_right hdiff (mul_pos hm_pos hm1_pos)
    rw [one_div_mul_cancel (mul_pos hm_pos hm1_pos).ne',
      ← abs_of_pos (mul_pos hm_pos hm1_pos), ← abs_mul] at hmul
    convert hmul using 2
    push_cast; field_simp [hm_pos.ne', hm1_pos.ne']
  have hint_eq : (k * (m + 1) : ℤ) = (j * m : ℤ) := by
    have h1 : |((k * (m + 1) : ℤ) - (j * m : ℤ))| < 1 := by exact_mod_cast hint_lt
    rw [abs_lt] at h1; omega
  have hnat_eq : k * (m + 1) = j * m := by exact_mod_cast hint_eq
  have hdvd : m ∣ k :=
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right m)).dvd_of_dvd_mul_right ⟨j, by linarith⟩
  obtain ⟨r, rfl⟩ := hdvd
  have hr_cases : r = 0 ∨ r = 1 := by
    have : r ≤ 1 := Nat.le_of_mul_le_mul_left (by omega : m * r ≤ m * 1) (by omega)
    omega
  have hle : 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / (2 * (m : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hq_pos : 0 < q := lt_trans (by positivity) hq1
  have hq_lt1 : q < 1 := lt_trans hq2 (by linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity])
  rcases hr_cases with rfl | rfl
  · simp only [mul_zero, Nat.cast_zero, zero_div, sub_zero, abs_of_pos hq_pos] at hk_lt; linarith
  · simp only [mul_one, div_self hm_pos.ne'] at hk_lt
    rw [abs_of_neg (by linarith)] at hk_lt; linarith

private theorem exists_threshold_minor_of_prob_bound {n M : ℕ} (hM : 0 < M)
    (f : (Fin n → Bool) → Bool) (t : ℕ) {ε : ℝ} (hε : (2 ^ M : ℝ) * ε < 1)
    (hlo : ∀ x : Fin M → Bool, weight x < t →
      bernoulliAverage ((weight x : ℝ) / (M : ℝ)) (fun y ↦ bitVal ℝ (f y)) ≤ ε)
    (hhi : ∀ x : Fin M → Bool, t ≤ weight x →
      1 - ε ≤ bernoulliAverage ((weight x : ℝ) / (M : ℝ)) (fun y ↦ bitVal ℝ (f y))) :
    ∃ π : Fin n → Fin M, IsThresholdFun (minor f π) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let bad (π : Fin n → Fin M) : ℝ :=
    ∑ x : Fin M → Bool, if minor f π x ≠ decide (t ≤ weight x) then (1 : ℝ) else 0
  have hexp_lt : (𝔼 π : Fin n → Fin M, bad π) < 1 := by
    have hcomm : (𝔼 π : Fin n → Fin M, bad π) =
        ∑ x : Fin M → Bool,
          𝔼 π : Fin n → Fin M, (if minor f π x ≠ decide (t ≤ weight x) then (1 : ℝ) else 0) := by
      dsimp only [bad]; rw [Finset.expect_sum_comm]
    rw [hcomm]
    have hterm : ∀ x : Fin M → Bool,
        (𝔼 π : Fin n → Fin M,
          (if minor f π x ≠ decide (t ≤ weight x) then (1 : ℝ) else 0)) ≤ ε := by
      intro x
      by_cases hx : t ≤ weight x
      · have heq : (𝔼 π : Fin n → Fin M,
            (if minor f π x ≠ decide (t ≤ weight x) then (1 : ℝ) else 0)) =
            1 - 𝔼 π : Fin n → Fin M, bitVal ℝ (minor f π x) := by
          rw [show (1 : ℝ) - 𝔼 π : Fin n → Fin M, bitVal ℝ (minor f π x) =
              𝔼 π : Fin n → Fin M, (1 - bitVal ℝ (minor f π x)) by
            rw [Finset.expect_sub_distrib, Fintype.expect_const]]
          refine Finset.expect_congr rfl fun π _ ↦ ?_
          simp only [hx, decide_true]; cases minor f π x <;> simp [bitVal]
        rw [heq, expect_minor_eq_bernoulliAverage hM]; linarith [hhi x hx]
      · have heq : (𝔼 π : Fin n → Fin M,
            (if minor f π x ≠ decide (t ≤ weight x) then (1 : ℝ) else 0)) =
            𝔼 π : Fin n → Fin M, bitVal ℝ (minor f π x) :=
          Finset.expect_congr rfl fun π _ ↦ by
            simp only [hx, decide_false]; cases minor f π x <;> simp [bitVal]
        rw [heq, expect_minor_eq_bernoulliAverage hM]; exact hlo x (not_le.1 hx)
    calc ∑ x : Fin M → Bool,
            𝔼 π : Fin n → Fin M, (if minor f π x ≠ decide (t ≤ weight x) then (1 : ℝ) else 0)
        ≤ ∑ _x : Fin M → Bool, ε := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (2 ^ M : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ < 1 := hε
  have hex : ∃ π : Fin n → Fin M, bad π < 1 := by
    by_contra hall; push Not at hall
    have hge : (1 : ℝ) ≤ 𝔼 π : Fin n → Fin M, bad π :=
      (Fintype.expect_const (1 : ℝ)).symm.trans_le (Finset.expect_le_expect fun π _ ↦ hall π)
    linarith
  obtain ⟨π, hπ⟩ := hex
  refine ⟨π, isThresholdFun_iff.2 ⟨t, fun x ↦ ?_⟩⟩
  by_contra hne
  have h1 : (1 : ℝ) ≤ bad π := by
    have hmem := Finset.single_le_sum
      (f := fun y ↦ if minor f π y ≠ decide (t ≤ weight y) then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ x)
    rw [ite_eq_left hne] at hmem
    exact hmem
  linarith

/-- **Lemma 3.6** (`s.positive_polynomials.tex:75-81`, Brakensiek–Guruswami–Sandeep 2021,
Lemma 3.4): for every `m ≥ 2`, there exists `δ > 0` such that every monotone Boolean function
`f : (Fin n → Bool) → Bool` with all Shapley values at most `δ` has a threshold function of arity
`M ≥ m` as a minor. -/
theorem lemma_small_shapley_gives_threshold_minor {m : ℕ} (hm : 2 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      Monotone f → (∀ i : Fin n, shapleyValue f i ≤ δ) →
        ∃ (M : ℕ) (π : Fin n → Fin M), m ≤ M ∧ IsThresholdFun (minor f π) := by
  let ε : ℝ := 1 / (2 ^ (m + 3) : ℝ)
  let η : ℝ := 1 / (4 * (m : ℝ) * ((m : ℝ) + 1))
  let Cj : ℕ := Nat.ceil (3 * (2 : ℝ) ^ (192 / (η * ε ^ 2))) + 1
  let δ : ℝ := (η * ε / 8) * (η / 4) ^ Cj / (Cj : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith)
  refine ⟨δ, by positivity, fun {n} f hf hshap ↦ ?_⟩
  by_cases hconst : ∀ x y : Fin n → Bool, f x = f y
  · let π : Fin n → Fin m := fun _ ↦ ⟨0, by omega⟩
    refine ⟨m, π, le_rfl, isThresholdFun_iff.2 ?_⟩
    cases hv : f (fun _ ↦ false)
    · refine ⟨m + 1, fun x ↦ ?_⟩
      have hwl := weight_le_arity x
      have hfx : minor f π x = false := (hconst (x ∘ π) (fun _ ↦ false)).trans hv
      simp [hfx, show ¬ m + 1 ≤ weight x by omega]
    · refine ⟨0, fun x ↦ ?_⟩
      have hfx : minor f π x = true := (hconst (x ∘ π) (fun _ ↦ false)).trans hv
      simp [hfx]
  · push Not at hconst
    have hbot : f (fun _ ↦ false) = false := by
      by_contra hne
      have ht : f (fun _ ↦ false) = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨x, y, hxy⟩ := hconst
      exact hxy ((Bool.eq_true_of_true_le (ht ▸ hf fun _ ↦ Bool.false_le _)).trans
        (Bool.eq_true_of_true_le (ht ▸ hf fun _ ↦ Bool.false_le _)).symm)
    have htop : f (fun _ ↦ true) = true := by
      by_contra hne
      have hf0 : f (fun _ ↦ true) = false := Bool.eq_false_of_not_eq_true hne
      obtain ⟨x, y, hxy⟩ := hconst
      exact hxy ((Bool.eq_false_of_le_false (hf0 ▸ hf fun _ ↦ Bool.le_true _)).trans
        (Bool.eq_false_of_le_false (hf0 ▸ hf fun _ ↦ Bool.le_true _)).symm)
    let ζ (p : ℝ) : ℝ := bernoulliAverage p (fun x ↦ bitVal ℝ (f x))
    have hζ0 : ζ 0 = 0 := by simp [ζ, bernoulliAverage_zero, hbot, bitVal]
    have hζ1 : ζ 1 = 1 := by
      rw [show ζ 1 = bernoulliAverage (1 - 0) (fun x ↦ bitVal ℝ (f x)) by norm_num [ζ],
        bernoulliAverage_one_sub, bernoulliAverage_zero]
      simp [htop, bitVal]
    have hζ_cont : Continuous ζ :=
      continuous_iff_continuousAt.2 fun p ↦
        (hasDerivAt_bernoulliAverage_bitVal_of_monotone hf p).continuousAt
    have hζ_mono : StrictMonoOn ζ (Set.Icc 0 1) :=
      strictMonoOn_bernoulliAverage_bitVal_of_monotone hf hconst
    obtain ⟨p₁, hp1_mem, hp1_eq⟩ := intermediate_value_Icc zero_le_one hζ_cont.continuousOn
      (show ε ∈ Set.Icc (ζ 0) (ζ 1) by rw [hζ0, hζ1]; exact ⟨hε_pos.le, by linarith⟩)
    obtain ⟨p₂, hp2_mem, hp2_eq⟩ := intermediate_value_Icc zero_le_one hζ_cont.continuousOn
      (show 1 - ε ∈ Set.Icc (ζ 0) (ζ 1) by rw [hζ0, hζ1]; exact ⟨by linarith, by linarith⟩)
    have hp12 : p₁ < p₂ := by
      by_contra hge; push Not at hge
      linarith [hζ_mono.monotoneOn hp2_mem hp1_mem hge]
    have hnarrow : p₂ - p₁ < η := by
      by_contra hwide; push Not at hwide
      obtain ⟨i, hi⟩ := exists_shapleyValue_gt_of_wide_threshold hf hε_pos hε_le hη_pos hη_le
        hp1_mem.1 hp2_mem.2 hwide hp1_eq hp2_eq
      linarith [hshap i]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2m_eps : (2 ^ m : ℝ) * ε < 1 := by
      dsimp only [ε]
      rw [show (2 : ℝ) ^ (m + 3) = (2 : ℝ) ^ m * 8 by rw [pow_add]; norm_num, mul_one_div,
        div_lt_one (by positivity)]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have h2m1_eps : (2 ^ (m + 1) : ℝ) * ε < 1 := by
      dsimp only [ε]
      rw [show (2 : ℝ) ^ (m + 3) = (2 : ℝ) ^ (m + 1) * 4 by
          rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; norm_num,
        mul_one_div, div_lt_one (by positivity)]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (m + 1) by positivity]
    by_cases hcase1 : p₂ < 1 / (m : ℝ)
    · obtain ⟨π, hπ⟩ := exists_threshold_minor_of_prob_bound (by omega : 0 < m) f 1 h2m_eps
        (fun x hx ↦ by
          rw [show weight x = 0 by omega, Nat.cast_zero, zero_div]
          change ζ 0 ≤ ε; rw [hζ0]; exact hε_pos.le)
        (fun x hx ↦ by
          have hq : p₂ ≤ (weight x : ℝ) / (m : ℝ) := by
            have h1 : (1 : ℝ) ≤ (weight x : ℝ) := by exact_mod_cast hx
            linarith [div_le_div_of_nonneg_right h1 hm_pos.le]
          have hq1 : (weight x : ℝ) / (m : ℝ) ≤ 1 :=
            (div_le_one hm_pos).2 (by exact_mod_cast weight_le_arity x)
          rw [← hp2_eq]; exact hζ_mono.monotoneOn hp2_mem ⟨by positivity, hq1⟩ hq)
      exact ⟨m, π, le_rfl, hπ⟩
    · by_cases hcase2 : 1 - 1 / (m : ℝ) < p₁
      · obtain ⟨π, hπ⟩ := exists_threshold_minor_of_prob_bound (by omega : 0 < m) f m h2m_eps
          (fun x hx ↦ by
            have hq : (weight x : ℝ) / (m : ℝ) ≤ p₁ := by
              have h1 : (weight x : ℝ) + 1 ≤ (m : ℝ) := by
                exact_mod_cast (by omega : weight x + 1 ≤ m)
              have h2 : (weight x : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
                rw [show 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) by field_simp [hm_pos.ne']]
                exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
              linarith
            rw [← hp1_eq]
            exact hζ_mono.monotoneOn ⟨by positivity, hq.trans hp1_mem.2⟩ hp1_mem hq)
          (fun x hx ↦ by
            rw [le_antisymm (weight_le_arity x) hx, div_self hm_pos.ne']
            change 1 - ε ≤ ζ 1; rw [hζ1]; linarith)
        exact ⟨m, π, le_rfl, hπ⟩
      · push Not at hcase1 hcase2
        let q : ℝ := (p₁ + p₂) / 2
        have hη_lt : η < 1 / (2 * (m : ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith)
        have hhalf : 1 / (m : ℝ) = 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) := by
          field_simp [hm_pos.ne']; ring
        have hq1 : 1 / (2 * (m : ℝ)) < q := by dsimp only [q]; linarith
        have hq2 : q < 1 - 1 / (2 * (m : ℝ)) := by dsimp only [q]; linarith
        obtain ⟨M, hM_cases, hsep⟩ := exists_grid_separation hm hq1 hq2
        have hM_ge : m ≤ M := by rcases hM_cases with rfl | rfl <;> omega
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have h2M_eps : (2 ^ M : ℝ) * ε < 1 := by rcases hM_cases with rfl | rfl <;> assumption
        have h2η : 2 * η = 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
          dsimp only [η]; field_simp [hm_pos.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
        let t : ℕ := Nat.ceil (q * (M : ℝ))
        obtain ⟨π, hπ⟩ := exists_threshold_minor_of_prob_bound (by omega : 0 < M) f t h2M_eps
          (fun x hx ↦ by
            have hleM := weight_le_arity x
            have hlt_q : (weight x : ℝ) / (M : ℝ) < q := by
              rw [div_lt_iff₀ hM_pos]; by_contra hge; push Not at hge
              have : t ≤ weight x := Nat.ceil_le.2 hge; omega
            have hgap := hsep (weight x) hleM; rw [abs_of_pos (sub_pos.2 hlt_q)] at hgap
            have hle_p1 : (weight x : ℝ) / (M : ℝ) ≤ p₁ := by dsimp only [q] at hgap; linarith
            rw [← hp1_eq]
            exact hζ_mono.monotoneOn ⟨by positivity, hle_p1.trans hp1_mem.2⟩ hp1_mem hle_p1)
          (fun x hx ↦ by
            have hleM := weight_le_arity x
            have hge_q : q ≤ (weight x : ℝ) / (M : ℝ) := by
              rw [le_div_iff₀ hM_pos]
              have h1 : q * (M : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
              have h2 : (t : ℝ) ≤ (weight x : ℝ) := by exact_mod_cast hx
              linarith
            have hgap := hsep (weight x) hleM; rw [abs_of_nonpos (sub_nonpos.2 hge_q)] at hgap
            have hge_p2 : p₂ ≤ (weight x : ℝ) / (M : ℝ) := by dsimp only [q] at hgap; linarith
            have hle1 : (weight x : ℝ) / (M : ℝ) ≤ 1 :=
              (div_le_one hM_pos).2 (by exact_mod_cast hleM)
            rw [← hp2_eq]; exact hζ_mono.monotoneOn hp2_mem ⟨by positivity, hle1⟩ hge_p2)
        exact ⟨M, π, hM_ge, hπ⟩

end Papers.arxiv_2509_26248
