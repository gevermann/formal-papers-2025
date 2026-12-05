/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyakka Nakada, Shu Tanaka, "Systematic and
   Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order
   and Dense Interactions", arXiv:2506.08448, https://arxiv.org/abs/2506.08448, DOI:
   https://doi.org/10.7566/JPSJ.94.094801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08448.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Hot Discretization Method (Section 3.1, Eqs. (4)–(5))

Formalization of the one-hot vectorization / discretization quadratization method from Section 3.1
of `arXiv:2506.08448` (`main.tex:128-148`).

## Main definitions

- `Papers.arxiv_2506_08448.oneHot`: one-hot binary vector selecting level `l₀ : Fin L`.
- `Papers.arxiv_2506_08448.discretizationObj`: single-term penalized one-hot quadratic
  objective (Eq. (4)).
- `Papers.arxiv_2506_08448.multiDiscretizationObj`: multi-term `K`-component one-hot QUBO
  objective (Eq. (5)).

## Main results

- `Papers.arxiv_2506_08448.isGreatest_discretizationObj`: exact equality of Eq. (4) for
  sufficiently large penalties `λ, λ'`.
- `Papers.arxiv_2506_08448.discretizationObj_maximizer_feasible`: strict penalty bounds force
  every maximizer of Eq. (4) to be a valid one-hot representation of `q`.
- `Papers.arxiv_2506_08448.discretizationObj_mem_lowDegree_two`: Eq. (4) is a genuine QUBO
  (`lowDegree ℝ (ι ⊕ Fin L) 2`) whenever `q` is affine.
- `Papers.arxiv_2506_08448.isGreatest_multiDiscretizationObj_iff`,
  `Papers.arxiv_2506_08448.multiDiscretizationObj_mem_lowDegree_two`, and
  `Papers.arxiv_2506_08448.card_discretization_aux`: exact global maximization equivalence
  (Eq. (5)), QUBO membership, and exact `K * L` auxiliary binary variable count.
-/

public section

namespace Papers.arxiv_2506_08448

open Cslib.BitString

/-! ### One-hot binary vectors -/

/-- One-hot binary vector `e_{l₀} ∈ {0, 1}^L` taking `true` at `l₀` and `false` elsewhere. -/
def oneHot {L : ℕ} (l₀ : Fin L) : Fin L → Bool :=
  fun l ↦ decide (l = l₀)

/-- Indicator evaluation of a one-hot vector: `∑ l, g l * e_{l₀}(l) = g l₀`. -/
theorem sum_mul_bitVal_oneHot {L : ℕ} (g : Fin L → ℝ) (l₀ : Fin L) :
    ∑ l : Fin L, g l * bitVal ℝ (oneHot l₀ l) = g l₀ := by
  have hterm : ∀ l : Fin L, g l * bitVal ℝ (oneHot l₀ l) = if l = l₀ then g l else 0 := by
    intro l
    by_cases h : l = l₀
    · simp [oneHot, h, bitVal]
    · simp [oneHot, h, bitVal]
  simp [hterm]

/-- Sum of coordinates of a one-hot vector equals `1`. -/
@[simp]
theorem sum_bitVal_oneHot {L : ℕ} (l₀ : Fin L) :
    ∑ l : Fin L, bitVal ℝ (oneHot l₀ l) = 1 := by
  simpa using sum_mul_bitVal_oneHot (fun _ : Fin L ↦ (1 : ℝ)) l₀

private theorem sum_bitVal_eq_card_filter {L : ℕ} (s : Fin L → Bool) :
    ∑ l : Fin L, bitVal ℝ (s l) = ((Finset.univ.filter fun l : Fin L ↦ s l = true).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases s l <;> simp [bitVal]

private theorem exists_oneHot_of_sum_bitVal_eq_one {L : ℕ} {s : Fin L → Bool}
    (h1 : ∑ l : Fin L, bitVal ℝ (s l) = 1) :
    ∃ l₀ : Fin L, s = oneHot l₀ := by
  rw [sum_bitVal_eq_card_filter] at h1
  have hcard : (Finset.univ.filter fun l : Fin L ↦ s l = true).card = 1 := by
    exact_mod_cast h1
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨l₀, ?_⟩
  ext l
  have hmem : l ∈ Finset.univ.filter (fun i : Fin L ↦ s i = true) ↔ l = l₀ := by
    rw [hl₀, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  by_cases h : l = l₀
  · subst h
    simp [oneHot, hmem.mpr rfl]
  · have hsf : s l = false := Bool.eq_false_iff.mpr fun ht ↦ h (hmem.mp ht)
    simp [oneHot, h, hsf]

private theorem one_le_sq_sum_bitVal_sub_one {L : ℕ} {s : Fin L → Bool}
    (hne : ∑ l : Fin L, bitVal ℝ (s l) ≠ 1) :
    1 ≤ (∑ l : Fin L, bitVal ℝ (s l) - 1) ^ 2 := by
  rw [sum_bitVal_eq_card_filter] at hne ⊢
  set n : ℕ := (Finset.univ.filter fun l : Fin L ↦ s l = true).card
  have hn : n ≠ 1 := by
    intro h
    apply hne
    exact_mod_cast h
  rcases n with _ | _ | k
  · norm_num
  · exact absurd rfl hn
  · have hge : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
    nlinarith

private theorem sum_mul_bitVal_le_sum_max_zero {L : ℕ} (g : Fin L → ℝ) (s : Fin L → Bool) :
    ∑ l : Fin L, g l * bitVal ℝ (s l) ≤ ∑ l : Fin L, max (g l) 0 := by
  refine Finset.sum_le_sum fun l _ ↦ ?_
  cases s l
  · simp [bitVal]
  · simp [bitVal]

/-! ### Single-term discretization (Eq. (4), `main.tex:132-137`) -/

/-- Penalized one-hot quadratic objective from Eq. (4) (`main.tex:132-136`):
`∑_l f(d_l) s_l - λ (∑_l d_l s_l - q)^2 - λ' (∑_l s_l - 1)^2`. -/
def discretizationObj (f : ℝ → ℝ) {L : ℕ} (d : Fin L → ℝ) (lam lam' q : ℝ)
    (s : Fin L → Bool) : ℝ :=
  ∑ l : Fin L, f (d l) * bitVal ℝ (s l) -
    lam * (∑ l : Fin L, d l * bitVal ℝ (s l) - q) ^ 2 -
    lam' * (∑ l : Fin L, bitVal ℝ (s l) - 1) ^ 2

/-- Evaluating Eq. (4) at the matching one-hot vector `oneHot l₀` recovers `f (d l₀)` with zero
penalty. -/
theorem discretizationObj_oneHot (f : ℝ → ℝ) {L : ℕ} (d : Fin L → ℝ) (lam lam' : ℝ)
    (l₀ : Fin L) :
    discretizationObj f d lam lam' (d l₀) (oneHot l₀) = f (d l₀) := by
  unfold discretizationObj
  rw [sum_mul_bitVal_oneHot, sum_mul_bitVal_oneHot, sum_bitVal_oneHot]
  ring

/-- Exactness of the one-hot discretization identity (Eq. (4), `main.tex:132-137`):
for `q = d l₀` and sufficiently large penalties `λ, λ'`, maximizing `discretizationObj` over
`s ∈ {0, 1}^L` attains `f (d l₀)`. -/
theorem isGreatest_discretizationObj (f : ℝ → ℝ) {L : ℕ} (d : Fin L → ℝ)
    {lam lam' : ℝ} (l₀ : Fin L)
    (hlam0 : 0 ≤ lam)
    (hlam : ∀ l : Fin L, d l ≠ d l₀ → f (d l) - f (d l₀) ≤ lam * (d l - d l₀) ^ 2)
    (hlam' : (∑ l : Fin L, max (f (d l)) 0) - f (d l₀) ≤ lam') :
    IsGreatest (Set.range (discretizationObj f d lam lam' (d l₀))) (f (d l₀)) := by
  have hsum_ge : f (d l₀) ≤ ∑ l : Fin L, max (f (d l)) 0 := by
    calc f (d l₀) ≤ max (f (d l₀)) 0 := le_max_left _ _
      _ ≤ ∑ l : Fin L, max (f (d l)) 0 :=
        Finset.single_le_sum (f := fun l ↦ max (f (d l)) 0)
          (fun l _ ↦ le_max_right _ _) (Finset.mem_univ l₀)
  have hlam'0 : 0 ≤ lam' := by linarith
  refine ⟨⟨oneHot l₀, discretizationObj_oneHot f d lam lam' l₀⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  by_cases h1 : ∑ l : Fin L, bitVal ℝ (s l) = 1
  · obtain ⟨l, rfl⟩ := exists_oneHot_of_sum_bitVal_eq_one h1
    unfold discretizationObj
    rw [sum_mul_bitVal_oneHot, sum_mul_bitVal_oneHot, sum_bitVal_oneHot]
    by_cases hdl : d l = d l₀
    · rw [hdl]; ring_nf; exact le_rfl
    · have hpen := hlam l hdl
      linarith
  · have hsq1 : 1 ≤ (∑ l : Fin L, bitVal ℝ (s l) - 1) ^ 2 :=
      one_le_sq_sum_bitVal_sub_one h1
    have hfirst : ∑ l : Fin L, f (d l) * bitVal ℝ (s l) ≤ ∑ l : Fin L, max (f (d l)) 0 :=
      sum_mul_bitVal_le_sum_max_zero (fun l ↦ f (d l)) s
    have hpen1 : 0 ≤ lam * (∑ l : Fin L, d l * bitVal ℝ (s l) - d l₀) ^ 2 := by positivity
    have hpen2 : lam' ≤ lam' * (∑ l : Fin L, bitVal ℝ (s l) - 1) ^ 2 := by
      nlinarith [hlam'0, hsq1]
    unfold discretizationObj
    linarith

/-- `sSup` form of Eq. (4). -/
theorem discretization_eq_sSup (f : ℝ → ℝ) {L : ℕ} (d : Fin L → ℝ)
    {lam lam' : ℝ} (l₀ : Fin L)
    (hlam0 : 0 ≤ lam)
    (hlam : ∀ l : Fin L, d l ≠ d l₀ → f (d l) - f (d l₀) ≤ lam * (d l - d l₀) ^ 2)
    (hlam' : (∑ l : Fin L, max (f (d l)) 0) - f (d l₀) ≤ lam') :
    f (d l₀) = sSup (Set.range (discretizationObj f d lam lam' (d l₀))) :=
  (isGreatest_discretizationObj f d l₀ hlam0 hlam hlam').csSup_eq.symm

/-- Strict penalty bounds force every maximizer of Eq. (4) to be a feasible one-hot vector
matching the level `d l₀` (Section 3.1, `main.tex:131,147`). -/
theorem discretizationObj_maximizer_feasible (f : ℝ → ℝ) {L : ℕ} (d : Fin L → ℝ)
    {lam lam' : ℝ} (l₀ : Fin L)
    (hlam0 : 0 ≤ lam)
    (hlam : ∀ l : Fin L, d l ≠ d l₀ → f (d l) - f (d l₀) < lam * (d l - d l₀) ^ 2)
    (hlam' : (∑ l : Fin L, max (f (d l)) 0) - f (d l₀) < lam')
    {s : Fin L → Bool}
    (hmax : ∀ s' : Fin L → Bool,
      discretizationObj f d lam lam' (d l₀) s' ≤ discretizationObj f d lam lam' (d l₀) s) :
    ∃ l : Fin L, s = oneHot l ∧ d l = d l₀ := by
  have hval : f (d l₀) ≤ discretizationObj f d lam lam' (d l₀) s := by
    simpa [discretizationObj_oneHot] using hmax (oneHot l₀)
  have hsum_ge : f (d l₀) ≤ ∑ l : Fin L, max (f (d l)) 0 := by
    calc f (d l₀) ≤ max (f (d l₀)) 0 := le_max_left _ _
      _ ≤ ∑ l : Fin L, max (f (d l)) 0 :=
        Finset.single_le_sum (f := fun l ↦ max (f (d l)) 0)
          (fun l _ ↦ le_max_right _ _) (Finset.mem_univ l₀)
  have hlam'0 : 0 ≤ lam' := by linarith
  by_cases h1 : ∑ l : Fin L, bitVal ℝ (s l) = 1
  · obtain ⟨l, rfl⟩ := exists_oneHot_of_sum_bitVal_eq_one h1
    refine ⟨l, rfl, ?_⟩
    by_contra hne
    have hpen := hlam l hne
    unfold discretizationObj at hval
    rw [sum_mul_bitVal_oneHot, sum_mul_bitVal_oneHot, sum_bitVal_oneHot] at hval
    linarith
  · exfalso
    have hsq1 : 1 ≤ (∑ l : Fin L, bitVal ℝ (s l) - 1) ^ 2 :=
      one_le_sq_sum_bitVal_sub_one h1
    have hfirst : ∑ l : Fin L, f (d l) * bitVal ℝ (s l) ≤ ∑ l : Fin L, max (f (d l)) 0 :=
      sum_mul_bitVal_le_sum_max_zero (fun l ↦ f (d l)) s
    have hpen1 : 0 ≤ lam * (∑ l : Fin L, d l * bitVal ℝ (s l) - d l₀) ^ 2 := by positivity
    have hpen2 : lam' ≤ lam' * (∑ l : Fin L, bitVal ℝ (s l) - 1) ^ 2 := by
      nlinarith [hlam'0, hsq1]
    unfold discretizationObj at hval
    linarith

/-- Whenever `q : (ι → Bool) → ℝ` is affine (`lowDegree ℝ ι 1`), the one-hot discretization
objective (Eq. (4)) is a genuine QUBO (`lowDegree ℝ (ι ⊕ Fin L) 2`) in `(x, s)`
(`main.tex:137`). -/
theorem discretizationObj_mem_lowDegree_two {ι : Type*}
    (f : ℝ → ℝ) {L : ℕ} (d : Fin L → ℝ) (lam lam' : ℝ)
    {q : (ι → Bool) → ℝ} (hq : q ∈ lowDegree ℝ ι 1) :
    (fun p : (ι ⊕ Fin L) → Bool ↦
      discretizationObj f d lam lam' (q (p ∘ Sum.inl)) (p ∘ Sum.inr)) ∈
      lowDegree ℝ (ι ⊕ Fin L) 2 := by
  have hlin1 : (fun p : (ι ⊕ Fin L) → Bool ↦
      ∑ l : Fin L, f (d l) * bitVal ℝ (p (Sum.inr l))) ∈ lowDegree ℝ (ι ⊕ Fin L) 2 := by
    refine lowDegree_mono (by decide : 1 ≤ 2) ?_
    refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin L)) _ fun l _ ↦ ?_
    exact (lowDegree ℝ (ι ⊕ Fin L) 1).smul_mem (f (d l))
      (bitVal_mem_lowDegree (R := ℝ) (Sum.inr l))
  have hds : (fun p : (ι ⊕ Fin L) → Bool ↦
      ∑ l : Fin L, d l * bitVal ℝ (p (Sum.inr l))) ∈ lowDegree ℝ (ι ⊕ Fin L) 1 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin L)) _ fun l _ ↦ ?_
    exact (lowDegree ℝ (ι ⊕ Fin L) 1).smul_mem (d l)
      (bitVal_mem_lowDegree (R := ℝ) (Sum.inr l))
  have hqPull : (fun p : (ι ⊕ Fin L) → Bool ↦ q (p ∘ Sum.inl)) ∈
      lowDegree ℝ (ι ⊕ Fin L) 1 := comp_reindex_mem_lowDegree hq Sum.inl
  have hpen1 : (fun p : (ι ⊕ Fin L) → Bool ↦
      lam * (∑ l : Fin L, d l * bitVal ℝ (p (Sum.inr l)) - q (p ∘ Sum.inl)) ^ 2) ∈
      lowDegree ℝ (ι ⊕ Fin L) 2 := by
    have hdiff : (fun p : (ι ⊕ Fin L) → Bool ↦
        ∑ l : Fin L, d l * bitVal ℝ (p (Sum.inr l)) - q (p ∘ Sum.inl)) ∈
        lowDegree ℝ (ι ⊕ Fin L) 1 := (lowDegree ℝ (ι ⊕ Fin L) 1).sub_mem hds hqPull
    exact (lowDegree ℝ (ι ⊕ Fin L) 2).smul_mem lam (sq_mem_lowDegree_two hdiff)
  have hsSum : (fun p : (ι ⊕ Fin L) → Bool ↦
      ∑ l : Fin L, bitVal ℝ (p (Sum.inr l)) - 1) ∈ lowDegree ℝ (ι ⊕ Fin L) 1 := by
    have hsum : (fun p : (ι ⊕ Fin L) → Bool ↦
        ∑ l : Fin L, bitVal ℝ (p (Sum.inr l))) ∈ lowDegree ℝ (ι ⊕ Fin L) 1 :=
      finset_sum_mem_lowDegree (Finset.univ : Finset (Fin L)) _ fun l _ ↦
        bitVal_mem_lowDegree (R := ℝ) (Sum.inr l)
    exact (lowDegree ℝ (ι ⊕ Fin L) 1).sub_mem hsum (const_mem_lowDegree (R := ℝ) 1 1)
  have hpen2 : (fun p : (ι ⊕ Fin L) → Bool ↦
      lam' * (∑ l : Fin L, bitVal ℝ (p (Sum.inr l)) - 1) ^ 2) ∈
      lowDegree ℝ (ι ⊕ Fin L) 2 :=
    (lowDegree ℝ (ι ⊕ Fin L) 2).smul_mem lam' (sq_mem_lowDegree_two hsSum)
  exact (lowDegree ℝ (ι ⊕ Fin L) 2).sub_mem
    ((lowDegree ℝ (ι ⊕ Fin L) 2).sub_mem hlin1 hpen1) hpen2

/-! ### Multi-term discretization (Eq. (5), `main.tex:139-143`) -/

/-- Multi-term one-hot discretization objective from Eq. (5) (`main.tex:139-143`):
`∑_{k=1}^K { ∑_{l=1}^L c_k f(d_{k,l}) s_{k,l} - λ_k (∑_l d_{k,l} s_{k,l} - q_k(x))^2
  - λ'_k (∑_l s_{k,l} - 1)^2 }`. -/
def multiDiscretizationObj {ι : Type*} {K L : ℕ}
    (c : Fin K → ℝ) (f : ℝ → ℝ) (d : Fin K → Fin L → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (lam lam' : Fin K → ℝ)
    (x : ι → Bool) (s : Fin K → Fin L → Bool) : ℝ :=
  ∑ k : Fin K, discretizationObj (fun u ↦ c k * f u) (d k) (lam k) (lam' k) (q k x) (s k)

/-- Inner maximization of Eq. (5) for any fixed assignment `x : ι → Bool`:
maximizing `multiDiscretizationObj` over `s ∈ {0, 1}^{K × L}` recovers `F(x)`. -/
theorem isGreatest_multiDiscretizationObj_fixed {ι : Type*} {K L : ℕ}
    (c : Fin K → ℝ) (f : ℝ → ℝ) (d : Fin K → Fin L → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) {lam lam' : Fin K → ℝ}
    (x : ι → Bool) (l₀ : Fin K → Fin L)
    (hq : ∀ k : Fin K, q k x = d k (l₀ k))
    (hlam0 : ∀ k : Fin K, 0 ≤ lam k)
    (hlam : ∀ k : Fin K, ∀ l : Fin L, d k l ≠ d k (l₀ k) →
      c k * f (d k l) - c k * f (d k (l₀ k)) ≤ lam k * (d k l - d k (l₀ k)) ^ 2)
    (hlam' : ∀ k : Fin K,
      (∑ l : Fin L, max (c k * f (d k l)) 0) - c k * f (d k (l₀ k)) ≤ lam' k) :
    IsGreatest (Set.range (multiDiscretizationObj c f d q lam lam' x))
      (targetObjective c f q x) := by
  refine ⟨⟨fun k ↦ oneHot (l₀ k), ?_⟩, ?_⟩
  · unfold multiDiscretizationObj
    rw [targetObjective_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hq k, discretizationObj_oneHot]
  · rintro _ ⟨s, rfl⟩
    unfold multiDiscretizationObj
    rw [targetObjective_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hq k]
    have hg := isGreatest_discretizationObj (fun u ↦ c k * f u) (d k) (l₀ k)
      (hlam0 k) (hlam k) (hlam' k)
    exact hg.2 ⟨s k, rfl⟩

/-- Global maximization equivalence of Eq. (5) (`main.tex:139-143`):
`max_x F(x) = max_{x, s} multiDiscretizationObj(x, s)` under uniform level coverage and penalty
bounds. -/
theorem isGreatest_multiDiscretizationObj_iff {ι : Type*} {K L : ℕ}
    (c : Fin K → ℝ) (f : ℝ → ℝ) (d : Fin K → Fin L → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) {lam lam' : Fin K → ℝ}
    (hcover : ∀ x : ι → Bool, ∀ k : Fin K, ∃ l₀ : Fin L, q k x = d k l₀)
    (hlam0 : ∀ k : Fin K, 0 ≤ lam k)
    (hlam : ∀ k : Fin K, ∀ l₀ l : Fin L, d k l ≠ d k l₀ →
      c k * f (d k l) - c k * f (d k l₀) ≤ lam k * (d k l - d k l₀) ^ 2)
    (hlam' : ∀ k : Fin K, ∀ l₀ : Fin L,
      (∑ l : Fin L, max (c k * f (d k l)) 0) - c k * f (d k l₀) ≤ lam' k)
    (v : ℝ) :
    IsGreatest (Set.range (targetObjective c f q)) v ↔
      IsGreatest
        (Set.range fun p : (ι → Bool) × (Fin K → Fin L → Bool) ↦
          multiDiscretizationObj c f d q lam lam' p.1 p.2) v := by
  have hinner : ∀ x : ι → Bool,
      IsGreatest (Set.range (multiDiscretizationObj c f d q lam lam' x))
        (targetObjective c f q x) := by
    intro x
    choose l₀ hl₀ using hcover x
    exact isGreatest_multiDiscretizationObj_fixed c f d q x l₀ hl₀ hlam0
      (fun k l hne ↦ hlam k (l₀ k) l hne) (fun k ↦ hlam' k (l₀ k))
  constructor
  · rintro ⟨⟨x₀, rfl⟩, hupper⟩
    obtain ⟨s₀, hs₀⟩ := (hinner x₀).1
    refine ⟨⟨(x₀, s₀), hs₀⟩, ?_⟩
    rintro _ ⟨⟨x, s⟩, rfl⟩
    exact ((hinner x).2 ⟨s, rfl⟩).trans (hupper ⟨x, rfl⟩)
  · rintro ⟨⟨⟨x₀, s₀⟩, rfl⟩, hupper⟩
    have hle : multiDiscretizationObj c f d q lam lam' x₀ s₀ ≤ targetObjective c f q x₀ :=
      (hinner x₀).2 ⟨s₀, rfl⟩
    obtain ⟨s₁, hs₁⟩ := (hinner x₀).1
    have hge : targetObjective c f q x₀ ≤ multiDiscretizationObj c f d q lam lam' x₀ s₀ := by
      rw [← hs₁]
      exact hupper ⟨(x₀, s₁), rfl⟩
    have heq : targetObjective c f q x₀ = multiDiscretizationObj c f d q lam lam' x₀ s₀ :=
      le_antisymm hge hle
    refine ⟨⟨x₀, heq⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs⟩ := (hinner x).1
    rw [← hs]
    exact hupper ⟨(x, s), rfl⟩

/-- `sSup` global maximization equality for Eq. (5) on finite binary domains `ι`. -/
theorem multiDiscretization_sSup_eq {ι : Type*} [Finite ι] {K L : ℕ}
    (c : Fin K → ℝ) (f : ℝ → ℝ) (d : Fin K → Fin L → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) {lam lam' : Fin K → ℝ}
    (hcover : ∀ x : ι → Bool, ∀ k : Fin K, ∃ l₀ : Fin L, q k x = d k l₀)
    (hlam0 : ∀ k : Fin K, 0 ≤ lam k)
    (hlam : ∀ k : Fin K, ∀ l₀ l : Fin L, d k l ≠ d k l₀ →
      c k * f (d k l) - c k * f (d k l₀) ≤ lam k * (d k l - d k l₀) ^ 2)
    (hlam' : ∀ k : Fin K, ∀ l₀ : Fin L,
      (∑ l : Fin L, max (c k * f (d k l)) 0) - c k * f (d k l₀) ≤ lam' k) :
    sSup (Set.range (targetObjective c f q)) =
      sSup (Set.range fun p : (ι → Bool) × (Fin K → Fin L → Bool) ↦
        multiDiscretizationObj c f d q lam lam' p.1 p.2) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ι → Bool)) (targetObjective c f q)
      Finset.univ_nonempty
  have hv : IsGreatest (Set.range (targetObjective c f q)) (targetObjective c f q x₀) := by
    refine ⟨⟨x₀, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hx₀ x (Finset.mem_univ x)
  have hv' := (isGreatest_multiDiscretizationObj_iff c f d q hcover hlam0 hlam hlam' _).mp hv
  rw [hv.csSup_eq, hv'.csSup_eq]

/-- Whenever every scalar map `q_k` is affine (`lowDegree ℝ ι 1`), the multi-term discretization
objective (Eq. (5)) is a genuine QUBO (`lowDegree ℝ (ι ⊕ (Fin K × Fin L)) 2`) using
`K * L` auxiliary binary variables (`main.tex:139-147`). -/
theorem multiDiscretizationObj_mem_lowDegree_two {ι : Type*} {K L : ℕ}
    (c : Fin K → ℝ) (f : ℝ → ℝ) (d : Fin K → Fin L → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (lam lam' : Fin K → ℝ)
    (hq : ∀ k : Fin K, q k ∈ lowDegree ℝ ι 1) :
    (fun p : (ι ⊕ (Fin K × Fin L)) → Bool ↦
      multiDiscretizationObj c f d q lam lam' (p ∘ Sum.inl)
        (fun k l ↦ p (Sum.inr (k, l)))) ∈
      lowDegree ℝ (ι ⊕ (Fin K × Fin L)) 2 := by
  unfold multiDiscretizationObj
  refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin K)) _ fun k _ ↦ ?_
  have hk := discretizationObj_mem_lowDegree_two (fun u ↦ c k * f u) (d k) (lam k) (lam' k) (hq k)
  let e : ι ⊕ Fin L → ι ⊕ (Fin K × Fin L) := Sum.map id (fun l ↦ (k, l))
  have hpull := comp_reindex_mem_lowDegree hk e
  have heq : (fun p : (ι ⊕ (Fin K × Fin L)) → Bool ↦
        discretizationObj (fun u ↦ c k * f u) (d k) (lam k) (lam' k) (q k (p ∘ Sum.inl))
          (fun l ↦ p (Sum.inr (k, l)))) =
      (fun y : (ι ⊕ (Fin K × Fin L)) → Bool ↦
        discretizationObj (fun u ↦ c k * f u) (d k) (lam k) (lam' k)
          (q k ((fun i ↦ y (e i)) ∘ Sum.inl)) ((fun i ↦ y (e i)) ∘ Sum.inr)) := rfl
  rw [heq]
  exact hpull

/-- Cardinality of the auxiliary binary variable set in Eq. (5) is `K * L` (`main.tex:141,147`). -/
theorem card_discretization_aux (K L : ℕ) :
    Fintype.card (Fin K × Fin L) = K * L := by
  simp

end Papers.arxiv_2506_08448
