module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14347.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import PaperLib.Probability.Concentration.PoissonTail
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Distribution Optimality (Moment-Method Lower Bound)

Formalizes Section 4.3 (`imposs.tex:216-299`, `lem:imp_mmt`) of Bogdanov, Chatterjee, Li, and
Vasudevan, *Decoding Balanced Linear Codes With Preprocessing* (`arXiv:2510.14347`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14347.fourierHat`: Fourier bias `D̂(w) = E_{X ~ D}[(-1)^⟨X, w⟩]`.
* `Papers.arxiv_2510_14347.signSymmetrize`: sign-symmetrization `D_sym` of `D` over `𝔽₂^m`.
* `Papers.arxiv_2510_14347.lem_imp_mmt_without_beta_m_ge_one_counterexample`: Case-1
  counterexample showing that for odd `m` with `β m < 1` (`m = 9, β = 1/18, η = 2/9`) and `γ → 1⁻`,
  no `β`-balanced vector exists in `𝔽₂^m` even when `m > c ln(2/β) ln(1/γ) / (β^2 η)`.
* `Papers.arxiv_2510_14347.exists_isBalancedVec_fourierHat_ge`: `lem:imp_mmt`
  (`imposs.tex:224-228`) showing that for `1 ≤ β m`, any distribution with Fourier bias `≥ γ` on
  all words of weight `≤ η m` must have bias `≥ exp(-ln(2/β) ln(1/γ) / η)` on some `β`-balanced
  word whenever `m > c * ln(2/β) * ln(1/γ) / (β^2 * η)`.

## Source correspondence

* `imposs.tex:216-299` — `sec:optdist` and `lem:imp_mmt`.

## Formalization notes

* When `m` is odd and `β m < 1`, `[(1 - β)m / 2, (1 + β)m / 2]` has no integers even though
  `c ln(2/β) ln(1/γ) / (β^2 η) → 0` as `γ → 1⁻` (`lem_imp_mmt_without_beta_m_ge_one_counterexample`,
  `m = 9`); `exists_isBalancedVec_fourierHat_ge` adds `1 ≤ β m` and handles odd Poisson draws
  (via `signSymmetrize`) and small `ln(2/β) ln(1/γ) / η`. See `Papers/arxiv_2510_14347/README.md`.
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal Nat
open PaperLib MeasureTheory ProbabilityTheory TauCeti

local instance instFactNatPrimeTwoDistOpt : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The Fourier coefficient `D̂(w) = E_{X ~ D}[(-1)^⟨X, w⟩]` of a distribution `D` over `𝔽₂^m`. -/
noncomputable def fourierHat {m : ℕ} (D : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) : ℝ :=
  ∑ x : Fin m → ZMod 2, (D x).toReal * (-1 : ℝ) ^ (bitInner x w).val

lemma fourierHat_def {m : ℕ} (D : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    fourierHat D w =
      ∑ x : Fin m → ZMod 2, (D x).toReal * (-1 : ℝ) ^ (bitInner x w).val := by
  rfl

private lemma sum_pmf_toReal {α : Type*} [Fintype α] (D : PMF α) :
    ∑ x : α, (D x).toReal = 1 := by
  have h1 : (∑ x : α, D x) = 1 := by
    rw [← tsum_fintype (L := .unconditional _)]
    exact D.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset α), D x ≠ ⊤ := fun x _ ↦ D.apply_ne_top x
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at h2
  exact h2

@[simp]
lemma fourierHat_zero {m : ℕ} (D : PMF (Fin m → ZMod 2)) : fourierHat D 0 = 1 := by
  rw [fourierHat_def]
  simp [bitInner_zero_right, sum_pmf_toReal]

lemma abs_fourierHat_le_one {m : ℕ} (D : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    |fourierHat D w| ≤ 1 := by
  rw [fourierHat_def]
  calc |∑ x : Fin m → ZMod 2, (D x).toReal * (-1 : ℝ) ^ (bitInner x w).val|
      ≤ ∑ x : Fin m → ZMod 2, |(D x).toReal * (-1 : ℝ) ^ (bitInner x w).val| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin m → ZMod 2, (D x).toReal := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_nonneg ENNReal.toReal_nonneg]
    _ = 1 := sum_pmf_toReal D

lemma fourierHat_le_one {m : ℕ} (D : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    fourierHat D w ≤ 1 :=
  (abs_le.mp (abs_fourierHat_le_one D w)).2

lemma neg_one_le_fourierHat {m : ℕ} (D : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    -1 ≤ fourierHat D w :=
  (abs_le.mp (abs_fourierHat_le_one D w)).1

private def allOnesVec (m : ℕ) : Fin m → ZMod 2 :=
  fun _ ↦ 1

private lemma add_allOnesVec_add_allOnesVec {m : ℕ} (x : Fin m → ZMod 2) :
    x + allOnesVec m + allOnesVec m = x := by
  ext i
  simp [allOnesVec, add_assoc, CharTwo.add_self_eq_zero]

private lemma zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma neg_one_pow_val_zmod_two (a : ZMod 2) :
    (-1 : ℝ) ^ a.val = if a = 0 then 1 else -1 := by
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · simp [ZMod.val_one]

private lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · simp
  · simp [ZMod.val_one]
  · simp [ZMod.val_one]
  · simp [CharTwo.add_self_eq_zero, ZMod.val_one]

private lemma neg_one_pow_val_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℝ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_one_pow_val_add, ih]

private lemma hammingNorm_cast_zmod_two {m : ℕ} (w : Fin m → ZMod 2) :
    (hammingNorm w : ZMod 2) = ∑ i : Fin m, w i := by
  classical
  rw [TauCeti.hammingNorm_eq_card_toFinset_support]
  have hsub : (Function.support w).toFinset = Finset.univ.filter (fun i : Fin m ↦ w i = 1) := by
    ext i
    simp only [Set.mem_toFinset, Function.mem_support, ne_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases zmod_two_cases (w i) with h | h <;> simp [h]
  rw [hsub, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_cases (w i) with h | h <;> simp [h]

private lemma bitInner_allOnesVec {m : ℕ} (w : Fin m → ZMod 2) :
    bitInner (allOnesVec m) w = (hammingNorm w : ZMod 2) := by
  rw [bitInner_def, hammingNorm_cast_zmod_two]
  simp [dotProduct, allOnesVec]

/-- Sign-symmetrization `D_sym` of `D`: draws `x ~ D` and flips all bits (`x ↦ x + 1`) with
probability `1/2`, zeroing out all odd-weight Fourier coefficients while preserving even-weight
ones. -/
noncomputable def signSymmetrize {m : ℕ} (D : PMF (Fin m → ZMod 2)) :
    PMF (Fin m → ZMod 2) :=
  PMF.ofFintype (fun x ↦ (D x + D (x + (fun _ ↦ 1))) / 2) (by
    have hbij : ∑ x : Fin m → ZMod 2, D (x + (fun _ ↦ 1)) = ∑ x : Fin m → ZMod 2, D x := by
      refine Fintype.sum_equiv (Equiv.addRight (fun _ ↦ 1)) _ _ fun x ↦ ?_
      simp
    have hD : ∑ x : Fin m → ZMod 2, D x = 1 := by
      rw [← tsum_fintype (L := .unconditional _)]
      exact D.tsum_coe
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hbij, hD]
    rw [← two_mul, mul_one]
    exact ENNReal.inv_mul_cancel two_ne_zero (by simp))

@[simp]
lemma signSymmetrize_apply {m : ℕ} (D : PMF (Fin m → ZMod 2)) (x : Fin m → ZMod 2) :
    signSymmetrize D x = (D x + D (x + (fun _ ↦ 1))) / 2 :=
  PMF.ofFintype_apply _ x

private lemma signSymmetrize_add_allOnes {m : ℕ} (D : PMF (Fin m → ZMod 2))
    (x : Fin m → ZMod 2) :
    signSymmetrize D (x + allOnesVec m) = signSymmetrize D x := by
  rw [signSymmetrize_apply, signSymmetrize_apply]
  change (D (x + allOnesVec m) + D (x + allOnesVec m + allOnesVec m)) / 2 =
    (D x + D (x + allOnesVec m)) / 2
  rw [add_allOnesVec_add_allOnesVec, add_comm (D (x + allOnesVec m)) (D x)]

/-- Fourier coefficients of `signSymmetrize D` match those of `D` on even-weight words and vanish
on odd-weight words. -/
theorem fourierHat_signSymmetrize {m : ℕ} (D : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    fourierHat (signSymmetrize D) w =
      if Even (hammingNorm w) then fourierHat D w else 0 := by
  rw [fourierHat_def]
  have hterm : ∀ x : Fin m → ZMod 2,
      (signSymmetrize D x).toReal * (-1 : ℝ) ^ (bitInner x w).val =
        ((D x).toReal * (-1 : ℝ) ^ (bitInner x w).val +
          (D (x + allOnesVec m)).toReal * (-1 : ℝ) ^ (bitInner x w).val) / 2 := by
    intro x
    rw [signSymmetrize_apply]
    change ((D x + D (x + allOnesVec m)) / 2).toReal * (-1 : ℝ) ^ (bitInner x w).val = _
    rw [ENNReal.toReal_div, ENNReal.toReal_add (D.apply_ne_top _) (D.apply_ne_top _)]
    norm_num
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  have hshift : ∑ x : Fin m → ZMod 2,
      (D (x + allOnesVec m)).toReal * (-1 : ℝ) ^ (bitInner x w).val =
      (-1 : ℝ) ^ (bitInner (allOnesVec m) w).val * fourierHat D w := by
    have heq : ∑ x : Fin m → ZMod 2,
        (D (x + allOnesVec m)).toReal * (-1 : ℝ) ^ (bitInner x w).val =
        ∑ y : Fin m → ZMod 2,
          (D y).toReal * (-1 : ℝ) ^ (bitInner (y + allOnesVec m) w).val := by
      refine Fintype.sum_equiv (Equiv.addRight (allOnesVec m)) _ _ fun x ↦ ?_
      simp [add_allOnesVec_add_allOnesVec]
    rw [heq, fourierHat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [bitInner_add_left, neg_one_pow_val_add]
    ring
  rw [hshift, ← fourierHat_def, bitInner_allOnesVec]
  by_cases he : Even (hammingNorm w)
  · have hz : ((hammingNorm w : ZMod 2)) = 0 := ZMod.natCast_eq_zero_iff_even.mpr he
    simp only [he, ↓reduceIte, hz, ZMod.val_zero, pow_zero, one_mul]
    ring
  · have hz : ((hammingNorm w : ZMod 2)) = 1 :=
      (zmod_two_cases _).resolve_left (fun h ↦ he (ZMod.natCast_eq_zero_iff_even.mp h))
    simp only [he, ↓reduceIte, hz, ZMod.val_one, pow_one, neg_one_mul]
    ring

/-! ### Branch 1: Small `u` (`u < 3 / 2`) -/

private lemma bitInner_sum_right {m s : ℕ} (x : Fin m → ZMod 2)
    (v : Fin s → Fin m → ZMod 2) :
    bitInner x (∑ j : Fin s, v j) = ∑ j : Fin s, bitInner x (v j) := by
  simp only [bitInner_def, dotProduct]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma one_sub_fourierHat_sum_le {m s : ℕ} (D : PMF (Fin m → ZMod 2))
    (v : Fin s → Fin m → ZMod 2) :
    1 - fourierHat D (∑ j : Fin s, v j) ≤ ∑ j : Fin s, (1 - fourierHat D (v j)) := by
  have hrew : ∀ u : Fin m → ZMod 2,
      1 - fourierHat D u =
        ∑ x : Fin m → ZMod 2, (D x).toReal * (1 - (-1 : ℝ) ^ (bitInner x u).val) := by
    intro u
    rw [fourierHat_def]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pmf_toReal]
  rw [hrew]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hchar : ∀ a : ZMod 2,
      1 - (-1 : ℝ) ^ a.val = 2 * (if a = 1 then (1 : ℝ) else 0) := by
    intro a
    rcases zmod_two_cases a with rfl | rfl
    · simp
    · simp [ZMod.val_one]; norm_num
  simp_rw [hchar, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [bitInner_sum_right]
  by_cases h1 : (∑ j : Fin s, bitInner x (v j)) = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    have hex : ∃ j₀ : Fin s, bitInner x (v j₀) = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ j : Fin s, bitInner x (v j) = 0 := fun j ↦
        (zmod_two_cases _).resolve_right (hnone j)
      have hsum0 : ∑ j : Fin s, bitInner x (v j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ h0 j
      rw [hsum0] at h1
      exact zero_ne_one h1
    obtain ⟨j₀, hj₀⟩ := hex
    calc (1 : ℝ) = if bitInner x (v j₀) = 1 then (1 : ℝ) else 0 := by simp [hj₀]
      _ ≤ ∑ j : Fin s, (if bitInner x (v j) = 1 then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun j : Fin s ↦ if bitInner x (v j) = 1 then (1 : ℝ) else 0)
          (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j₀)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num

private lemma hammingNorm_prefixVec {m k : ℕ} (hk : k ≤ m) :
    hammingNorm (fun i : Fin m ↦ if i.val < k then (1 : ZMod 2) else 0) = k := by
  classical
  rw [TauCeti.hammingNorm_eq_card_toFinset_support]
  have hsub :
      (Function.support (fun i : Fin m ↦ if i.val < k then (1 : ZMod 2) else 0)).toFinset =
        Finset.univ.filter (fun i : Fin m ↦ i.val < k) := by
    ext i
    simp
  rw [hsub]
  have hbij : (Finset.univ.filter (fun i : Fin m ↦ i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro n hn
      have hnk : n < k := Finset.mem_range.mp hn
      refine ⟨⟨n, lt_of_lt_of_le hnk hk⟩, ?_, rfl⟩
      simp [hnk]
  rw [hbij, Finset.card_range]

private lemma prefixVec_decompose {m k t : ℕ} (ht : 0 < t) :
    let s := (k + t - 1) / t
    let v : Fin s → Fin m → ZMod 2 := fun j i ↦
      if j.val * t ≤ i.val ∧ i.val < min ((j.val + 1) * t) k then 1 else 0
    (fun i : Fin m ↦ if i.val < k then (1 : ZMod 2) else 0) = ∑ j : Fin s, v j ∧
      ∀ j : Fin s, hammingNorm (v j) ≤ t := by
  intro s v
  constructor
  · ext i
    rw [Finset.sum_apply]
    by_cases hik : i.val < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h)]
      have hst : k ≤ s * t := by
        dsimp only [s]
        have hdiv := Nat.lt_mul_div_succ (k + t - 1) ht
        rw [Nat.mul_comm] at hdiv
        have hmul : (t + (k + t - 1) / t * t) = ((k + t - 1) / t + 1) * t := by ring
        omega
      have hj0_lt : i.val / t < s := (Nat.div_lt_iff_lt_mul ht).mpr (lt_of_lt_of_le hik hst)
      let j₀ : Fin s := ⟨i.val / t, hj0_lt⟩
      have huniq : ∀ j : Fin s,
          (j.val * t ≤ i.val ∧ i.val < min ((j.val + 1) * t) k) ↔ j = j₀ := by
        intro j
        constructor
        · rintro ⟨h1, h2⟩
          have h2' : i.val < (j.val + 1) * t := lt_of_lt_of_le h2 (min_le_left _ _)
          have hj_le : j.val ≤ i.val / t := (Nat.le_div_iff_mul_le ht).mpr h1
          have hi_lt : i.val / t < j.val + 1 := (Nat.div_lt_iff_lt_mul ht).mpr h2'
          ext
          change j.val = i.val / t
          omega
        · intro hj
          subst hj
          have hlt := Nat.lt_mul_div_succ i.val ht
          have hmul : (i.val / t + 1) * t = t * (i.val / t + 1) := Nat.mul_comm _ _
          refine ⟨Nat.div_mul_le_self i.val t, lt_min (hmul ▸ hlt) hik⟩
      rw [Finset.sum_eq_single j₀]
      · have hcond : j₀.val * t ≤ i.val ∧ i.val < min ((j₀.val + 1) * t) k :=
          (huniq j₀).mpr rfl
        dsimp only [v]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hcond h).symm
      · intro j _ hne
        have hnot : ¬ (j.val * t ≤ i.val ∧ i.val < min ((j.val + 1) * t) k) :=
          fun h ↦ hne ((huniq j).mp h)
        dsimp only [v]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hnot : ¬ (j.val * t ≤ i.val ∧ i.val < min ((j.val + 1) * t) k) := by
        rintro ⟨_, h2⟩
        exact hik (lt_of_lt_of_le h2 (min_le_right _ _))
      dsimp only [v]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  · intro j
    classical
    rw [TauCeti.hammingNorm_eq_card_toFinset_support]
    have hsub : (Function.support (v j)).toFinset ⊆
        Finset.univ.filter (fun i : Fin m ↦ j.val * t ≤ i.val ∧ i.val < (j.val + 1) * t) := by
      intro i hi
      simp only [Set.mem_toFinset, Function.mem_support, ne_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi ⊢
      dsimp only [v] at hi
      split_ifs at hi with h
      · exact ⟨h.1, lt_of_lt_of_le h.2 (min_le_left _ _)⟩
      · exact absurd rfl hi
    refine (Finset.card_le_card hsub).trans ?_
    have hinj :
        (Finset.univ.filter (fun i : Fin m ↦ j.val * t ≤ i.val ∧ i.val < (j.val + 1) * t)).card ≤
          (Finset.range t).card := by
      have hadd : (j.val + 1) * t = j.val * t + t := by ring
      refine Finset.card_le_card_of_injOn (fun i ↦ i.val - j.val * t) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hadd] at hi
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        rw [hadd] at hi₁ hi₂
        dsimp only at heq
        ext
        omega
    rwa [Finset.card_range] at hinj

private lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 2) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have hexp34 : (269 : ℝ) / 128 ≤ Real.exp (3 / 4 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 4
    have heval : (∑ i ∈ Finset.range 4, (3 / 4 : ℝ) ^ i / (i ! : ℝ)) = 269 / 128 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp_neg : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
    have hsq : Real.exp (3 / 2 : ℝ) = Real.exp (3 / 4 : ℝ) * Real.exp (3 / 4 : ℝ) := by
      rw [← Real.exp_add]
      ring_nf
    have hlb : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      rw [hsq]
      nlinarith
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-x)) := by
    have h1 := (convexOn_exp).comp_affineMap ((-AffineMap.id ℝ ℝ))
    simpa [Function.comp_def] using h1
  let a : ℝ := (2 / 3 : ℝ) * u
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have hu_eq : u = (1 - a) • (0 : ℝ) + a • (3 / 2 : ℝ) := by
    change u = (1 - a) * 0 + a * (3 / 2 : ℝ)
    dsimp [a]
    ring
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (3 / 2 : ℝ)) h1a ha0 (by linarith)
  rw [← hu_eq] at hineq
  simp only [smul_eq_mul, neg_zero, Real.exp_zero, mul_one] at hineq
  have hineq2 : Real.exp (-u) ≤ (1 - a) + a * (1 / 4 : ℝ) := by
    refine hineq.trans ?_
    gcongr
  have hrhs : (1 - a) + a * (1 / 4 : ℝ) = 1 - u / 2 := by
    dsimp [a]
    ring
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma lem_imp_mmt_small_u {m : ℕ} {β γ η : ℝ} (D : PMF (Fin m → ZMod 2))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hbm : 1 ≤ β * (m : ℝ))
    (ht : ∃ t : ℕ, 0 < t ∧ Even t ∧ (t : ℝ) = η * (m : ℝ))
    (hlight : ∀ w : Fin m → ZMod 2, (hammingNorm w : ℝ) ≤ η * (m : ℝ) → γ ≤ fourierHat D w)
    (hu_lt : Real.log (2 / β) * Real.log (1 / γ) / η < 3 / 2) :
    ∃ w : Fin m → ZMod 2, IsBalancedVec β w ∧
      Real.exp (-(Real.log (2 / β) * Real.log (1 / γ) / η)) ≤ fourierHat D w := by
  obtain ⟨t, ht_pos, _ht_even, ht_eq⟩ := ht
  let u : ℝ := Real.log (2 / β) * Real.log (1 / γ) / η
  have hm_pos : (0 : ℝ) < m := by nlinarith
  have h2β : 1 < 2 / β := by rw [one_lt_div hβ0]; linarith
  have h1γ : 1 < 1 / γ := by rw [one_lt_div hγ0]; exact hγ1
  have hu_pos : 0 < u := div_pos (mul_pos (Real.log_pos h2β) (Real.log_pos h1γ)) hη0
  let k : ℕ := Nat.ceil ((1 - β) * (m : ℝ) / 2)
  have hnonneg : 0 ≤ (1 - β) * (m : ℝ) / 2 := by nlinarith
  have hk_le_m : k ≤ m := Nat.ceil_le.mpr (by nlinarith)
  let w : Fin m → ZMod 2 := fun i ↦ if i.val < k then 1 else 0
  have hwt : hammingNorm w = k := hammingNorm_prefixVec hk_le_m
  have hw_bal : IsBalancedVec β w := by
    rw [isBalancedVec_def, hwt]
    constructor
    · exact Nat.le_ceil _
    · have hk_lt := Nat.ceil_lt_add_one hnonneg
      linarith
  refine ⟨w, hw_bal, ?_⟩
  let s : ℕ := (k + t - 1) / t
  let v : Fin s → Fin m → ZMod 2 := fun j i ↦
    if j.val * t ≤ i.val ∧ i.val < min ((j.val + 1) * t) k then 1 else 0
  have hdecomp := prefixVec_decompose (m := m) (k := k) ht_pos
  have hw_sum : w = ∑ j : Fin s, v j := hdecomp.1
  have hv_wt : ∀ j : Fin s, hammingNorm (v j) ≤ t := hdecomp.2
  have h1m : 1 - fourierHat D w ≤ (s : ℝ) * (1 - γ) := by
    calc 1 - fourierHat D w
        = 1 - fourierHat D (∑ j : Fin s, v j) := by rw [hw_sum]
      _ ≤ ∑ j : Fin s, (1 - fourierHat D (v j)) := one_sub_fourierHat_sum_le D v
      _ ≤ ∑ _j : Fin s, (1 - γ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : (hammingNorm (v j) : ℝ) ≤ η * (m : ℝ) := by
            rw [← ht_eq]
            exact_mod_cast hv_wt j
          linarith [hlight (v j) hle]
      _ = (s : ℝ) * (1 - γ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1γ_le : 1 - γ ≤ Real.log (1 / γ) := by
    have hlog := Real.log_le_sub_one_of_pos hγ0
    rw [Real.log_div one_ne_zero hγ0.ne', Real.log_one, zero_sub]
    linarith
  have hs_le : (s : ℝ) ≤ (1 - β) / (2 * η) + 1 := by
    have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have hk_lt : (k : ℝ) < (1 - β) * (m : ℝ) / 2 + 1 := Nat.ceil_lt_add_one hnonneg
    have hs_mul : (s : ℝ) * (t : ℝ) ≤ (k : ℝ) + (t : ℝ) - 1 := by
      have hdiv_le : s * t ≤ k + t - 1 := Nat.div_mul_le_self (k + t - 1) t
      have hkt1 : 1 ≤ k + t := by omega
      have hcast : ((s * t : ℕ) : ℝ) ≤ ((k + t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_le
      rw [Nat.cast_mul, Nat.cast_sub hkt1, Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hs_div : (s : ℝ) ≤ ((k : ℝ) + (t : ℝ) - 1) / (t : ℝ) :=
      (le_div_iff₀ ht_real).mpr hs_mul
    have hrhs_lt : ((k : ℝ) + (t : ℝ) - 1) / (t : ℝ) < (1 - β) / (2 * η) + 1 := by
      have hnum : (k : ℝ) + (t : ℝ) - 1 < (1 - β) * (m : ℝ) / 2 + (t : ℝ) := by linarith
      have hdiv_lt : ((k : ℝ) + (t : ℝ) - 1) / (t : ℝ) <
          ((1 - β) * (m : ℝ) / 2 + (t : ℝ)) / (t : ℝ) := div_lt_div_of_pos_right hnum ht_real
      have halg : ((1 - β) * (m : ℝ) / 2 + (t : ℝ)) / (t : ℝ) = (1 - β) / (2 * η) + 1 := by
        rw [ht_eq]
        field_simp [hη0.ne', hm_pos.ne']
      exact hdiv_lt.trans_eq halg
    exact hs_div.trans hrhs_lt.le
  have hlog2β_lb : (1 - β) + 2 * η ≤ Real.log (2 / β) := by
    have hlogβ : 1 - β ≤ -Real.log β := by linarith [Real.log_le_sub_one_of_pos hβ0]
    have h2 : Real.log (2 / β) = Real.log 2 - Real.log β := Real.log_div two_ne_zero hβ0.ne'
    linarith [half_lt_log_two]
  have hs_prod : (s : ℝ) * (1 - γ) ≤ u / 2 := by
    have hlog_pos : 0 < Real.log (2 / β) := Real.log_pos h2β
    calc (s : ℝ) * (1 - γ)
        ≤ ((1 - β) / (2 * η) + 1) * Real.log (1 / γ) :=
          mul_le_mul hs_le h1γ_le (by linarith) (by positivity)
      _ = u * (((1 - β) + 2 * η) / (2 * Real.log (2 / β))) := by
          dsimp [u]
          field_simp [hη0.ne', hlog_pos.ne']
      _ ≤ u * (1 / 2) := by
          have hfrac : ((1 - β) + 2 * η) / (2 * Real.log (2 / β)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          exact mul_le_mul_of_nonneg_left hfrac hu_pos.le
      _ = u / 2 := by ring
  have hexp_u : Real.exp (-u) ≤ 1 - u / 2 :=
    exp_neg_le_one_sub_half hu_pos.le hu_lt.le
  change Real.exp (-u) ≤ fourierHat D w
  linarith

/-! ### Branch 2: Main branch (`3 / 2 ≤ u`) -/

private def coordSign {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) : ℝ :=
  if x i = 0 then 1 else -1

private lemma coordSign_eq_neg_one_pow {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) :
    coordSign x i = (-1 : ℝ) ^ (x i).val := by
  dsimp [coordSign]
  rw [neg_one_pow_val_zmod_two]

private lemma coordSign_add_allOnesVec {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) :
    coordSign (x + allOnesVec m) i = -coordSign x i := by
  dsimp [coordSign, allOnesVec]
  rcases zmod_two_cases (x i) with h | h
  · simp [h]
  · simp [h, CharTwo.add_self_eq_zero]

private noncomputable def normalizedBias {m : ℕ} (x : Fin m → ZMod 2) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, coordSign x i

private lemma normalizedBias_add_allOnesVec {m : ℕ} (x : Fin m → ZMod 2) :
    normalizedBias (x + allOnesVec m) = -normalizedBias x := by
  dsimp [normalizedBias]
  simp_rw [coordSign_add_allOnesVec, Finset.sum_neg_distrib]
  ring

private lemma symmetrized_odd_moment_eq_zero {m k : ℕ} (D : PMF (Fin m → ZMod 2))
    (hk : Odd k) :
    ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k = 0 := by
  have hshift :
      ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k =
        -(∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k) := by
    calc ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k
        = ∑ x : Fin m → ZMod 2,
            (signSymmetrize D (x + allOnesVec m)).toReal *
              (normalizedBias (x + allOnesVec m)) ^ k := by
          refine (Fintype.sum_equiv (Equiv.addRight (allOnesVec m)) _ _ fun x ↦ ?_).symm
          rfl
      _ = ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (-(normalizedBias x) ^ k) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [signSymmetrize_add_allOnes, normalizedBias_add_allOnesVec, hk.neg_pow]
      _ = -(∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
  linarith

private lemma single_bitInner {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) :
    bitInner x (Pi.single (M := fun _ : Fin m ↦ ZMod 2) i 1) = x i := by
  rw [bitInner_def, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma hammingNorm_sum_single_le {m t : ℕ} (I : Fin t → Fin m) :
    hammingNorm (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2)) ≤ t := by
  classical
  have hsingle : ∀ i : Fin m,
      hammingNorm (Pi.single (M := fun _ : Fin m ↦ ZMod 2) i 1) = 1 := by
    intro i
    rw [TauCeti.hammingNorm_eq_card_toFinset_support]
    have hsup : (Function.support (Pi.single (M := fun _ : Fin m ↦ ZMod 2) i 1)).toFinset =
        {i} := by
      ext j
      simp [eq_comm]
    rw [hsup, Finset.card_singleton]
  have hgen : ∀ s : Finset (Fin t),
      hammingNorm (∑ j ∈ s, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2)) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      calc hammingNorm ((Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2) +
              ∑ k ∈ s, (Pi.single (I k) (1 : ZMod 2) : Fin m → ZMod 2))
          ≤ hammingNorm (Pi.single (M := fun _ : Fin m ↦ ZMod 2) (I j) 1) +
              hammingNorm (∑ k ∈ s, (Pi.single (I k) (1 : ZMod 2) : Fin m → ZMod 2)) :=
            TauCeti.hammingNorm_add_le _ _
        _ ≤ 1 + s.card := Nat.add_le_add (hsingle (I j)).le ih
        _ = s.card + 1 := Nat.add_comm _ _
  simpa using hgen Finset.univ

private lemma even_hammingNorm_sum_single {m t : ℕ} (ht : Even t) (I : Fin t → Fin m) :
    Even (hammingNorm (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))) := by
  rw [← ZMod.natCast_eq_zero_iff_even, hammingNorm_cast_zmod_two]
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin t,
      (∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ZMod 2) (I j) 1) i) = (1 : ZMod 2) := by
    intro j
    rw [Finset.sum_eq_single (I j)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hi
      exact absurd (Finset.mem_univ (I j)) hi
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ZMod.natCast_eq_zero_iff_even.mpr ht

private lemma symmetrized_t_moment_ge_gamma {m t : ℕ} (hm : 0 < m) (ht_even : Even t)
    {η γ : ℝ} (ht_eq : (t : ℝ) = η * (m : ℝ))
    (D : PMF (Fin m → ZMod 2))
    (hlight : ∀ w : Fin m → ZMod 2, (hammingNorm w : ℝ) ≤ η * (m : ℝ) → γ ≤ fourierHat D w) :
    γ ≤ ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexpand : ∀ x : Fin m → ZMod 2,
      (normalizedBias x) ^ t =
        (m : ℝ)⁻¹ ^ t * ∑ I : Fin t → Fin m,
          (-1 : ℝ) ^ (bitInner x
            (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))).val := by
    intro x
    dsimp [normalizedBias]
    rw [one_div, mul_pow, Fintype.sum_pow (fun i ↦ coordSign x i)]
    congr 1
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [bitInner_sum_right, neg_one_pow_val_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [single_bitInner, coordSign_eq_neg_one_pow]
  simp_rw [hexpand, mul_left_comm ((signSymmetrize D _).toReal)]
  rw [← Finset.mul_sum]
  have hswap :
      (∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * ∑ I : Fin t → Fin m,
        (-1 : ℝ) ^ (bitInner x
          (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))).val) =
      ∑ I : Fin t → Fin m, ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal *
        (-1 : ℝ) ^ (bitInner x
          (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))).val := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ I : Fin t → Fin m,
      γ ≤ ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal *
        (-1 : ℝ) ^ (bitInner x
          (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))).val := by
    intro I
    let w : Fin m → ZMod 2 := ∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2)
    change γ ≤ fourierHat (signSymmetrize D) w
    rw [fourierHat_signSymmetrize,
      ite_eq_left_iff.mpr (fun h ↦ absurd (even_hammingNorm_sum_single ht_even I) h)]
    refine hlight w ?_
    rw [← ht_eq]
    exact_mod_cast hammingNorm_sum_single_le I
  have hsum_ge : ((Fintype.card (Fin t → Fin m) : ℝ)) * γ ≤
      ∑ I : Fin t → Fin m, ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal *
        (-1 : ℝ) ^ (bitInner x
          (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))).val := by
    calc ((Fintype.card (Fin t → Fin m) : ℝ)) * γ
        = ∑ _I : Fin t → Fin m, γ := by simp
      _ ≤ _ := Finset.sum_le_sum fun I _ ↦ hterm I
  have hcard : (Fintype.card (Fin t → Fin m) : ℝ) = (m : ℝ) ^ t := by
    simp
  rw [hcard] at hsum_ge
  have hm_inv_pow : 0 ≤ (m : ℝ)⁻¹ ^ t := by positivity
  calc γ = (m : ℝ)⁻¹ ^ t * ((m : ℝ) ^ t * γ) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hm_pos.ne', one_pow, one_mul]
    _ ≤ (m : ℝ)⁻¹ ^ t * ∑ I : Fin t → Fin m, ∑ x : Fin m → ZMod 2,
          (signSymmetrize D x).toReal *
            (-1 : ℝ) ^ (bitInner x
              (∑ j : Fin t, (Pi.single (I j) (1 : ZMod 2) : Fin m → ZMod 2))).val :=
        mul_le_mul_of_nonneg_left hsum_ge hm_inv_pow

private lemma symmetrized_even_moment_ge {m t k : ℕ} (ht_pos : 0 < t) (ht_even : Even t)
    (hk_even : Even k) (htk : t ≤ k) {γ : ℝ} (hγ0 : 0 < γ)
    (D : PMF (Fin m → ZMod 2))
    (hbase : γ ≤ ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ t) :
    (γ ^ (1 / (t : ℝ))) ^ k ≤
      ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k := by
  let p : ℝ := (k : ℝ) / (t : ℝ)
  have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have hp : 1 ≤ p := by
    dsimp [p]
    rw [one_le_div ht_real]
    exact_mod_cast htk
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ ↦ y ^ p) :=
    convexOn_rpow hp
  have hmem : ∀ x ∈ (Finset.univ : Finset (Fin m → ZMod 2)),
      (normalizedBias x) ^ t ∈ Set.Ici (0 : ℝ) := by
    intro x _
    exact ht_even.pow_nonneg (normalizedBias x)
  have hjensen := hconv.map_sum_le
    (fun x _ ↦ ENNReal.toReal_nonneg (a := signSymmetrize D x))
    (sum_pmf_toReal (signSymmetrize D)) hmem
  have hpow_eq : ∀ x : Fin m → ZMod 2,
      ((normalizedBias x) ^ t) ^ p = (normalizedBias x) ^ k := by
    intro x
    have habs_t : (normalizedBias x) ^ t = |normalizedBias x| ^ t := (ht_even.pow_abs _).symm
    have habs_k : (normalizedBias x) ^ k = |normalizedBias x| ^ k := (hk_even.pow_abs _).symm
    rw [habs_t, habs_k, ← Real.rpow_natCast |normalizedBias x| t,
      ← Real.rpow_natCast |normalizedBias x| k, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [p]
    field_simp [ht_real.ne']
  have hrhs_eq :
      (∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * ((normalizedBias x) ^ t) ^ p) =
        ∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ k := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hpow_eq x]
  simp only [smul_eq_mul] at hjensen
  rw [hrhs_eq] at hjensen
  have hgamma_eq : (γ ^ (1 / (t : ℝ))) ^ k = γ ^ p := by
    rw [← Real.rpow_natCast (γ ^ (1 / (t : ℝ))) k, ← Real.rpow_mul hγ0.le]
    congr 1
    dsimp [p]
    ring
  have hmon : γ ^ p ≤
      (∑ x : Fin m → ZMod 2, (signSymmetrize D x).toReal * (normalizedBias x) ^ t) ^ p :=
    Real.rpow_le_rpow hγ0.le hbase (by linarith)
  rw [hgamma_eq]
  exact hmon.trans hjensen

private lemma measurable_parityVec_coord {m : ℕ} (i : Fin m) :
    Measurable (fun N : Fin m → ℕ ↦ (N i : ZMod 2)) :=
  (measurable_from_top).comp (measurable_pi_apply i)

private lemma neg_one_pow_bitInner_parityVec {m : ℕ} (x : Fin m → ZMod 2) (N : Fin m → ℕ) :
    (-1 : ℝ) ^ (bitInner x (fun i ↦ (N i : ZMod 2))).val =
      ∏ i : Fin m, (coordSign x i) ^ (N i) := by
  rw [bitInner_def, dotProduct, neg_one_pow_val_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [coordSign]
  rcases zmod_two_cases (x i) with h | h
  · simp [h]
  · simp only [h, one_ne_zero, ↓reduceIte, one_mul]
    rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

private lemma integral_neg_one_pow_bitInner_pi_poisson {m : ℕ} (r : ℝ≥0) (x : Fin m → ZMod 2) :
    ∫ N : Fin m → ℕ, (-1 : ℝ) ^ (bitInner x (fun i ↦ (N i : ZMod 2))).val
      ∂(Measure.pi fun _ : Fin m ↦ poissonMeasure r) =
      Real.exp ((normalizedBias x - 1) * ((m : ℝ) * (r : ℝ))) := by
  simp_rw [neg_one_pow_bitInner_parityVec]
  rw [integral_fintype_prod_eq_prod (fun _ n ↦ _ ^ n)]
  have hcoord : ∀ i : Fin m,
      ∫ n : ℕ, (coordSign x i) ^ n ∂(poissonMeasure r) =
        Real.exp ((coordSign x i - 1) * (r : ℝ)) := by
    intro i
    have hpgf := TauCeti.Probability.pgf_poissonMeasure r (coordSign x i)
    rw [TauCeti.Probability.pgf_def] at hpgf
    simpa [mul_comm (r : ℝ)] using hpgf
  simp_rw [hcoord, ← Real.exp_sum]
  congr 1
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    dsimp [normalizedBias]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hm_pos.ne']

private lemma hasSum_poisson_moments_eq_integral_fourierHat {m : ℕ} (r : ℝ≥0)
    (D : PMF (Fin m → ZMod 2)) :
    HasSum
      (fun k : ℕ ↦
        (Real.exp (-(((m : ℝ≥0) * r : ℝ≥0) : ℝ)) * (((m : ℝ≥0) * r : ℝ≥0) : ℝ) ^ k /
          (k ! : ℝ)) *
          ∑ x : Fin m → ZMod 2, (D x).toReal * (normalizedBias x) ^ k)
      (∫ N : Fin m → ℕ, fourierHat D (fun i ↦ (N i : ZMod 2))
        ∂(Measure.pi fun _ : Fin m ↦ poissonMeasure r)) := by
  let μN : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ poissonMeasure r
  let rTot : ℝ≥0 := (m : ℝ≥0) * r
  have hint : ∀ x ∈ (Finset.univ : Finset (Fin m → ZMod 2)),
      Integrable (fun N : Fin m → ℕ ↦ (D x).toReal *
        (-1 : ℝ) ^ (bitInner x (fun i ↦ (N i : ZMod 2))).val) μN := by
    intro x _
    have hbit : Measurable (fun N : Fin m → ℕ ↦ bitInner x (fun i ↦ (N i : ZMod 2))) := by
      simp_rw [bitInner_def, dotProduct]
      exact Finset.measurable_sum _ fun i _ ↦
        Measurable.const_mul (measurable_parityVec_coord i) _
    have hmeas : Measurable (fun N : Fin m → ℕ ↦ (D x).toReal *
        (-1 : ℝ) ^ (bitInner x (fun i ↦ (N i : ZMod 2))).val) :=
      Measurable.const_mul
        ((measurable_of_countable (fun a : ZMod 2 ↦ (-1 : ℝ) ^ a.val)).comp hbit) _
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun N ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using D.coe_le_one x)
  have h1 : ∫ N : Fin m → ℕ, fourierHat D (fun i ↦ (N i : ZMod 2)) ∂μN =
      ∑ x : Fin m → ZMod 2, (D x).toReal *
        Real.exp ((normalizedBias x - 1) * (rTot : ℝ)) := by
    simp_rw [fourierHat_def]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_const_mul, integral_neg_one_pow_bitInner_pi_poisson]
    simp [rTot]
  have hhas : ∀ x : Fin m → ZMod 2,
      HasSum (fun k : ℕ ↦ (D x).toReal *
          ((Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)) * (normalizedBias x) ^ k))
        ((D x).toReal * Real.exp ((normalizedBias x - 1) * (rTot : ℝ))) := by
    intro x
    have hs := (TauCeti.Probability.hasSum_pow_poissonMeasure rTot (normalizedBias x)).mul_left
      (D x).toReal
    simpa [mul_assoc] using hs
  have hsum := hasSum_sum (s := Finset.univ)
    (f := fun x k ↦ (D x).toReal *
      ((Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)) * (normalizedBias x) ^ k))
    (fun x _ ↦ hhas x)
  have hfun :
      (fun k : ℕ ↦ ∑ x : Fin m → ZMod 2, (D x).toReal *
        ((Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)) * (normalizedBias x) ^ k)) =
      (fun k : ℕ ↦
        (Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)) *
          ∑ x : Fin m → ZMod 2, (D x).toReal * (normalizedBias x) ^ k) := by
    funext k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  change HasSum (fun k : ℕ ↦
      (Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)) *
        ∑ x : Fin m → ZMod 2, (D x).toReal * (normalizedBias x) ^ k) _
  rw [← hfun]
  change HasSum _ (∫ N : Fin m → ℕ, fourierHat D (fun i ↦ (N i : ZMod 2)) ∂μN)
  rwa [h1]

private lemma hasSum_poisson_lt {rTot : ℝ≥0} (t : ℕ) :
    HasSum
      (fun k : ℕ ↦
        if k < t then Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ) else 0)
      ((poissonMeasure rTot).real {k : ℕ | k < t}) := by
  let wP : ℕ → ℝ := fun k ↦ Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)
  have hfin : HasSum (fun k : ℕ ↦ ∑ b ∈ Finset.range t, if b = k then wP b else 0)
      (∑ b ∈ Finset.range t, wP b) :=
    hasSum_sum fun b _ ↦ hasSum_ite_eq' b (wP b)
  have hfun : (fun k : ℕ ↦ ∑ b ∈ Finset.range t, if b = k then wP b else 0) =
      (fun k : ℕ ↦ if k < t then wP k else 0) := by
    funext k
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]
  have hmeas : (∑ b ∈ Finset.range t, wP b) = (poissonMeasure rTot).real {k : ℕ | k < t} := by
    have hset : ({k : ℕ | k < t} : Set ℕ) = ⋃ k ∈ Finset.range t, ({k} : Set ℕ) := by
      ext k
      simp
    rw [hset, measureReal_biUnion_finset
      (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (poissonMeasure_real_singleton rTot k).symm
  rwa [hfun, hmeas] at hfin

private lemma poisson_series_lower_bound {m t : ℕ} (hm : 0 < m) (ht_pos : 0 < t)
    (ht_even : Even t) {η γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht_eq : (t : ℝ) = η * (m : ℝ))
    (r : ℝ≥0) (D : PMF (Fin m → ZMod 2))
    (hlight : ∀ w : Fin m → ZMod 2, (hammingNorm w : ℝ) ≤ η * (m : ℝ) → γ ≤ fourierHat D w) :
    (1 / 2 : ℝ) * Real.exp (((r : ℝ) / η) * Real.log γ) -
        (poissonMeasure ((m : ℝ≥0) * r)).real {k : ℕ | k < t} ≤
      ∫ N : Fin m → ℕ, fourierHat (signSymmetrize D) (fun i ↦ (N i : ZMod 2))
        ∂(Measure.pi fun _ : Fin m ↦ poissonMeasure r) := by
  let rTot : ℝ≥0 := (m : ℝ≥0) * r
  let q : ℝ := γ ^ (1 / (t : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hγ0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one hγ0.le hγ1.le (by positivity)
  have hbase : γ ≤ ∑ x : Fin m → ZMod 2,
      (signSymmetrize D x).toReal * (normalizedBias x) ^ t :=
    symmetrized_t_moment_ge_gamma hm ht_even ht_eq D hlight
  let wP : ℕ → ℝ := fun k ↦ Real.exp (-(rTot : ℝ)) * (rTot : ℝ) ^ k / (k ! : ℝ)
  let M : ℕ → ℝ := fun k ↦ ∑ x : Fin m → ZMod 2,
    (signSymmetrize D x).toReal * (normalizedBias x) ^ k
  have hM_nonneg : ∀ {k : ℕ}, Even k → 0 ≤ M k := by
    intro k hk
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hk.pow_nonneg _)
  have hwP_nonneg : ∀ k : ℕ, 0 ≤ wP k := fun k ↦ by dsimp [wP]; positivity
  have hpt : ∀ k : ℕ,
      (1 / 2 : ℝ) * (wP k * q ^ k + wP k * (-q) ^ k) - (if k < t then wP k else 0) ≤
        wP k * M k := by
    intro k
    by_cases hk : Even k
    · have hhalf : (1 / 2 : ℝ) * (wP k * q ^ k + wP k * (-q) ^ k) = wP k * q ^ k := by
        rw [hk.neg_pow]
        ring
      rw [hhalf]
      by_cases htk : t ≤ k
      · have hnot : ¬ k < t := not_lt.mpr htk
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero]
        exact mul_le_mul_of_nonneg_left
          (symmetrized_even_moment_ge ht_pos ht_even hk htk hγ0 D hbase) (hwP_nonneg k)
      · have hlt : k < t := lt_of_not_ge htk
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        have hqpow : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1
        have h1 : wP k * q ^ k - wP k ≤ 0 := by nlinarith [hwP_nonneg k]
        have h2 : 0 ≤ wP k * M k := mul_nonneg (hwP_nonneg k) (hM_nonneg hk)
        linarith
    · have hkodd : Odd k := Nat.not_even_iff_odd.mp hk
      have hhalf : (1 / 2 : ℝ) * (wP k * q ^ k + wP k * (-q) ^ k) = 0 := by
        rw [hkodd.neg_pow]
        ring
      have hM0 : M k = 0 := symmetrized_odd_moment_eq_zero D hkodd
      rw [hhalf, hM0, mul_zero, zero_sub]
      split_ifs
      · exact neg_nonpos.mpr (hwP_nonneg k)
      · exact neg_nonpos.mpr le_rfl
  have hhas_pos := TauCeti.Probability.hasSum_pow_poissonMeasure rTot q
  have hhas_neg := TauCeti.Probability.hasSum_pow_poissonMeasure rTot (-q)
  have hhas_even : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (wP k * q ^ k + wP k * (-q) ^ k))
      ((1 / 2 : ℝ) * (Real.exp ((q - 1) * (rTot : ℝ)) + Real.exp ((-q - 1) * (rTot : ℝ)))) :=
    (hhas_pos.add hhas_neg).mul_left (1 / 2 : ℝ)
  have hhas_lt := hasSum_poisson_lt (rTot := rTot) t
  have hhas_lhs := hhas_even.sub hhas_lt
  have hhas_rhs := hasSum_poisson_moments_eq_integral_fourierHat r (signSymmetrize D)
  have hsum_le : (1 / 2 : ℝ) * (Real.exp ((q - 1) * (rTot : ℝ)) +
        Real.exp ((-q - 1) * (rTot : ℝ))) -
        (poissonMeasure rTot).real {k : ℕ | k < t} ≤
      ∫ N : Fin m → ℕ, fourierHat (signSymmetrize D) (fun i ↦ (N i : ZMod 2))
        ∂(Measure.pi fun _ : Fin m ↦ poissonMeasure r) :=
    hasSum_le hpt hhas_lhs hhas_rhs
  have hq_exp : q = Real.exp ((1 / (t : ℝ)) * Real.log γ) := by
    dsimp [q]
    rw [Real.rpow_def_of_pos hγ0]
    ring_nf
  have hq_lb : (1 / (t : ℝ)) * Real.log γ ≤ q - 1 := by
    rw [hq_exp]
    linarith [Real.add_one_le_exp ((1 / (t : ℝ)) * Real.log γ)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_arg : ((r : ℝ) / η) * Real.log γ ≤ (q - 1) * (rTot : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hq_lb (NNReal.coe_nonneg rTot)
    have heq : (1 / (t : ℝ)) * Real.log γ * (rTot : ℝ) = ((r : ℝ) / η) * Real.log γ := by
      have hrTot_eq : (rTot : ℝ) = (m : ℝ) * (r : ℝ) := by simp [rTot]
      rw [hrTot_eq, ht_eq]
      have ht_ne : η * (m : ℝ) ≠ 0 := by rw [← ht_eq]; exact (Nat.cast_pos.mpr ht_pos).ne'
      field_simp [hm_pos.ne']
    rwa [heq] at hmul
  have hexp_pos : 0 < Real.exp ((-q - 1) * (rTot : ℝ)) := Real.exp_pos _
  have hlead : (1 / 2 : ℝ) * Real.exp (((r : ℝ) / η) * Real.log γ) ≤
      (1 / 2 : ℝ) * (Real.exp ((q - 1) * (rTot : ℝ)) + Real.exp ((-q - 1) * (rTot : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr hexp_arg
    linarith
  linarith

private lemma poisson_tail_le {m t : ℕ} (hm : 0 < m) (_ht_pos : 0 < t)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (ht_eq : (t : ℝ) = η * (m : ℝ))
    {r : ℝ≥0} (hr : (1 / 2 : ℝ) * Real.log 2 ≤ (r : ℝ)) :
    (poissonMeasure ((m : ℝ≥0) * r)).real {k : ℕ | k < t} ≤
      Real.exp (-((r : ℝ) - η) ^ 2 * (m : ℝ) / (2 * (r : ℝ))) := by
  let rTot : ℝ≥0 := (m : ℝ≥0) * r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    exact NNReal.coe_pos.mp (by linarith)
  have hrTot_pos : 0 < rTot := mul_pos (Nat.cast_pos.mpr hm) hr_pos
  have hr_ge_eta : η < (r : ℝ) := by
    have h := half_lt_log_two
    linarith
  let t₀ : ℝ := ((r : ℝ) - η) * (m : ℝ)
  have ht0_nonneg : 0 ≤ t₀ := by dsimp [t₀]; nlinarith
  have ht0_lt : t₀ < (rTot : ℝ) := by
    have hrTot_eq : (rTot : ℝ) = (m : ℝ) * (r : ℝ) := by simp [rTot]
    dsimp [t₀]
    rw [hrTot_eq]
    nlinarith
  have hsub : {k : ℕ | k < t} ⊆ {k : ℕ | (k : ℝ) - (rTot : ℝ) ≤ -t₀} := by
    intro k hk
    change k < t at hk
    have hk_real : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hk.le
    have hrTot_eq : (rTot : ℝ) = (m : ℝ) * (r : ℝ) := by simp [rTot]
    change (k : ℝ) - (rTot : ℝ) ≤ -t₀
    rw [hrTot_eq]
    dsimp [t₀]
    linarith
  have hmono : (poissonMeasure rTot).real {k : ℕ | k < t} ≤
      (poissonMeasure rTot).real {k : ℕ | (k : ℝ) - (rTot : ℝ) ≤ -t₀} :=
    measureReal_mono hsub
  have hben :=
    PaperLib.ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_sq hrTot_pos ht0_nonneg
      ht0_lt.le
  have hrate : -t₀ ^ 2 / (2 * (rTot : ℝ)) = -((r : ℝ) - η) ^ 2 * (m : ℝ) / (2 * (r : ℝ)) := by
    have hrTot_eq : (rTot : ℝ) = (m : ℝ) * (r : ℝ) := by simp [rTot]
    rw [hrTot_eq]
    dsimp [t₀]
    have hr_real : (0 : ℝ) < r := NNReal.coe_pos.mpr hr_pos
    field_simp [hm_pos.ne', hr_real.ne']
  rw [hrate] at hben
  exact hmono.trans hben

private lemma hoeffding_parityVec_not_isBalanced_le {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let r : ℝ≥0 := ⟨(1 / 2 : ℝ) * Real.log (2 / β), by
      have h2β : 1 < 2 / β := by rw [one_lt_div hβ0]; linarith
      exact mul_nonneg (by norm_num) (Real.log_pos h2β).le⟩
    (Measure.pi fun _ : Fin m ↦ poissonMeasure r).real
      {N : Fin m → ℕ | ¬ IsBalancedVec β (fun i ↦ (N i : ZMod 2))} ≤
      2 * Real.exp (-β ^ 2 * (m : ℝ) / 8) := by
  intro r
  let μ0 : Measure ℕ := poissonMeasure r
  let μN : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ μ0
  let Y : Fin m → (Fin m → ℕ) → ℝ := fun i N ↦ if (N i : ZMod 2) = 1 then 1 else 0
  have hindep : iIndepFun Y μN := by
    have hpi : iIndepFun (fun i (N : Fin m → ℕ) ↦ N i) μN :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    exact hpi.comp (fun _ n ↦ if (n : ZMod 2) = 1 then (1 : ℝ) else 0)
      (fun _ ↦ measurable_of_countable _)
  have hwt : ∀ N : Fin m → ℕ,
      (hammingNorm (fun i ↦ (N i : ZMod 2)) : ℝ) = ∑ i : Fin m, Y i N := by
    intro N
    classical
    rw [TauCeti.hammingNorm_eq_card_toFinset_support]
    have hsub : (Function.support (fun i : Fin m ↦ (N i : ZMod 2))).toFinset =
        Finset.univ.filter (fun i : Fin m ↦ (N i : ZMod 2) = 1) := by
      ext i
      simp only [Set.mem_toFinset, Function.mem_support, ne_eq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases zmod_two_cases ((N i : ZMod 2)) with h | h <;> simp [h]
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    simp [Y]
  have hmean_val : ∀ n : ℕ,
      (if (n : ZMod 2) = 1 then (1 : ℝ) else 0) = (1 - (-1 : ℝ) ^ n) / 2 := by
    intro n
    have hmod : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
      calc (n : ZMod 2) = ((2 * (n / 2) + n % 2 : ℕ) : ZMod 2) := by rw [Nat.div_add_mod]
        _ = ((n % 2 : ℕ) : ZMod 2) := by
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            rw [h2, zero_mul, zero_add]
    rw [neg_one_pow_eq_pow_mod_two, hmod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> norm_num
  have hmean : ∀ i : Fin m, μN[Y i] = 1 / 2 - β / 4 := by
    intro i
    have hlaw : Measure.map (fun N : Fin m → ℕ ↦ N i) μN = μ0 :=
      (measurePreserving_eval (fun _ : Fin m ↦ μ0) i).map_eq
    have himg : μN[Y i] = ∫ n : ℕ, (if (n : ZMod 2) = 1 then (1 : ℝ) else 0) ∂μ0 := by
      conv_rhs =>
        rw [← hlaw, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
    rw [himg]
    have hint1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ0 := integrable_const 1
    have hint2 : Integrable (fun n : ℕ ↦ (-1 : ℝ) ^ n) μ0 :=
      TauCeti.Probability.integrable_pow_of_abs_le_one measurable_id.aemeasurable
        (by norm_num : |(-1 : ℝ)| ≤ 1)
    simp_rw [hmean_val]
    rw [integral_div, integral_sub hint1 hint2, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    have hpgf := TauCeti.Probability.pgf_poissonMeasure r (-1)
    rw [TauCeti.Probability.pgf_def] at hpgf
    change (1 - ∫ n : ℕ, (-1 : ℝ) ^ id n ∂Po(r)) / 2 = 1 / 2 - β / 4
    rw [hpgf]
    have hexp_val : Real.exp ((r : ℝ) * (-1 - 1)) = β / 2 := by
      have hr_eq : (r : ℝ) * (-1 - 1) = -Real.log (2 / β) := by
        change (1 / 2 : ℝ) * Real.log (2 / β) * (-1 - 1) = -Real.log (2 / β)
        ring
      rw [hr_eq, Real.exp_neg, Real.exp_log (div_pos two_pos hβ0), inv_div]
    rw [hexp_val]
    ring
  have hsubG_pos : ∀ i : Fin m, HasSubgaussianMGF (fun N ↦ Y i N - μN[Y i]) (1 / 4 : ℝ≥0) μN := by
    intro i
    have hmeas_Yi : Measurable (Y i) :=
      (measurable_of_countable (fun z : ZMod 2 ↦ if z = 1 then (1 : ℝ) else 0)).comp
        (measurable_parityVec_coord i)
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μN) (X := Y i) (a := 0) (b := 1)
      hmeas_Yi.aemeasurable (ae_of_all _ fun N ↦ by dsimp [Y]; split_ifs <;> simp)
    have hnorm : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      ext; norm_num
    rwa [hnorm] at h
  have hsubG_neg : ∀ i : Fin m,
      HasSubgaussianMGF (fun N ↦ -(Y i N - μN[Y i])) (1 / 4 : ℝ≥0) μN :=
    fun i ↦ (hsubG_pos i).neg
  have hindep_c : iIndepFun (fun i N ↦ Y i N - μN[Y i]) μN := by
    simpa [Function.comp_def] using
      hindep.comp (fun i y ↦ y - μN[Y i]) (fun _ ↦ by fun_prop)
  have hindep_nc : iIndepFun (fun i N ↦ -(Y i N - μN[Y i])) μN := by
    simpa [Function.comp_def] using
      hindep.comp (fun i y ↦ -(y - μN[Y i])) (fun _ ↦ by fun_prop)
  let eps : ℝ := β * (m : ℝ) / 4
  have heps : 0 ≤ eps := by positivity
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_c
    (s := Finset.univ) (fun i _ ↦ hsubG_pos i) heps
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_nc
    (s := Finset.univ) (fun i _ ↦ hsubG_neg i) heps
  have hsum_c : (∑ _i : Fin m, (1 / 4 : ℝ≥0)) = ((m : ℝ≥0) / 4) := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hrate : -eps ^ 2 / (2 * ((m : ℝ≥0) / 4 : ℝ≥0)) = -β ^ 2 * (m : ℝ) / 8 := by
    dsimp [eps]
    push_cast
    field_simp [hm0.ne']
    ring
  rw [hsum_c, hrate] at hupper hlower
  have hset_sub : {N : Fin m → ℕ | ¬ IsBalancedVec β (fun i ↦ (N i : ZMod 2))} ⊆
      {N | eps ≤ ∑ i : Fin m, (Y i N - μN[Y i])} ∪
        {N | eps ≤ ∑ i : Fin m, -(Y i N - μN[Y i])} := by
    intro N hN
    change ¬ IsBalancedVec β (fun i ↦ (N i : ZMod 2)) at hN
    rw [isBalancedVec_def, hwt] at hN
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [not_and_or, not_le, not_le] at hN
    dsimp only [eps]
    rcases hN with hlt | hgt
    · right; nlinarith
    · left; nlinarith
  calc μN.real {N | ¬ IsBalancedVec β (fun i ↦ (N i : ZMod 2))}
      ≤ μN.real ({N | eps ≤ _} ∪ {N | eps ≤ _}) := measureReal_mono hset_sub
    _ ≤ μN.real {N | eps ≤ _} + μN.real {N | eps ≤ _} := measureReal_union_le _ _
    _ ≤ Real.exp (-β ^ 2 * (m : ℝ) / 8) + Real.exp (-β ^ 2 * (m : ℝ) / 8) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-β ^ 2 * (m : ℝ) / 8) := by ring

private lemma numeric_large_u_ineq {m : ℕ} {β η u lam : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hu : 3 / 2 ≤ u) (hlam : lam = (1 / 2 : ℝ) * Real.log (2 / β))
    (hm_gt : (m : ℝ) > 400 * u / β ^ 2) :
    Real.exp (-(lam - η) ^ 2 * (m : ℝ) / (2 * lam)) + 2 * Real.exp (-β ^ 2 * (m : ℝ) / 8) <
      (1 / 2 : ℝ) * Real.exp (-u / 2) - Real.exp (-u) := by
  have hm0 : (0 : ℝ) < m := by
    have : 0 < 400 * u / β ^ 2 := by positivity
    linarith
  have hbm : 400 * u < β ^ 2 * (m : ℝ) := by
    have hlt : 400 * u < (m : ℝ) * β ^ 2 := (div_lt_iff₀ (by positivity)).mp hm_gt
    linarith
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h2β : 2 ≤ 2 / β := by
    rw [le_div_iff₀ hβ0]
    linarith
  have hlog2β : Real.log 2 ≤ Real.log (2 / β) := Real.log_le_log (by norm_num) h2β
  have hlam0 : (0.345 : ℝ) ≤ lam := by
    rw [hlam]
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hrate1 : (1 / 80 : ℝ) ≤ (lam - η) ^ 2 / (2 * lam) := by
    have hmon1 : (lam - 1 / 4 : ℝ) ^ 2 / (2 * lam) ≤ (lam - η) ^ 2 / (2 * lam) := by
      gcongr
      linarith
    have hmon2 :
        (0.345 - 1 / 4 : ℝ) ^ 2 / (2 * (0.345 : ℝ)) ≤ (lam - 1 / 4 : ℝ) ^ 2 / (2 * lam) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hdiff : (lam - 1 / 4 : ℝ) ^ 2 * (2 * (0.345 : ℝ)) -
          (0.345 - 1 / 4 : ℝ) ^ 2 * (2 * lam) =
          2 * (lam - 0.345) * (0.345 * lam - 1 / 16) := by ring
      nlinarith
    have hnum : (1 / 80 : ℝ) ≤ (0.345 - 1 / 4 : ℝ) ^ 2 / (2 * (0.345 : ℝ)) := by norm_num
    linarith
  have h5u : 5 * u ≤ (lam - η) ^ 2 * (m : ℝ) / (2 * lam) := by
    have h1 : 400 * u ≤ (m : ℝ) := by
      have hβsq : β ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : 5 * u = (1 / 80 : ℝ) * (400 * u) := by ring
    rw [h2]
    have h3 : (1 / 80 : ℝ) * (400 * u) ≤ ((lam - η) ^ 2 / (2 * lam)) * (m : ℝ) :=
      mul_le_mul hrate1 h1 (by positivity) (by positivity)
    linarith [show ((lam - η) ^ 2 / (2 * lam)) * (m : ℝ) =
      (lam - η) ^ 2 * (m : ℝ) / (2 * lam) by ring]
  have h50u : 50 * u ≤ β ^ 2 * (m : ℝ) / 8 := by linarith
  have hexp6 : Real.exp (-6 : ℝ) < (1 / 200 : ℝ) := by
    have hsum : (2.5 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    have hexp6_gt : (200 : ℝ) < Real.exp 6 := by
      have hpow : Real.exp 6 = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      have h25 : (200 : ℝ) < (2.5 : ℝ) ^ 6 := by norm_num
      have hpow_le : (2.5 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := by gcongr
      linarith
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hexp6_gt)
  have herr1 :
      Real.exp (-(lam - η) ^ 2 * (m : ℝ) / (2 * lam)) ≤ (1 / 200 : ℝ) * Real.exp (-u) := by
    have hneg_eq : -(lam - η) ^ 2 * (m : ℝ) / (2 * lam) =
        -((lam - η) ^ 2 * (m : ℝ) / (2 * lam)) := by ring
    have hneg : -(lam - η) ^ 2 * (m : ℝ) / (2 * lam) ≤ -u + (-6) := by
      rw [hneg_eq]
      linarith
    calc Real.exp (-(lam - η) ^ 2 * (m : ℝ) / (2 * lam))
        ≤ Real.exp (-u + (-6)) := Real.exp_le_exp.mpr hneg
      _ = Real.exp (-u) * Real.exp (-6) := Real.exp_add _ _
      _ ≤ Real.exp (-u) * (1 / 200) := mul_le_mul_of_nonneg_left hexp6.le (Real.exp_pos _).le
      _ = (1 / 200 : ℝ) * Real.exp (-u) := mul_comm _ _
  have herr2 : 2 * Real.exp (-β ^ 2 * (m : ℝ) / 8) ≤ (1 / 100 : ℝ) * Real.exp (-u) := by
    have hneg_eq : -β ^ 2 * (m : ℝ) / 8 = -(β ^ 2 * (m : ℝ) / 8) := by ring
    have hneg : -β ^ 2 * (m : ℝ) / 8 ≤ -u + (-6) := by
      rw [hneg_eq]
      linarith
    calc 2 * Real.exp (-β ^ 2 * (m : ℝ) / 8)
        ≤ 2 * Real.exp (-u + (-6)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
      _ = 2 * (Real.exp (-u) * Real.exp (-6)) := by rw [Real.exp_add]
      _ ≤ 2 * (Real.exp (-u) * (1 / 200)) := by gcongr
      _ = (1 / 100 : ℝ) * Real.exp (-u) := by ring
  have hexp34 : (269 : ℝ) / 128 ≤ Real.exp (3 / 4 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 4
    have heval : (∑ i ∈ Finset.range 4, (3 / 4 : ℝ) ^ i / (i ! : ℝ)) = 269 / 128 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp_u2 : Real.exp (-u / 2) ≤ (128 : ℝ) / 269 := by
    have h1 : Real.exp (-u / 2) ≤ Real.exp (-(3 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(3 / 4 : ℝ)) ≤ (128 : ℝ) / 269 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hexp34)
    linarith
  have hrhs_lb :
      (1 / 42 : ℝ) * Real.exp (-u) < (1 / 2 : ℝ) * Real.exp (-u / 2) - Real.exp (-u) := by
    have hsq : Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
      rw [← Real.exp_add]
      ring_nf
    have hle : Real.exp (-u) ≤ Real.exp (-u / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdiff : (1 / 2 : ℝ) * Real.exp (-u / 2) - Real.exp (-u) =
        Real.exp (-u / 2) * (1 / 2 - Real.exp (-u / 2)) := by
      rw [hsq]
      ring
    rw [hdiff]
    have hfac : (13 : ℝ) / 538 ≤ 1 / 2 - Real.exp (-u / 2) := by linarith
    have hpos : 0 < Real.exp (-u / 2) := Real.exp_pos _
    have hmul :
        Real.exp (-u / 2) * (13 / 538) ≤ Real.exp (-u / 2) * (1 / 2 - Real.exp (-u / 2)) :=
      mul_le_mul_of_nonneg_left hfac hpos.le
    have hcomp : (1 / 42 : ℝ) * Real.exp (-u) < Real.exp (-u / 2) * (13 / 538) := by
      nlinarith
    linarith
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos _
  nlinarith

private lemma lem_imp_mmt_large_u {m : ℕ} {β γ η : ℝ} (D : PMF (Fin m → ZMod 2))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (ht : ∃ t : ℕ, 0 < t ∧ Even t ∧ (t : ℝ) = η * (m : ℝ))
    (hm_gt : (m : ℝ) > 400 * Real.log (2 / β) * Real.log (1 / γ) / (β ^ 2 * η))
    (hlight : ∀ w : Fin m → ZMod 2, (hammingNorm w : ℝ) ≤ η * (m : ℝ) → γ ≤ fourierHat D w)
    (hu_ge : 3 / 2 ≤ Real.log (2 / β) * Real.log (1 / γ) / η) :
    ∃ w : Fin m → ZMod 2, IsBalancedVec β w ∧
      Real.exp (-(Real.log (2 / β) * Real.log (1 / γ) / η)) ≤ fourierHat D w := by
  classical
  obtain ⟨t, ht_pos, ht_even, ht_eq⟩ := ht
  let u : ℝ := Real.log (2 / β) * Real.log (1 / γ) / η
  have hm_u : (m : ℝ) > 400 * u / β ^ 2 := by
    have heq : 400 * u / β ^ 2 =
        400 * Real.log (2 / β) * Real.log (1 / γ) / (β ^ 2 * η) := by
      dsimp [u]
      ring
    rwa [heq]
  have hm_pos : 0 < m := by
    have hm_real : (0 : ℝ) < m := by
      have : 0 < 400 * u / β ^ 2 := by positivity
      linarith
    exact Nat.cast_pos.mp hm_real
  let lam : ℝ := (1 / 2 : ℝ) * Real.log (2 / β)
  have h2β : 2 ≤ 2 / β := by rw [le_div_iff₀ hβ0]; linarith
  have hlog2β : Real.log 2 ≤ Real.log (2 / β) := Real.log_le_log (by norm_num) h2β
  have hlam_ge : (1 / 2 : ℝ) * Real.log 2 ≤ lam := by dsimp [lam]; linarith
  have hlam_nonneg : 0 ≤ lam := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  let r : ℝ≥0 := ⟨lam, hlam_nonneg⟩
  let μN : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ poissonMeasure r
  by_contra hnone
  push Not at hnone
  have hsym_le : ∀ w : Fin m → ZMod 2,
      fourierHat (signSymmetrize D) w ≤
        Real.exp (-u) + (if IsBalancedVec β w then (0 : ℝ) else 1) := by
    intro w
    by_cases hw : IsBalancedVec β w
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), add_zero]
      rw [fourierHat_signSymmetrize]
      split_ifs
      · exact (hnone w hw).le
      · exact (Real.exp_pos _).le
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
      have h1 := fourierHat_le_one (signSymmetrize D) w
      have h2 := (Real.exp_pos (-u)).le
      linarith
  let B : Set (Fin m → ℕ) := {N : Fin m → ℕ | ¬ IsBalancedVec β (fun i ↦ (N i : ZMod 2))}
  have hpt : ∀ N : Fin m → ℕ,
      fourierHat (signSymmetrize D) (fun i ↦ (N i : ZMod 2)) ≤
        Real.exp (-u) + Set.indicator B (fun _ ↦ (1 : ℝ)) N := by
    intro N
    have h := hsym_le (fun i ↦ (N i : ZMod 2))
    by_cases hbal : IsBalancedVec β (fun i ↦ (N i : ZMod 2))
    · have hnotin : N ∉ B := by simpa [B] using hbal
      rw [Set.indicator_of_notMem hnotin]
      simpa [hbal] using h
    · have hmem : N ∈ B := hbal
      rw [Set.indicator_of_mem hmem]
      simpa [hbal] using h
  have hmeas_vec : Measurable (fun N : Fin m → ℕ ↦ fun i : Fin m ↦ (N i : ZMod 2)) :=
    measurable_pi_iff.mpr measurable_parityVec_coord
  have hB_meas : MeasurableSet B := by
    change MeasurableSet ((fun N : Fin m → ℕ ↦ fun i : Fin m ↦ (N i : ZMod 2)) ⁻¹'
      {w : Fin m → ZMod 2 | ¬ IsBalancedVec β w})
    exact (Set.toFinite _).measurableSet.preimage hmeas_vec
  have hint_lhs : Integrable (fun N : Fin m → ℕ ↦
      fourierHat (signSymmetrize D) (fun i ↦ (N i : ZMod 2))) μN := by
    have hmeas_lhs : Measurable (fun N : Fin m → ℕ ↦
        fourierHat (signSymmetrize D) (fun i ↦ (N i : ZMod 2))) :=
      (measurable_of_countable (fun w : Fin m → ZMod 2 ↦ fourierHat (signSymmetrize D) w)).comp
        hmeas_vec
    refine Integrable.of_bound hmeas_lhs.aestronglyMeasurable 1 (ae_of_all _ fun N ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_fourierHat_le_one _ _
  have hint_rhs : Integrable (fun N : Fin m → ℕ ↦
      Real.exp (-u) + Set.indicator B (fun _ ↦ (1 : ℝ)) N) μN :=
    (integrable_const _).add ((integrable_const _).indicator hB_meas)
  have hub_int :
      ∫ N : Fin m → ℕ, fourierHat (signSymmetrize D) (fun i ↦ (N i : ZMod 2)) ∂μN ≤
        Real.exp (-u) + μN.real B := by
    have hmono := integral_mono hint_lhs hint_rhs hpt
    have hind : B.indicator (fun _ : Fin m → ℕ ↦ (1 : ℝ)) = B.indicator (1 : (Fin m → ℕ) → ℝ) :=
      rfl
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hB_meas),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hind,
      integral_indicator_one hB_meas] at hmono
    exact hmono
  have hhoeff := hoeffding_parityVec_not_isBalanced_le hm_pos hβ0 hβ1
  change μN.real B ≤ 2 * Real.exp (-β ^ 2 * (m : ℝ) / 8) at hhoeff
  have hlb := poisson_series_lower_bound hm_pos ht_pos ht_even hγ0 hγ1 ht_eq r D hlight
  have hr_ge : (1 / 2 : ℝ) * Real.log 2 ≤ (r : ℝ) := hlam_ge
  have htail := poisson_tail_le hm_pos ht_pos hη0 hη1 ht_eq hr_ge
  have hr_eq : (r : ℝ) = (1 / 2 : ℝ) * Real.log (2 / β) := rfl
  have harg_eq : ((r : ℝ) / η) * Real.log γ = -u / 2 := by
    rw [hr_eq]
    dsimp [u]
    rw [Real.log_div one_ne_zero hγ0.ne', Real.log_one, zero_sub]
    ring
  rw [harg_eq] at hlb
  have hnum := numeric_large_u_ineq hβ0 hβ1 hη0 hη1 hu_ge rfl hm_u
  have hu_eq : u = Real.log (2 / β) * Real.log (1 / γ) / η := rfl
  rw [← hr_eq, ← hu_eq] at hnum
  linarith

/-- Case-1 counterexample showing that without the parity-feasibility condition `1 ≤ β * m`,
for every constant `c > 0`, at odd blocklength `m = 9`, `β = 1 / 18`, and `η = 2 / 9` (so
`η m = 2` is an even positive integer and `η ≤ 1 / 4`), there exist `γ ∈ (0, 1)` and a
distribution `D` over `𝔽₂^9` satisfying `m > c ln(2/β) ln(1/γ) / (β^2 η)` and `D̂(w) ≥ γ` for all
words of weight `≤ η m`, yet no `β`-balanced word exists in `𝔽₂^9` (`imposs.tex:224-228`). -/
theorem lem_imp_mmt_without_beta_m_ge_one_counterexample (c : ℝ) (hc : 0 < c) :
    ∃ (β γ η : ℝ) (D : PMF (Fin 9 → ZMod 2)),
      0 < β ∧ β ≤ 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ η ≤ 1 / 4 ∧
      (∃ t : ℕ, 0 < t ∧ Even t ∧ (t : ℝ) = η * (9 : ℝ)) ∧
      (9 : ℝ) > c * Real.log (2 / β) * Real.log (1 / γ) / (β ^ 2 * η) ∧
      (∀ w : Fin 9 → ZMod 2, (hammingNorm w : ℝ) ≤ η * (9 : ℝ) → γ ≤ fourierHat D w) ∧
      ¬ ∃ w : Fin 9 → ZMod 2, IsBalancedVec β w := by
  let β : ℝ := 1 / 18
  let η : ℝ := 2 / 9
  have h2β : (1 : ℝ) < 2 / β := by dsimp [β]; norm_num
  have hL_pos : 0 < Real.log (2 / β) := Real.log_pos h2β
  let u : ℝ := (η * β ^ 2) / ((c + 1) * Real.log (2 / β))
  have hu_pos : 0 < u := by dsimp [u, β, η]; positivity
  let γ : ℝ := Real.exp (-u)
  have hγ_pos : 0 < γ := Real.exp_pos _
  have hγ_lt1 : γ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨β, γ, η, PMF.pure 0, by dsimp [β]; norm_num, by dsimp [β]; norm_num, hγ_pos, hγ_lt1,
    by dsimp [η]; norm_num, by dsimp [η]; norm_num,
    ⟨2, by norm_num, even_two, by dsimp [η]; norm_num⟩, ?_, ?_, ?_⟩
  · have hlog_inv : Real.log (1 / γ) = u := by
      dsimp [γ]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog_inv]
    have hc1_ne : c + 1 ≠ 0 := by linarith
    have hval : c * Real.log (2 / β) * u / (β ^ 2 * η) = c / (c + 1) := by
      have hne : (2 / 9 : ℝ) * (1 / 18 : ℝ) ^ 2 ≠ 0 := by norm_num
      dsimp [u, β, η] at hL_pos ⊢
      field_simp [hL_pos.ne', hne, hc1_ne]
    rw [hval]
    have hlt1 : c / (c + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · intro w _
    have hf : fourierHat (PMF.pure (0 : Fin 9 → ZMod 2)) w = 1 := by
      rw [fourierHat_def, Finset.sum_eq_single (0 : Fin 9 → ZMod 2)]
      · simp
      · intro x _ hx; simp [PMF.pure_apply, hx]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    rw [hf]
    exact hγ_lt1.le
  · rintro ⟨w, hw⟩
    rw [isBalancedVec_def] at hw
    have h1 : (17 : ℝ) / 4 ≤ (hammingNorm w : ℝ) := by dsimp [β] at hw; linarith [hw.1]
    have h2 : (hammingNorm w : ℝ) ≤ (19 : ℝ) / 4 := by dsimp [β] at hw; linarith [hw.2]
    have hnat1 : 17 ≤ 4 * hammingNorm w := by
      have : (17 : ℝ) ≤ ((4 * hammingNorm w : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hnat2 : 4 * hammingNorm w ≤ 19 := by
      have : ((4 * hammingNorm w : ℕ) : ℝ) ≤ (19 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- **Distribution optimality / moment-method lower bound (`imposs.tex:224-228`, `lem:imp_mmt`)**:
there exists an absolute constant `c > 0` (`c = 400`) such that for every `0 < β ≤ 1`,
`0 < γ ≤ 1`, `0 < η ≤ 1 / 4`, `1 ≤ β m`, even positive integer `t = η m`, and
`m > c ln(2/β) ln(1/γ) / (β^2 η)`, any distribution `D` over `𝔽₂^m` with `D̂(w) ≥ γ` for all words
of weight `≤ η m` satisfies `D̂(w) ≥ exp(-(ln(2/β) ln(1/γ) / η))` for some `β`-balanced word
`w`. -/
theorem exists_isBalancedVec_fourierHat_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} {β γ η : ℝ} (D : PMF (Fin m → ZMod 2)),
      0 < β → β ≤ 1 → 0 < γ → γ ≤ 1 → 0 < η → η ≤ 1 / 4 →
      1 ≤ β * (m : ℝ) →
      (∃ t : ℕ, 0 < t ∧ Even t ∧ (t : ℝ) = η * (m : ℝ)) →
      (m : ℝ) > c * Real.log (2 / β) * Real.log (1 / γ) / (β ^ 2 * η) →
      (∀ w : Fin m → ZMod 2, (hammingNorm w : ℝ) ≤ η * (m : ℝ) → γ ≤ fourierHat D w) →
      ∃ w : Fin m → ZMod 2, IsBalancedVec β w ∧
        Real.exp (-(Real.log (2 / β) * Real.log (1 / γ) / η)) ≤ fourierHat D w := by
  refine ⟨400, by norm_num, ?_⟩
  intro m β γ η D hβ0 hβ1 hγ0 hγ1 hη0 hη1 hbm ht hm_gt hlight
  rcases lt_or_eq_of_le hγ1 with hγ_lt | rfl
  · by_cases hu : Real.log (2 / β) * Real.log (1 / γ) / η < 3 / 2
    · exact lem_imp_mmt_small_u D hβ0 hβ1 hγ0 hγ_lt hη0 hη1 hbm ht hlight hu
    · exact lem_imp_mmt_large_u D hβ0 hβ1 hγ0 hγ_lt hη0 hη1 ht hm_gt hlight (not_lt.mp hu)
  · obtain ⟨t, ht_pos, _ht_even, ht_eq⟩ := ht
    let k : ℕ := Nat.ceil ((1 - β) * (m : ℝ) / 2)
    have hm_pos : (0 : ℝ) < m := by nlinarith
    have hnonneg : 0 ≤ (1 - β) * (m : ℝ) / 2 := by nlinarith
    have hk_le_m : k ≤ m := Nat.ceil_le.mpr (by nlinarith)
    let w : Fin m → ZMod 2 := fun i ↦ if i.val < k then 1 else 0
    have hwt : hammingNorm w = k := hammingNorm_prefixVec hk_le_m
    have hw_bal : IsBalancedVec β w := by
      rw [isBalancedVec_def, hwt]
      exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one hnonneg]⟩
    refine ⟨w, hw_bal, ?_⟩
    let s : ℕ := (k + t - 1) / t
    let v : Fin s → Fin m → ZMod 2 := fun j i ↦
      if j.val * t ≤ i.val ∧ i.val < min ((j.val + 1) * t) k then 1 else 0
    have hdecomp := prefixVec_decompose (m := m) (k := k) ht_pos
    have h1m : 1 - fourierHat D w ≤ 0 := by
      calc 1 - fourierHat D w
          = 1 - fourierHat D (∑ j : Fin s, v j) := by dsimp only [w]; rw [hdecomp.1]
        _ ≤ ∑ j : Fin s, (1 - fourierHat D (v j)) := one_sub_fourierHat_sum_le D v
        _ ≤ ∑ _j : Fin s, (0 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hle : (hammingNorm (v j) : ℝ) ≤ η * (m : ℝ) := by
              rw [← ht_eq]; exact Nat.cast_le.mpr (hdecomp.2 j)
            linarith [hlight (v j) hle]
        _ = 0 := by simp
    simp only [div_one, Real.log_one, mul_zero, zero_div, neg_zero, Real.exp_zero]
    linarith

/-- Non-vacuity witness showing the hypotheses of `exists_isBalancedVec_fourierHat_ge` are
jointly satisfiable on a genuine distribution (`m = 2000, β = 1, γ = 1 / 2, η = 1 / 4`,
`D = δ₀`). -/
theorem exists_lem_imp_mmt_witness :
    ∃ (m : ℕ) (β γ η : ℝ) (D : PMF (Fin m → ZMod 2)),
      0 < β ∧ β ≤ 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ η ≤ 1 / 4 ∧
      1 ≤ β * (m : ℝ) ∧
      (∃ t : ℕ, 0 < t ∧ Even t ∧ (t : ℝ) = η * (m : ℝ)) ∧
      (m : ℝ) > (400 : ℝ) * Real.log (2 / β) * Real.log (1 / γ) / (β ^ 2 * η) ∧
      (∀ w : Fin m → ZMod 2, (hammingNorm w : ℝ) ≤ η * (m : ℝ) → γ ≤ fourierHat D w) := by
  refine ⟨2000, 1, 1 / 2, 1 / 4, PMF.pure 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ⟨500, by norm_num, by decide, by norm_num⟩, ?_, ?_⟩
  · have hlog2 : Real.log 2 < 0.7 := by
      have h := Real.log_two_lt_d9
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrhs : (400 : ℝ) * Real.log (2 / 1) * Real.log (1 / (1 / 2 : ℝ)) /
        ((1 : ℝ) ^ 2 * (1 / 4 : ℝ)) = 1600 * Real.log 2 * Real.log 2 := by
      norm_num
      ring
    rw [hrhs]
    have hsq : Real.log 2 * Real.log 2 < 0.49 := by nlinarith
    have hm2000 : ((2000 : ℕ) : ℝ) = 2000 := by norm_num
    rw [hm2000]
    linarith
  · intro w _
    have hf : fourierHat (PMF.pure (0 : Fin 2000 → ZMod 2)) w = 1 := by
      rw [fourierHat_def]
      rw [Finset.sum_eq_single (0 : Fin 2000 → ZMod 2)]
      · simp
      · intro x _ hx
        simp [PMF.pure_apply, hx]
      · intro hmem
        exact absurd (Finset.mem_univ 0) hmem
    rw [hf]
    norm_num

end Papers.arxiv_2510_14347
