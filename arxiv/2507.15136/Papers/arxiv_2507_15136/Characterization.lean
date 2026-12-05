module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "Total Loss Functions
   for Measuring the Accuracy of Nonnegative Cross-Sectional Predictions", arXiv:2507.15136
   (v1), https://arxiv.org/abs/2507.15136v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_15136/README.md.
-/

public import Mathlib.Order.Hom.Set
public import Papers.arxiv_2507_15136.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Characterization of Total Loss Functions

This module formalizes Section 3 of Charles D. Coleman, *Total Loss Functions for Measuring
the Accuracy of Nonnegative Cross-Sectional Predictions* (`arXiv:2507.15136v1`), establishing:

1. **Quantile proportion identity**: for an injective loss vector `ℓ : Fin n → ℝ` and
   `1 ≤ k ≤ n`, the proportion of units with `ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ`
   equals `k / n`.
2. **Anonymity (Assumption 5)**: verified for `arithmeticTotalLoss`,
   `multiplicativeTotalLoss`, `maxTotalLoss`, `quantileTotalLoss`, `lTypeTotalLoss`, and
   `lTypeTotalLossDesc`.
3. **Strict monotonicity (Assumption 6)**: verified globally for `arithmeticTotalLoss` and
   `lTypeTotalLoss` / `lTypeTotalLossDesc` with positive coefficients (`IsLPlusCoeffs`),
   verified on `(0, ∞)` for `multiplicativeTotalLoss`, and refuted on `[0, ∞)` when `n ≥ 2`.
4. **Lemma 1 and Corollary 1**: for `n ≥ 2`, `quantileTotalLoss` (for every `q ∈ ℝ`, including
   `q < 1` and `q = 1`, i.e., `maxTotalLoss`) and `lTypeTotalLoss` / `lTypeTotalLossDesc` with
   at least one zero coefficient violate coordinatewise strict monotonicity on `(0, ∞)`, whereas
   for `n = 1` every `quantileTotalLoss` is strictly monotone.
5. **Literal Assumption 6 erratum witness**: `maxTotalLoss`, `quantileTotalLoss`, and nontrivial
   nonnegative `lTypeTotalLoss` satisfy `IsAllCoordStrictMonoTotalLossOn` when all coordinates
   increase simultaneously.
6. **Corollary 2**: strictly increasing functions generate order isomorphisms (`OrderIso`),
   compose cleanly, preserve rankings, and preserve both anonymity and strict monotonicity.
7. **Theorems 1–3 (admissibility and non-uniqueness)**: positive monotone transforms of
   `arithmeticTotalLoss`, `multiplicativeTotalLoss`, and `lTypeTotalLoss` (with positive
   coefficients) satisfy Assumptions 5 and 6; conversely, for `n ≥ 2`, the quadratic power-sum
   loss `∑ i, (ℓ i) ^ 2` satisfies both Assumptions 5 and 6 on `(0, ∞)` without being a
   function of `arithmeticTotalLoss`, `multiplicativeTotalLoss`, or `lTypeTotalLoss`, and the
   weighted sum `∑ i, (i + 1) * ℓ i` satisfies Assumption 6 without Assumption 5.

## Main declarations

* `quantileIndex_div`, `le_quantileTotalLoss_proportion_card`,
  `quantileTotalLoss_proportion_card_eq`, `quantileTotalLoss_proportion_eq`: quantile rank and
  proportion characterization for Definition 3.
* `isAnonymousTotalLoss_arithmeticTotalLoss`, `isAnonymousTotalLoss_multiplicativeTotalLoss`,
  `isAnonymousTotalLoss_maxTotalLoss`, `isAnonymousTotalLoss_quantileTotalLoss`,
  `isAnonymousTotalLoss_lTypeTotalLoss`, `isAnonymousTotalLoss_lTypeTotalLossDesc`: Assumption 5.
* `isStrictMonoTotalLoss_arithmeticTotalLoss`, `isStrictMonoTotalLoss_lTypeTotalLoss`,
  `isStrictMonoTotalLoss_lTypeTotalLossDesc`,
  `isStrictMonoTotalLossOn_pos_multiplicativeTotalLoss`: Assumption 6 admissibility.
* `quantileTotalLoss_not_strictMonoTotalLossOn`, `maxTotalLoss_not_strictMonoTotalLossOn_pos`,
  `lTypeTotalLoss_not_strictMonoTotalLossOn`, `lTypeTotalLossDesc_not_strictMonoTotalLossOn`:
  Lemma 1 and Corollary 1.
* `isAllCoordStrictMonoTotalLossOn_maxTotalLoss`,
  `isAllCoordStrictMonoTotalLossOn_quantileTotalLoss`,
  `isAllCoordStrictMonoTotalLossOn_lTypeTotalLoss`: literal Assumption 6 erratum witnesses.
* `totalLossOrderIsoOn`, `totalLossOrderIso`, `IsAnonymousTotalLoss.comp`,
  `IsStrictMonoTotalLossOn.comp`: Corollary 2.
* `admissible_arithmeticTotalLoss_comp`, `admissible_multiplicativeTotalLoss_comp`,
  `admissible_lTypeTotalLoss_comp`, `powerSumTotalLoss`,
  `powerSumTotalLoss_not_comp_arithmeticTotalLoss`,
  `powerSumTotalLoss_not_comp_multiplicativeTotalLoss`,
  `powerSumTotalLoss_not_comp_lTypeTotalLoss`, `weightedSumTotalLoss`,
  `weightedSumTotalLoss_not_anonymous`: Theorems 1–3 sufficiency and counterexamples.

## Source correspondence

* Section 3, Definition 3 proportion identity: `quantileIndex_div`,
  `le_quantileTotalLoss_proportion_card`, `quantileTotalLoss_proportion_card_eq`,
  `quantileTotalLoss_proportion_eq`.
* Section 3, Assumption 5: `isAnonymousTotalLoss_arithmeticTotalLoss`,
  `isAnonymousTotalLoss_multiplicativeTotalLoss`, `isAnonymousTotalLoss_maxTotalLoss`,
  `isAnonymousTotalLoss_quantileTotalLoss`, `isAnonymousTotalLoss_lTypeTotalLoss`,
  `isAnonymousTotalLoss_lTypeTotalLossDesc`.
* Section 3, Assumption 6: `isStrictMonoTotalLoss_arithmeticTotalLoss`,
  `isStrictMonoTotalLossOn_pos_arithmeticTotalLoss`, `isStrictMonoTotalLoss_lTypeTotalLoss`,
  `isStrictMonoTotalLoss_lTypeTotalLossDesc`,
  `isStrictMonoTotalLossOn_pos_multiplicativeTotalLoss`,
  `multiplicativeTotalLoss_not_strictMonoTotalLossOn_nonneg`.
* Section 3, Lemma 1: `quantileTotalLoss_not_strictMonoTotalLossOn_of_index_lt`,
  `quantileTotalLoss_not_strictMonoTotalLossOn_of_le`,
  `maxTotalLoss_not_strictMonoTotalLossOn_pos`, `quantileTotalLoss_not_strictMonoTotalLossOn_one`,
  `quantileTotalLoss_not_strictMonoTotalLossOn`, `quantileTotalLoss_not_strictMonoTotalLoss`,
  `isStrictMonoTotalLoss_quantileTotalLoss_one_dim`.
* Section 3, Corollary 1: `lTypeTotalLoss_not_strictMonoTotalLossOn_of_exists_nonpos`,
  `lTypeTotalLoss_not_strictMonoTotalLossOn`, `lTypeTotalLossDesc_not_strictMonoTotalLossOn`.
* Section 3, Theorems 1–3: `admissible_arithmeticTotalLoss_comp`,
  `admissible_multiplicativeTotalLoss_comp`, `admissible_lTypeTotalLoss_comp`,
  `powerSumTotalLoss`, `isAnonymousTotalLoss_powerSumTotalLoss`,
  `isStrictMonoTotalLossOn_pos_powerSumTotalLoss`,
  `powerSumTotalLoss_not_comp_arithmeticTotalLoss`,
  `powerSumTotalLoss_not_comp_multiplicativeTotalLoss`,
  `powerSumTotalLoss_not_comp_lTypeTotalLoss`, `weightedSumTotalLoss`,
  `isStrictMonoTotalLoss_weightedSumTotalLoss`, `weightedSumTotalLoss_not_anonymous`.
* Section 3, Corollary 2: `totalLossOrderIsoOn`, `totalLossOrderIso`,
  `strictMonoOn_comp_strictMonoOn`, `strictMonoOn_comp_lt_iff`, `IsAnonymousTotalLoss.comp`,
  `IsStrictMonoTotalLossOn.comp`, `IsStrictMonoTotalLoss.comp`,
  `monotone_not_injective_const_zero`.

## Formalization Notes

* Under the literal wording of Assumption 6 (`IsAllCoordStrictMonoTotalLossOn`), where every
  coordinate increases strictly simultaneously, `maxTotalLoss`, `quantileTotalLoss`, and
  `lTypeTotalLoss` with nonnegative nontrivial weights all satisfy monotonicity
  (`isAllCoordStrictMonoTotalLossOn_maxTotalLoss`,
  `isAllCoordStrictMonoTotalLossOn_quantileTotalLoss`,
  `isAllCoordStrictMonoTotalLossOn_lTypeTotalLoss`), contradicting Lemma 1 and Corollary 1.
* The uniqueness ("only") assertions in Theorems 1–3 fail for `n ≥ 2`: `powerSumTotalLoss`
  satisfies both anonymity and strict monotonicity on `(0, ∞)` without being a function of
  `arithmeticTotalLoss`, `multiplicativeTotalLoss`, or `lTypeTotalLoss`, and
  `weightedSumTotalLoss` satisfies strict monotonicity without anonymity.
-/

public section

namespace Papers.arxiv_2507_15136

/-! ### Quantile Proportion Characterization -/

/-- At quantile level `q = k / n` with `1 ≤ k ≤ n`, `quantileIndex` selects the `(k - 1)`-th
zero-based order statistic. -/
theorem quantileIndex_div {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    quantileIndex n hn ((k : ℝ) / n) = ⟨k - 1, by omega⟩ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((k : ℝ) / n) * n = (k : ℝ) := div_mul_cancel₀ _ hn0
  ext
  rw [quantileIndex_def]
  dsimp only
  rw [hmul, Nat.ceil_natCast]
  omega

/-- For any tuple `ℓ : Fin n → ℝ` and `1 ≤ k ≤ n`, at least `k` coordinates satisfy
`ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ`. -/
theorem le_quantileTotalLoss_proportion_card {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ℓ : Fin n → ℝ) :
    k ≤ (Finset.univ.filter fun i : Fin n ↦
      ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ).card := by
  classical
  set qv : ℝ := quantileTotalLoss hn ((k : ℝ) / n) ℓ
  have hq : qv = Tuple.sortedFun ℓ ⟨k - 1, by omega⟩ := by
    rw [show qv = quantileTotalLoss hn ((k : ℝ) / n) ℓ from rfl, quantileTotalLoss_apply,
      quantileIndex_div hn hk1 hkn]
  have hlt : k - 1 <
      (Finset.univ.filter fun i : Fin n ↦ Tuple.sortedFun ℓ i ≤ qv).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sortedFun ℓ)).2 (le_of_eq hq.symm)
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ Tuple.sortedFun ℓ i ≤ qv).card =
        (Finset.univ.filter fun i : Fin n ↦ ℓ i ≤ qv).card := by
    refine Finset.card_bij (fun i _ ↦ Tuple.sort ℓ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ (Tuple.sort ℓ).injective h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tuple.sortedFun_def,
        Function.comp_apply] at hi ⊢
      exact hi
    · intro j hj
      refine ⟨(Tuple.sort ℓ).symm j, ?_, (Tuple.sort ℓ).apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tuple.sortedFun_def,
        Function.comp_apply, Equiv.apply_symm_apply] at hj ⊢
      exact hj
  omega

/-- When `ℓ : Fin n → ℝ` is injective and `1 ≤ k ≤ n`, the number of coordinates with
`ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ` equals `k`, so their proportion is `k / n`. -/
theorem quantileTotalLoss_proportion_card_eq {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ℓ : Fin n → ℝ} (hinj : Function.Injective ℓ) :
    (Finset.univ.filter fun i : Fin n ↦
      ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ).card = k := by
  classical
  apply le_antisymm _ (le_quantileTotalLoss_proportion_card hn hk1 hkn ℓ)
  set idx : Fin n := ⟨k - 1, by omega⟩
  have hsorted_inj : Function.Injective (Tuple.sortedFun ℓ) := by
    rw [Tuple.sortedFun_def]
    exact hinj.comp (Tuple.sort ℓ).injective
  have hsorted_strict : StrictMono (Tuple.sortedFun ℓ) :=
    (Tuple.monotone_sortedFun ℓ).strictMono_of_injective hsorted_inj
  have hsub :
      (Finset.univ.filter fun i : Fin n ↦
        ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ) ⊆
        (Finset.Iic idx).image (Tuple.sort ℓ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, quantileTotalLoss_apply,
      quantileIndex_div hn hk1 hkn] at hi
    rw [Finset.mem_image]
    refine ⟨(Tuple.sort ℓ).symm i, ?_, (Tuple.sort ℓ).apply_symm_apply i⟩
    rw [Finset.mem_Iic]
    have hle : Tuple.sortedFun ℓ ((Tuple.sort ℓ).symm i) ≤ Tuple.sortedFun ℓ idx := by
      simpa only [Tuple.sortedFun_def, Function.comp_apply, Equiv.apply_symm_apply] using hi
    exact hsorted_strict.le_iff_le.mp hle
  calc
    (Finset.univ.filter fun i : Fin n ↦ ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ).card
      ≤ ((Finset.Iic idx).image (Tuple.sort ℓ)).card := Finset.card_le_card hsub
    _ = (Finset.Iic idx).card := Finset.card_image_of_injective _ (Tuple.sort ℓ).injective
    _ = k := by
      rw [Fin.card_Iic]
      dsimp only [idx]
      omega

/-- For an injective loss vector `ℓ : Fin n → ℝ` and `1 ≤ k ≤ n`, the proportion of units whose
individual loss is at most `quantileTotalLoss hn ((k : ℝ) / n) ℓ` equals `(k : ℝ) / n`. -/
theorem quantileTotalLoss_proportion_eq {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ℓ : Fin n → ℝ} (hinj : Function.Injective ℓ) :
    ((Finset.univ.filter fun i : Fin n ↦
      ℓ i ≤ quantileTotalLoss hn ((k : ℝ) / n) ℓ).card : ℝ) / n = (k : ℝ) / n := by
  rw [quantileTotalLoss_proportion_card_eq hn hk1 hkn hinj]

/-! ### Anonymity of Total Loss Functions -/

/-- The arithmetic total loss function is anonymous. -/
theorem isAnonymousTotalLoss_arithmeticTotalLoss (n : ℕ) :
    IsAnonymousTotalLoss (arithmeticTotalLoss (n := n)) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  simp only [arithmeticTotalLoss_apply]
  exact Equiv.sum_comp σ ℓ

/-- The multiplicative total loss function is anonymous. -/
theorem isAnonymousTotalLoss_multiplicativeTotalLoss (n : ℕ) :
    IsAnonymousTotalLoss (multiplicativeTotalLoss (n := n)) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  simp only [multiplicativeTotalLoss_apply]
  exact Equiv.prod_comp σ ℓ

/-- The maximum total loss function is anonymous. -/
theorem isAnonymousTotalLoss_maxTotalLoss {n : ℕ} (hn : 0 < n) :
    IsAnonymousTotalLoss (maxTotalLoss hn) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  rw [maxTotalLoss_eq_sortedFun_last, maxTotalLoss_eq_sortedFun_last, Tuple.sortedFun_comp_equiv]

/-- Every quantile total loss function is anonymous. -/
theorem isAnonymousTotalLoss_quantileTotalLoss {n : ℕ} (hn : 0 < n) (q : ℝ) :
    IsAnonymousTotalLoss (quantileTotalLoss hn q) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  simp only [quantileTotalLoss_apply, Tuple.sortedFun_comp_equiv]

/-- Every `L`-type total loss function is anonymous. -/
theorem isAnonymousTotalLoss_lTypeTotalLoss {n : ℕ} (c : Fin n → ℝ) :
    IsAnonymousTotalLoss (lTypeTotalLoss c) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  simp only [lTypeTotalLoss_apply, Tuple.sortedFun_comp_equiv]

/-- Every descending `L`-type total loss function is anonymous. -/
theorem isAnonymousTotalLoss_lTypeTotalLossDesc {n : ℕ} (c : Fin n → ℝ) :
    IsAnonymousTotalLoss (lTypeTotalLossDesc c) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  rw [lTypeTotalLossDesc_eq_lTypeTotalLoss, lTypeTotalLossDesc_eq_lTypeTotalLoss]
  exact (isAnonymousTotalLoss_def _).mp (isAnonymousTotalLoss_lTypeTotalLoss (c ∘ Fin.rev)) ℓ σ

/-! ### Strict Monotonicity of Admissible Total Loss Functions -/

/-- The arithmetic total loss function is coordinatewise strictly monotone on all of `ℝ`. -/
theorem isStrictMonoTotalLoss_arithmeticTotalLoss (n : ℕ) :
    IsStrictMonoTotalLoss (arithmeticTotalLoss (n := n)) := by
  rw [isStrictMonoTotalLoss_def]
  intro ℓ ℓ' hle ⟨i₀, hlt⟩
  simp only [arithmeticTotalLoss_apply]
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩

/-- The arithmetic total loss function is coordinatewise strictly monotone on `(0, ∞)`. -/
theorem isStrictMonoTotalLossOn_pos_arithmeticTotalLoss (n : ℕ) :
    IsStrictMonoTotalLossOn (Set.Ioi 0) (arithmeticTotalLoss (n := n)) :=
  (isStrictMonoTotalLoss_arithmeticTotalLoss n).on (Set.Ioi 0)

/-- An `L_+`-type total loss function (`c i > 0` for all `i`) is coordinatewise strictly monotone
on all of `ℝ`. -/
theorem isStrictMonoTotalLoss_lTypeTotalLoss {n : ℕ} {c : Fin n → ℝ} (hc : IsLPlusCoeffs c) :
    IsStrictMonoTotalLoss (lTypeTotalLoss c) := by
  rw [isLPlusCoeffs_def] at hc
  rw [isStrictMonoTotalLoss_def]
  intro ℓ ℓ' hle ⟨i₀, hlt⟩
  have hord : ∀ k : Fin n, Tuple.sortedFun ℓ k ≤ Tuple.sortedFun ℓ' k :=
    Tuple.sortedFun_le_sortedFun_of_perm (σ := Equiv.refl (Fin n)) hle
  have hsum_lt : (∑ k : Fin n, Tuple.sortedFun ℓ k) < ∑ k : Fin n, Tuple.sortedFun ℓ' k := by
    have hsum1 : (∑ k : Fin n, Tuple.sortedFun ℓ k) = ∑ i : Fin n, ℓ i := by
      simp only [Tuple.sortedFun_def]
      exact Equiv.sum_comp (Tuple.sort ℓ) ℓ
    have hsum2 : (∑ k : Fin n, Tuple.sortedFun ℓ' k) = ∑ i : Fin n, ℓ' i := by
      simp only [Tuple.sortedFun_def]
      exact Equiv.sum_comp (Tuple.sort ℓ') ℓ'
    rw [hsum1, hsum2]
    exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  have hex : ∃ k : Fin n, Tuple.sortedFun ℓ k < Tuple.sortedFun ℓ' k := by
    by_contra! hall
    have hsum_ge : (∑ k : Fin n, Tuple.sortedFun ℓ' k) ≤ ∑ k : Fin n, Tuple.sortedFun ℓ k :=
      Finset.sum_le_sum fun k _ ↦ hall k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  simp only [lTypeTotalLoss_apply]
  exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hord k) (le_of_lt (hc k)))
    ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hk₀ (hc k₀)⟩

/-- A descending `L_+`-type total loss function (`c i > 0` for all `i`) is coordinatewise strictly
monotone on all of `ℝ`. -/
theorem isStrictMonoTotalLoss_lTypeTotalLossDesc {n : ℕ} {c : Fin n → ℝ} (hc : IsLPlusCoeffs c) :
    IsStrictMonoTotalLoss (lTypeTotalLossDesc c) := by
  rw [isStrictMonoTotalLoss_def]
  intro ℓ ℓ' hle hlt
  rw [lTypeTotalLossDesc_eq_lTypeTotalLoss, lTypeTotalLossDesc_eq_lTypeTotalLoss]
  have hc' : IsLPlusCoeffs (c ∘ Fin.rev) := by
    rw [isLPlusCoeffs_def] at hc ⊢
    exact fun i ↦ hc i.rev
  exact (isStrictMonoTotalLoss_def _).mp (isStrictMonoTotalLoss_lTypeTotalLoss hc') hle hlt

/-- The multiplicative total loss function is coordinatewise strictly monotone on `(0, ∞)`. -/
theorem isStrictMonoTotalLossOn_pos_multiplicativeTotalLoss (n : ℕ) :
    IsStrictMonoTotalLossOn (Set.Ioi 0) (multiplicativeTotalLoss (n := n)) := by
  rw [isStrictMonoTotalLossOn_def]
  intro ℓ ℓ' hℓ _ hle ⟨i₀, hlt⟩
  simp only [multiplicativeTotalLoss_apply]
  exact Finset.prod_lt_prod₀ (fun i _ ↦ hℓ i) (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩

/-- Strict positivity of individual losses (`Set.Ioi 0`) is essential for the multiplicative total
loss: on `[0, ∞)` with `n ≥ 2`, `multiplicativeTotalLoss` is not strictly monotone because a zero
factor annihilates strict increases in other coordinates. -/
theorem multiplicativeTotalLoss_not_strictMonoTotalLossOn_nonneg {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsStrictMonoTotalLossOn (Set.Ici 0) (multiplicativeTotalLoss (n := n)) := by
  rw [isStrictMonoTotalLossOn_def]
  intro hmono
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let ℓ : Fin n → ℝ := fun _ ↦ 0
  let ℓ' : Fin n → ℝ := fun i ↦ if i = i1 then 1 else 0
  have hlt : multiplicativeTotalLoss ℓ < multiplicativeTotalLoss ℓ' := by
    refine hmono (fun _ ↦ le_rfl) (fun i ↦ ?_) (fun i ↦ ?_) ⟨i1, ?_⟩
    · by_cases hi : i = i1 <;> simp [ℓ', hi]
    · by_cases hi : i = i1 <;> simp [ℓ, ℓ', hi]
    · simp [ℓ, ℓ']
  have h0 : multiplicativeTotalLoss ℓ = 0 := by
    rw [multiplicativeTotalLoss_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) rfl
  have h0' : multiplicativeTotalLoss ℓ' = 0 := by
    rw [multiplicativeTotalLoss_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [ℓ', hne.symm])
  linarith

/-! ### Failure of Strict Monotonicity for Quantile and Degenerate `L`-Type Losses -/

/-- Whenever `n ≥ 2` and the quantile rank index satisfies `quantileIndex n hn q < n - 1`,
increasing the largest coordinate leaves `quantileTotalLoss` unchanged, violating coordinatewise
strict monotonicity on `(0, ∞)`. -/
theorem quantileTotalLoss_not_strictMonoTotalLossOn_of_index_lt {n : ℕ} (hn : 1 < n) {q : ℝ}
    (hq : (quantileIndex n (Nat.zero_lt_of_lt hn) q : ℕ) < n - 1) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (quantileTotalLoss (Nat.zero_lt_of_lt hn) q) := by
  rw [isStrictMonoTotalLossOn_def]
  intro hmono
  let top : Fin n := ⟨n - 1, by omega⟩
  let ℓ : Fin n → ℝ := fun i ↦ (i : ℝ) + 1
  let ℓ' : Fin n → ℝ := fun i ↦ if i = top then (n : ℝ) + 1 else (i : ℝ) + 1
  have hmono_ℓ : Monotone ℓ := by
    intro i j hij
    dsimp only [ℓ]
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  have hmono_ℓ' : Monotone ℓ' := by
    intro i j hij
    dsimp only [ℓ']
    by_cases hi : i = top
    · have hj : j = top := Fin.ext (by
        have h1 : (i : ℕ) = n - 1 := congrArg Fin.val hi
        have h2 : (j : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
        omega)
      simp [hi, hj]
    · by_cases hj : j = top
      · simp only [hi, hj, ↓reduceIte]
        have : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt i.isLt)
        linarith
      · simp only [hi, hj, ↓reduceIte]
        have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
        linarith
  have hlt : quantileTotalLoss (Nat.zero_lt_of_lt hn) q ℓ <
      quantileTotalLoss (Nat.zero_lt_of_lt hn) q ℓ' := by
    refine hmono (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ⟨top, ?_⟩
    · change 0 < ℓ i
      dsimp only [ℓ]
      positivity
    · change 0 < ℓ' i
      dsimp only [ℓ']
      split_ifs <;> positivity
    · dsimp only [ℓ, ℓ']
      by_cases hi : i = top
      · simp only [hi, ↓reduceIte]
        have : ((top : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt top.isLt)
        linarith
      · simp [hi]
    · simp only [ℓ, ℓ', ↓reduceIte, top]
      have : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Nat.sub_lt (by omega) Nat.one_pos)
      linarith
  have hne_idx : quantileIndex n (Nat.zero_lt_of_lt hn) q ≠ top := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only [top] at this
    omega
  rw [quantileTotalLoss_apply, quantileTotalLoss_apply,
    Tuple.sortedFun_eq_self_of_monotone hmono_ℓ,
    Tuple.sortedFun_eq_self_of_monotone hmono_ℓ'] at hlt
  simp [ℓ, ℓ', hne_idx] at hlt

/-- For `n ≥ 2` and any quantile level `q ≤ (n - 1) / n` (covering every `q < 1` at grid points),
`quantileTotalLoss` violates coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem quantileTotalLoss_not_strictMonoTotalLossOn_of_le {n : ℕ} (hn : 1 < n) {q : ℝ}
    (hq : q ≤ ((n - 1 : ℕ) : ℝ) / n) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (quantileTotalLoss (Nat.zero_lt_of_lt hn) q) :=
  quantileTotalLoss_not_strictMonoTotalLossOn_of_index_lt hn (quantileIndex_lt_last_of_le hn hq)

/-- For `n ≥ 2`, `maxTotalLoss` violates coordinatewise strict monotonicity on `(0, ∞)` because
increasing a strictly sub-maximal coordinate leaves the maximum unchanged. -/
theorem maxTotalLoss_not_strictMonoTotalLossOn_pos {n : ℕ} (hn : 1 < n) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (maxTotalLoss (Nat.zero_lt_of_lt hn)) := by
  rw [isStrictMonoTotalLossOn_def]
  intro hmono
  let top : Fin n := ⟨n - 1, by omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  have hne : z0 ≠ top := by
    intro h
    have := congrArg Fin.val h
    dsimp only [z0, top] at this
    omega
  let ℓ : Fin n → ℝ := fun i ↦ if i = top then 2 else 1
  let ℓ' : Fin n → ℝ := fun i ↦ if i = top then 2 else (3 / 2 : ℝ)
  have hlt : maxTotalLoss (Nat.zero_lt_of_lt hn) ℓ < maxTotalLoss (Nat.zero_lt_of_lt hn) ℓ' := by
    refine hmono (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ⟨z0, ?_⟩
    · change 0 < ℓ i
      dsimp only [ℓ]
      split_ifs <;> norm_num
    · change 0 < ℓ' i
      dsimp only [ℓ']
      split_ifs <;> norm_num
    · dsimp only [ℓ, ℓ']
      split_ifs <;> norm_num
    · simp [ℓ, ℓ', hne]
      norm_num
  have hmax1 : maxTotalLoss (Nat.zero_lt_of_lt hn) ℓ = 2 := by
    apply le_antisymm
    · rw [maxTotalLoss_le_iff]
      intro i
      dsimp only [ℓ]
      split_ifs <;> norm_num
    · have hle := le_maxTotalLoss (Nat.zero_lt_of_lt hn) ℓ top
      simpa [ℓ] using hle
  have hmax2 : maxTotalLoss (Nat.zero_lt_of_lt hn) ℓ' = 2 := by
    apply le_antisymm
    · rw [maxTotalLoss_le_iff]
      intro i
      dsimp only [ℓ']
      split_ifs <;> norm_num
    · have hle := le_maxTotalLoss (Nat.zero_lt_of_lt hn) ℓ' top
      simpa [ℓ'] using hle
  linarith

/-- At `q = 1`, `quantileTotalLoss` reduces to `maxTotalLoss` and violates coordinatewise strict
monotonicity on `(0, ∞)` whenever `n ≥ 2`. -/
theorem quantileTotalLoss_not_strictMonoTotalLossOn_one {n : ℕ} (hn : 1 < n) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (quantileTotalLoss (Nat.zero_lt_of_lt hn) 1) := by
  intro hmono
  apply maxTotalLoss_not_strictMonoTotalLossOn_pos hn
  rw [isStrictMonoTotalLossOn_def] at hmono ⊢
  intro ℓ ℓ' hℓ hℓ' hle hlt
  rw [← quantileTotalLoss_one, ← quantileTotalLoss_one]
  exact hmono hℓ hℓ' hle hlt

/-- For every `n ≥ 2` and every `q : ℝ`, `quantileTotalLoss` violates coordinatewise strict
monotonicity on `(0, ∞)`. -/
theorem quantileTotalLoss_not_strictMonoTotalLossOn {n : ℕ} (hn : 1 < n) (q : ℝ) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (quantileTotalLoss (Nat.zero_lt_of_lt hn) q) := by
  by_cases htop : (quantileIndex n (Nat.zero_lt_of_lt hn) q : ℕ) < n - 1
  · exact quantileTotalLoss_not_strictMonoTotalLossOn_of_index_lt hn htop
  · have hidx : quantileIndex n (Nat.zero_lt_of_lt hn) q = ⟨n - 1, by omega⟩ := by
      ext
      have hle : (quantileIndex n (Nat.zero_lt_of_lt hn) q : ℕ) ≤ n - 1 :=
        Nat.le_sub_one_of_lt (quantileIndex n (Nat.zero_lt_of_lt hn) q).isLt
      exact Nat.le_antisymm hle (Nat.not_lt.mp htop)
    intro hmono
    apply maxTotalLoss_not_strictMonoTotalLossOn_pos hn
    rw [isStrictMonoTotalLossOn_def] at hmono ⊢
    intro ℓ ℓ' hℓ hℓ' hle hlt
    have heq : ∀ u : Fin n → ℝ,
        maxTotalLoss (Nat.zero_lt_of_lt hn) u =
          quantileTotalLoss (Nat.zero_lt_of_lt hn) q u := by
      intro u
      rw [maxTotalLoss_eq_sortedFun_last, quantileTotalLoss_apply, hidx]
    rw [heq ℓ, heq ℓ']
    exact hmono hℓ hℓ' hle hlt

/-- For every `n ≥ 2` and every `q : ℝ`, `quantileTotalLoss` violates global coordinatewise
strict monotonicity. -/
theorem quantileTotalLoss_not_strictMonoTotalLoss {n : ℕ} (hn : 1 < n) (q : ℝ) :
    ¬ IsStrictMonoTotalLoss (quantileTotalLoss (Nat.zero_lt_of_lt hn) q) := by
  intro hmono
  exact quantileTotalLoss_not_strictMonoTotalLossOn hn q (hmono.on (Set.Ioi 0))

/-- Boundary case `n = 1`: with a single cross-sectional unit, every quantile total loss
coincides with the single coordinate and is strictly monotone. -/
theorem isStrictMonoTotalLoss_quantileTotalLoss_one_dim (q : ℝ) :
    IsStrictMonoTotalLoss (quantileTotalLoss (n := 1) Nat.one_pos q) := by
  rw [isStrictMonoTotalLoss_def]
  intro ℓ ℓ' _ ⟨i₀, hlt⟩
  have hi₀ : i₀ = 0 := Subsingleton.elim i₀ 0
  subst hi₀
  have hidx : quantileIndex 1 Nat.one_pos q = 0 := Subsingleton.elim _ 0
  rw [quantileTotalLoss_apply, quantileTotalLoss_apply, hidx,
    Tuple.sortedFun_eq_self_of_monotone (fun a b _ ↦ by rw [Subsingleton.elim a b]),
    Tuple.sortedFun_eq_self_of_monotone (fun a b _ ↦ by rw [Subsingleton.elim a b])]
  exact hlt

/-- If an `L`-type coefficient vector `c : Fin n → ℝ` has `c k ≤ 0` for some rank `k`, then
`lTypeTotalLoss c` violates coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem lTypeTotalLoss_not_strictMonoTotalLossOn_of_exists_nonpos {n : ℕ} {c : Fin n → ℝ}
    (hc : ∃ k : Fin n, c k ≤ 0) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (lTypeTotalLoss c) := by
  classical
  obtain ⟨k, hck⟩ := hc
  rw [isStrictMonoTotalLossOn_def]
  intro hmono
  let ℓ : Fin n → ℝ := fun i ↦ (i : ℝ) + 1
  let ℓ' : Fin n → ℝ := fun i ↦ if i = k then (i : ℝ) + 3 / 2 else (i : ℝ) + 1
  have hmono_ℓ : Monotone ℓ := by
    intro i j hij
    dsimp only [ℓ]
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  have hmono_ℓ' : Monotone ℓ' := by
    intro i j hij
    dsimp only [ℓ']
    rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt_ij)
      split_ifs <;> linarith
  have hlt : lTypeTotalLoss c ℓ < lTypeTotalLoss c ℓ' := by
    refine hmono (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ⟨k, ?_⟩
    · change 0 < ℓ i
      dsimp only [ℓ]
      positivity
    · change 0 < ℓ' i
      dsimp only [ℓ']
      split_ifs <;> positivity
    · dsimp only [ℓ, ℓ']
      split_ifs <;> linarith
    · simp [ℓ, ℓ']
      norm_num
  rw [lTypeTotalLoss_apply, lTypeTotalLoss_apply,
    Tuple.sortedFun_eq_self_of_monotone hmono_ℓ,
    Tuple.sortedFun_eq_self_of_monotone hmono_ℓ'] at hlt
  have hle_sum : (∑ i : Fin n, c i * ℓ' i) ≤ ∑ i : Fin n, c i * ℓ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = k
    · subst hi
      simp only [ℓ, ℓ', ↓reduceIte]
      nlinarith
    · simp [ℓ, ℓ', hi]
  linarith

/-- Whenever at least one `L`-type coefficient `c k` vanishes, `lTypeTotalLoss c` violates
coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem lTypeTotalLoss_not_strictMonoTotalLossOn {n : ℕ} {c : Fin n → ℝ}
    (hc : ∃ k : Fin n, c k = 0) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (lTypeTotalLoss c) := by
  obtain ⟨k, hck⟩ := hc
  exact lTypeTotalLoss_not_strictMonoTotalLossOn_of_exists_nonpos ⟨k, le_of_eq hck⟩

/-- Whenever at least one descending `L`-type coefficient `c k` vanishes, `lTypeTotalLossDesc c`
violates coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem lTypeTotalLossDesc_not_strictMonoTotalLossOn {n : ℕ} {c : Fin n → ℝ}
    (hc : ∃ k : Fin n, c k = 0) :
    ¬ IsStrictMonoTotalLossOn (Set.Ioi 0) (lTypeTotalLossDesc c) := by
  obtain ⟨k, hck⟩ := hc
  intro hmono
  apply lTypeTotalLoss_not_strictMonoTotalLossOn (c := c ∘ Fin.rev) ⟨k.rev, by simp [hck]⟩
  rw [isStrictMonoTotalLossOn_def] at hmono ⊢
  intro ℓ ℓ' hℓ hℓ' hle hlt
  rw [← lTypeTotalLossDesc_eq_lTypeTotalLoss, ← lTypeTotalLossDesc_eq_lTypeTotalLoss]
  exact hmono hℓ hℓ' hle hlt

/-! ### Literal Assumption 6 Refutation (Source Erratum Witness) -/

/-- Under the literal simultaneous-increase condition (`IsAllCoordStrictMonoTotalLossOn`),
`maxTotalLoss` is strictly monotone on every domain `S ⊆ ℝ`. -/
theorem isAllCoordStrictMonoTotalLossOn_maxTotalLoss {n : ℕ} (hn : 0 < n) (S : Set ℝ) :
    IsAllCoordStrictMonoTotalLossOn S (maxTotalLoss hn) := by
  rw [isAllCoordStrictMonoTotalLossOn_def]
  intro ℓ ℓ' _ _ hlt
  rw [maxTotalLoss_lt_iff]
  intro i
  exact lt_of_lt_of_le (hlt i) (le_maxTotalLoss hn ℓ' i)

/-- Under the literal simultaneous-increase condition (`IsAllCoordStrictMonoTotalLossOn`),
`quantileTotalLoss` is strictly monotone for every `q : ℝ` on every domain `S ⊆ ℝ`. -/
theorem isAllCoordStrictMonoTotalLossOn_quantileTotalLoss {n : ℕ} (hn : 0 < n) (q : ℝ)
    (S : Set ℝ) :
    IsAllCoordStrictMonoTotalLossOn S (quantileTotalLoss hn q) := by
  rw [isAllCoordStrictMonoTotalLossOn_def]
  intro ℓ ℓ' _ _ hlt
  simp only [quantileTotalLoss_apply]
  exact Tuple.sortedFun_lt_sortedFun_of_perm (σ := Equiv.refl (Fin n)) hlt (quantileIndex n hn q)

/-- Under the literal simultaneous-increase condition (`IsAllCoordStrictMonoTotalLossOn`),
every `L`-type total loss with `c i ≥ 0` and at least one `c i > 0` (including trimmed means and
single quantiles) is strictly monotone on every domain `S ⊆ ℝ`. -/
theorem isAllCoordStrictMonoTotalLossOn_lTypeTotalLoss {n : ℕ} {c : Fin n → ℝ}
    (hc : IsLTypeCoeffs c) (hpos : ∃ i : Fin n, 0 < c i) (S : Set ℝ) :
    IsAllCoordStrictMonoTotalLossOn S (lTypeTotalLoss c) := by
  rw [isLTypeCoeffs_def] at hc
  obtain ⟨i₀, hi₀⟩ := hpos
  rw [isAllCoordStrictMonoTotalLossOn_def]
  intro ℓ ℓ' _ _ hlt
  have hord : ∀ k : Fin n, Tuple.sortedFun ℓ k < Tuple.sortedFun ℓ' k :=
    Tuple.sortedFun_lt_sortedFun_of_perm (σ := Equiv.refl (Fin n)) hlt
  simp only [lTypeTotalLoss_apply]
  exact Finset.sum_lt_sum
    (fun k _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hord k)) (hc k))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hord i₀) hi₀⟩

/-! ### Order Isomorphisms and Monotone Transformations -/

/-- Any strictly increasing function `g : ℝ → ℝ` on a domain `S ⊆ ℝ` induces an order isomorphism
`S ≃o g '' S`. -/
noncomputable def totalLossOrderIsoOn (g : ℝ → ℝ) (S : Set ℝ) (hg : StrictMonoOn g S) :
    S ≃o g '' S :=
  StrictMonoOn.orderIso g S hg

/-- Any globally strictly increasing function `g : ℝ → ℝ` induces an order isomorphism
`ℝ ≃o Set.range g`. -/
noncomputable def totalLossOrderIso (g : ℝ → ℝ) (hg : StrictMono g) :
    ℝ ≃o Set.range g :=
  StrictMono.orderIso g hg

/-- Iterating strictly increasing transformations preserves strict monotonicity on the domain. -/
theorem strictMonoOn_comp_strictMonoOn {g₁ g₂ : ℝ → ℝ} {S : Set ℝ}
    (hg₁ : StrictMonoOn g₁ S) (hg₂ : StrictMonoOn g₂ (g₁ '' S)) :
    StrictMonoOn (g₂ ∘ g₁) S :=
  hg₂.comp hg₁ (Set.mapsTo_image g₁ S)

/-- Composing a total loss function `f` with a strictly increasing transformation `g` on `S`
preserves strict rankings (`g (f ℓ₁) < g (f ℓ₂) ↔ f ℓ₁ < f ℓ₂`) whenever `f ℓ₁, f ℓ₂ ∈ S`. -/
theorem strictMonoOn_comp_lt_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : StrictMonoOn g S) {ℓ₁ ℓ₂ : Fin n → ℝ} (h₁ : f ℓ₁ ∈ S) (h₂ : f ℓ₂ ∈ S) :
    g (f ℓ₁) < g (f ℓ₂) ↔ f ℓ₁ < f ℓ₂ :=
  hg.lt_iff_lt h₁ h₂

/-- Post-composing an anonymous total loss function with any function `g : ℝ → ℝ` preserves
anonymity. -/
theorem IsAnonymousTotalLoss.comp {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsAnonymousTotalLoss f) (g : ℝ → ℝ) :
    IsAnonymousTotalLoss (g ∘ f) := by
  rw [isAnonymousTotalLoss_def] at hf ⊢
  intro ℓ σ
  simp only [Function.comp_apply, hf ℓ σ]

/-- Post-composing a strictly monotone total loss function on `D` (mapping into `S`) with a
strictly increasing function `g` on `S` preserves coordinatewise strict monotonicity on `D`. -/
theorem IsStrictMonoTotalLossOn.comp {n : ℕ} {D S : Set ℝ} {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : IsStrictMonoTotalLossOn D f)
    (hmap : ∀ ⦃ℓ : Fin n → ℝ⦄, (∀ j, ℓ j ∈ D) → f ℓ ∈ S)
    (hg : StrictMonoOn g S) :
    IsStrictMonoTotalLossOn D (g ∘ f) := by
  rw [isStrictMonoTotalLossOn_def] at hf ⊢
  intro ℓ ℓ' hℓ hℓ' hle hlt
  simp only [Function.comp_apply]
  exact hg (hmap hℓ) (hmap hℓ') (hf hℓ hℓ' hle hlt)

/-- Post-composing a globally strictly monotone total loss function with a globally strictly
increasing function `g : ℝ → ℝ` preserves coordinatewise strict monotonicity. -/
theorem IsStrictMonoTotalLoss.comp {n : ℕ} {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : IsStrictMonoTotalLoss f) (hg : StrictMono g) :
    IsStrictMonoTotalLoss (g ∘ f) := by
  rw [isStrictMonoTotalLoss_def] at hf ⊢
  intro ℓ ℓ' hle hlt
  simp only [Function.comp_apply]
  exact hg (hf hle hlt)

/-- Sharpness: non-strict monotonicity (`Monotone`) is insufficient for injectivity or an order
isomorphism, as witnessed by the constant zero function. -/
theorem monotone_not_injective_const_zero :
    Monotone (fun _ : ℝ ↦ (0 : ℝ)) ∧ ¬ Function.Injective (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun hinj ↦ ?_⟩
  have h := @hinj 0 1 rfl
  norm_num at h

/-! ### Admissibility and Non-Uniqueness Counterexamples -/

/-- Every strictly increasing transformation of `arithmeticTotalLoss` on `(0, ∞)` satisfies both
anonymity and coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem admissible_arithmeticTotalLoss_comp {n : ℕ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0)) :
    IsAnonymousTotalLoss (g ∘ arithmeticTotalLoss (n := n)) ∧
      IsStrictMonoTotalLossOn (Set.Ioi 0) (g ∘ arithmeticTotalLoss (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨(isAnonymousTotalLoss_arithmeticTotalLoss 0).comp g, ?_⟩
    rw [isStrictMonoTotalLossOn_def]
    intro ℓ _ _ _ _ ⟨i, _⟩
    exact Fin.elim0 i
  · refine ⟨(isAnonymousTotalLoss_arithmeticTotalLoss n).comp g, ?_⟩
    exact (isStrictMonoTotalLossOn_pos_arithmeticTotalLoss n).comp
      (fun _ hℓ ↦ arithmeticTotalLoss_pos hn hℓ) hg

/-- Every strictly increasing transformation of `multiplicativeTotalLoss` on `(0, ∞)` satisfies
both anonymity and coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem admissible_multiplicativeTotalLoss_comp {n : ℕ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0)) :
    IsAnonymousTotalLoss (g ∘ multiplicativeTotalLoss (n := n)) ∧
      IsStrictMonoTotalLossOn (Set.Ioi 0) (g ∘ multiplicativeTotalLoss (n := n)) :=
  ⟨(isAnonymousTotalLoss_multiplicativeTotalLoss n).comp g,
    (isStrictMonoTotalLossOn_pos_multiplicativeTotalLoss n).comp
      (fun _ hℓ ↦ multiplicativeTotalLoss_pos hℓ) hg⟩

/-- Every strictly increasing transformation of an `L_+`-type total loss on `(0, ∞)` satisfies
both anonymity and coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem admissible_lTypeTotalLoss_comp {n : ℕ} {c : Fin n → ℝ} (hc : IsLPlusCoeffs c)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ioi 0)) :
    IsAnonymousTotalLoss (g ∘ lTypeTotalLoss c) ∧
      IsStrictMonoTotalLossOn (Set.Ioi 0) (g ∘ lTypeTotalLoss c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨(isAnonymousTotalLoss_lTypeTotalLoss c).comp g, ?_⟩
    rw [isStrictMonoTotalLossOn_def]
    intro ℓ _ _ _ _ ⟨i, _⟩
    exact Fin.elim0 i
  · refine ⟨(isAnonymousTotalLoss_lTypeTotalLoss c).comp g, ?_⟩
    exact ((isStrictMonoTotalLoss_lTypeTotalLoss hc).on (Set.Ioi 0)).comp
      (fun _ hℓ ↦ lTypeTotalLoss_pos hn hc hℓ) hg

/-- The quadratic power-sum total loss `∑ i, (ℓ i) ^ 2`. -/
def powerSumTotalLoss {n : ℕ} (ℓ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ℓ i) ^ 2

theorem powerSumTotalLoss_def {n : ℕ} (ℓ : Fin n → ℝ) :
    powerSumTotalLoss ℓ = ∑ i : Fin n, (ℓ i) ^ 2 := by
  rfl

@[simp]
theorem powerSumTotalLoss_apply {n : ℕ} (ℓ : Fin n → ℝ) :
    powerSumTotalLoss ℓ = ∑ i : Fin n, (ℓ i) ^ 2 := by
  rfl

/-- `powerSumTotalLoss` satisfies anonymity on `Fin n → ℝ`. -/
theorem isAnonymousTotalLoss_powerSumTotalLoss (n : ℕ) :
    IsAnonymousTotalLoss (powerSumTotalLoss (n := n)) := by
  rw [isAnonymousTotalLoss_def]
  intro ℓ σ
  simp only [powerSumTotalLoss_apply]
  exact Equiv.sum_comp σ (fun i ↦ (ℓ i) ^ 2)

/-- `powerSumTotalLoss` satisfies coordinatewise strict monotonicity on `(0, ∞)`. -/
theorem isStrictMonoTotalLossOn_pos_powerSumTotalLoss (n : ℕ) :
    IsStrictMonoTotalLossOn (Set.Ioi 0) (powerSumTotalLoss (n := n)) := by
  rw [isStrictMonoTotalLossOn_def]
  intro ℓ ℓ' hℓ _ hle ⟨i₀, hlt⟩
  simp only [powerSumTotalLoss_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hpos : 0 < ℓ i := hℓ i
    nlinarith [hle i]
  · have hpos : 0 < ℓ i₀ := hℓ i₀
    nlinarith

private def twoPointTuple {n : ℕ} (i0 i1 : Fin n) (x0 x1 x2 : ℝ) : Fin n → ℝ :=
  fun i ↦ if i = i0 then x0 else if i = i1 then x1 else x2

@[simp]
private theorem twoPointTuple_left {n : ℕ} (i0 i1 : Fin n) (x0 x1 x2 : ℝ) :
    twoPointTuple i0 i1 x0 x1 x2 i0 = x0 := by
  simp [twoPointTuple]

@[simp]
private theorem twoPointTuple_right {n : ℕ} {i0 i1 : Fin n} (hne : i0 ≠ i1) (x0 x1 x2 : ℝ) :
    twoPointTuple i0 i1 x0 x1 x2 i1 = x1 := by
  simp [twoPointTuple, hne.symm]

@[simp]
private theorem twoPointTuple_of_ne {n : ℕ} {i0 i1 i : Fin n} (hi0 : i ≠ i0) (hi1 : i ≠ i1)
    (x0 x1 x2 : ℝ) :
    twoPointTuple i0 i1 x0 x1 x2 i = x2 := by
  simp [twoPointTuple, hi0, hi1]

private theorem twoPointTuple_monotone {n : ℕ} {i0 i1 : Fin n}
    (hi0 : (i0 : ℕ) = 0) (hi1 : (i1 : ℕ) = 1) {x0 x1 x2 : ℝ}
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) :
    Monotone (twoPointTuple i0 i1 x0 x1 x2) := by
  have hne : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h
    omega
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt_ab
  · exact le_rfl
  · have hab_lt : (a : ℕ) < (b : ℕ) := hlt_ab
    by_cases hb0 : b = i0
    · exfalso
      have : (b : ℕ) = 0 := (congrArg Fin.val hb0).trans hi0
      omega
    · by_cases hb1 : b = i1
      · have ha0 : a = i0 := Fin.ext (by
          have : (b : ℕ) = 1 := (congrArg Fin.val hb1).trans hi1
          omega)
        rw [ha0, hb1, twoPointTuple_left, twoPointTuple_right hne]
        exact h01
      · rw [twoPointTuple_of_ne hb0 hb1]
        dsimp only [twoPointTuple]
        split_ifs <;> linarith

private theorem two_point_sum_eq {n : ℕ} {i0 i1 : Fin n} (hne : i0 ≠ i1) (f g : Fin n → ℝ)
    (hrest : ∀ i : Fin n, i ≠ i0 → i ≠ i1 → f i = g i) :
    (∑ i : Fin n, f i) = ∑ i : Fin n, g i ↔ f i0 + f i1 = g i0 + g i1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i0),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
  have htail :
      (∑ x ∈ (Finset.univ.erase i0).erase i1, f x) =
        ∑ x ∈ (Finset.univ.erase i0).erase i1, g x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact hrest x hx0 hx1
  rw [htail]
  constructor <;> intro h <;> linarith

private theorem two_point_prod_eq {n : ℕ} {i0 i1 : Fin n} (hne : i0 ≠ i1) (f g : Fin n → ℝ)
    (hrest : ∀ i : Fin n, i ≠ i0 → i ≠ i1 → f i = g i)
    (h01 : f i0 * f i1 = g i0 * g i1) :
    (∏ i : Fin n, f i) = ∏ i : Fin n, g i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
  have htail :
      (∏ x ∈ (Finset.univ.erase i0).erase i1, f x) =
        ∏ x ∈ (Finset.univ.erase i0).erase i1, g x := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact hrest x hx0 hx1
  rw [htail, ← mul_assoc, ← mul_assoc, h01]

/-- Non-uniqueness for `arithmeticTotalLoss`: when `n ≥ 2`, `powerSumTotalLoss` satisfies both
anonymity and strict monotonicity on `(0, ∞)`, yet cannot be written as `g ∘ arithmeticTotalLoss`
for any `g : ℝ → ℝ`. -/
theorem powerSumTotalLoss_not_comp_arithmeticTotalLoss {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ g : ℝ → ℝ, ∀ ℓ : Fin n → ℝ, (∀ i, ℓ i ∈ Set.Ioi (0 : ℝ)) →
      powerSumTotalLoss ℓ = g (arithmeticTotalLoss ℓ) := by
  rintro ⟨g, hg⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let ℓ₁ := twoPointTuple i0 i1 2 2 2
  let ℓ₂ := twoPointTuple i0 i1 1 3 2
  have hsum : arithmeticTotalLoss ℓ₁ = arithmeticTotalLoss ℓ₂ := by
    simp only [arithmeticTotalLoss_apply]
    refine (two_point_sum_eq hne ℓ₁ ℓ₂ fun i hi0 hi1 ↦ ?_).mpr ?_
    · simp [ℓ₁, ℓ₂, hi0, hi1]
    · simp [ℓ₁, ℓ₂, hne]
      norm_num
  have hp1 := hg ℓ₁ fun i ↦ by
    change 0 < ℓ₁ i; dsimp only [ℓ₁, twoPointTuple]; split_ifs <;> norm_num
  have hp2 := hg ℓ₂ fun i ↦ by
    change 0 < ℓ₂ i; dsimp only [ℓ₂, twoPointTuple]; split_ifs <;> norm_num
  rw [hsum] at hp1
  have hp_eq : powerSumTotalLoss ℓ₁ = powerSumTotalLoss ℓ₂ := hp1.trans hp2.symm
  simp only [powerSumTotalLoss_apply] at hp_eq
  have h01 := (two_point_sum_eq hne (fun i ↦ (ℓ₁ i) ^ 2) (fun i ↦ (ℓ₂ i) ^ 2)
    fun i hi0 hi1 ↦ by simp [ℓ₁, ℓ₂, hi0, hi1]).mp hp_eq
  simp [ℓ₁, ℓ₂, hne] at h01
  norm_num at h01

/-- Non-uniqueness for `multiplicativeTotalLoss`: when `n ≥ 2`, `powerSumTotalLoss` cannot be
written as `g ∘ multiplicativeTotalLoss` on `(0, ∞)` for any `g : ℝ → ℝ`. -/
theorem powerSumTotalLoss_not_comp_multiplicativeTotalLoss {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ g : ℝ → ℝ, ∀ ℓ : Fin n → ℝ, (∀ i, ℓ i ∈ Set.Ioi (0 : ℝ)) →
      powerSumTotalLoss ℓ = g (multiplicativeTotalLoss ℓ) := by
  rintro ⟨g, hg⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let ℓ₁ := twoPointTuple i0 i1 2 2 2
  let ℓ₂ := twoPointTuple i0 i1 1 4 2
  have hprod : multiplicativeTotalLoss ℓ₁ = multiplicativeTotalLoss ℓ₂ := by
    simp only [multiplicativeTotalLoss_apply]
    refine two_point_prod_eq hne ℓ₁ ℓ₂ (fun i hi0 hi1 ↦ by simp [ℓ₁, ℓ₂, hi0, hi1]) ?_
    simp [ℓ₁, ℓ₂, hne]
    norm_num
  have hp1 := hg ℓ₁ fun i ↦ by
    change 0 < ℓ₁ i; dsimp only [ℓ₁, twoPointTuple]; split_ifs <;> norm_num
  have hp2 := hg ℓ₂ fun i ↦ by
    change 0 < ℓ₂ i; dsimp only [ℓ₂, twoPointTuple]; split_ifs <;> norm_num
  rw [hprod] at hp1
  have hp_eq : powerSumTotalLoss ℓ₁ = powerSumTotalLoss ℓ₂ := hp1.trans hp2.symm
  simp only [powerSumTotalLoss_apply] at hp_eq
  have h01 := (two_point_sum_eq hne (fun i ↦ (ℓ₁ i) ^ 2) (fun i ↦ (ℓ₂ i) ^ 2)
    fun i hi0 hi1 ↦ by simp [ℓ₁, ℓ₂, hi0, hi1]).mp hp_eq
  simp [ℓ₁, ℓ₂, hne] at h01
  norm_num at h01

/-- Non-uniqueness for `lTypeTotalLoss`: when `n ≥ 2`, for every coefficient vector `c : Fin n → ℝ`
and every `g : ℝ → ℝ`, `powerSumTotalLoss` disagrees with `g ∘ lTypeTotalLoss c` on `(0, ∞)`. -/
theorem powerSumTotalLoss_not_comp_lTypeTotalLoss {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℝ) :
    ¬ ∃ g : ℝ → ℝ, ∀ ℓ : Fin n → ℝ, (∀ i, ℓ i ∈ Set.Ioi (0 : ℝ)) →
      powerSumTotalLoss ℓ = g (lTypeTotalLoss c ℓ) := by
  rintro ⟨g, hg⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let c0 : ℝ := c i0
  let c1 : ℝ := c i1
  let u0 : ℝ := if 0 ≤ c0 + c1 then -c1 else c1
  let u1 : ℝ := if 0 ≤ c0 + c1 then c0 else -c0
  have hu_le : u0 ≤ u1 := by dsimp only [u0, u1]; split_ifs <;> linarith
  have hu_lin : c0 * u0 + c1 * u1 = 0 := by dsimp only [u0, u1]; split_ifs <;> ring
  have hu_sq : u0 ^ 2 + u1 ^ 2 = c0 ^ 2 + c1 ^ 2 := by dsimp only [u0, u1]; split_ifs <;> ring
  have hu0_abs : |u0| ≤ |c0| + |c1| := by
    dsimp only [u0]
    split_ifs
    · rw [abs_neg]; linarith [abs_nonneg c0, abs_nonneg c1]
    · linarith [abs_nonneg c0, abs_nonneg c1]
  have hu1_abs : |u1| ≤ |c0| + |c1| := by
    dsimp only [u1]
    split_ifs
    · linarith [abs_nonneg c0, abs_nonneg c1]
    · rw [abs_neg]; linarith [abs_nonneg c0, abs_nonneg c1]
  let B0 : ℝ := 2 * (|c0| + |c1| + 2)
  have hquad_pair : ∀ B : ℝ, |c0| + |c1| + 1 ≤ B →
      4 * B * (u0 + u1) + (u0 ^ 2 + u1 ^ 2) = 0 := by
    intro B hB
    let ℓ₁ := twoPointTuple i0 i1 (2 * B) (2 * B) (4 * B)
    let ℓ₂ := twoPointTuple i0 i1 (2 * B + u0) (2 * B + u1) (4 * B)
    have hB_pos : 0 < B := by linarith [abs_nonneg c0, abs_nonneg c1]
    have hu1_le : u1 ≤ |c0| + |c1| := le_trans (le_abs_self u1) hu1_abs
    have hmono1 : Monotone ℓ₁ := twoPointTuple_monotone rfl rfl le_rfl (by linarith)
    have hmono2 : Monotone ℓ₂ := twoPointTuple_monotone rfl rfl (by linarith) (by linarith)
    have hl_eq : lTypeTotalLoss c ℓ₁ = lTypeTotalLoss c ℓ₂ := by
      rw [lTypeTotalLoss_apply, lTypeTotalLoss_apply,
        Tuple.sortedFun_eq_self_of_monotone hmono1,
        Tuple.sortedFun_eq_self_of_monotone hmono2]
      refine (two_point_sum_eq hne (fun k ↦ c k * ℓ₁ k) (fun k ↦ c k * ℓ₂ k)
        fun k hk0 hk1 ↦ by simp [ℓ₁, ℓ₂, hk0, hk1]).mpr ?_
      simp only [ℓ₁, ℓ₂, twoPointTuple_left, twoPointTuple_right hne]
      have hc0_eq : c i0 = c0 := rfl
      have hc1_eq : c i1 = c1 := rfl
      rw [hc0_eq, hc1_eq]
      linarith
    have hpos1 : ∀ i : Fin n, ℓ₁ i ∈ Set.Ioi (0 : ℝ) := by
      intro i; change 0 < ℓ₁ i; dsimp only [ℓ₁, twoPointTuple]; split_ifs <;> linarith
    have hpos2 : ∀ i : Fin n, ℓ₂ i ∈ Set.Ioi (0 : ℝ) := by
      intro i
      have h0 : -(|c0| + |c1|) ≤ u0 := neg_le_of_abs_le hu0_abs
      have h1 : -(|c0| + |c1|) ≤ u1 := neg_le_of_abs_le hu1_abs
      change 0 < ℓ₂ i; dsimp only [ℓ₂, twoPointTuple]; split_ifs <;> linarith
    have hp1 := hg ℓ₁ hpos1
    have hp2 := hg ℓ₂ hpos2
    rw [hl_eq] at hp1
    have hp_eq : powerSumTotalLoss ℓ₁ = powerSumTotalLoss ℓ₂ := hp1.trans hp2.symm
    simp only [powerSumTotalLoss_apply] at hp_eq
    have h01 := (two_point_sum_eq hne (fun i ↦ (ℓ₁ i) ^ 2) (fun i ↦ (ℓ₂ i) ^ 2)
      fun i hi0 hi1 ↦ by simp [ℓ₁, ℓ₂, hi0, hi1]).mp hp_eq
    simp only [ℓ₁, ℓ₂, twoPointTuple_left, twoPointTuple_right hne] at h01
    linarith
  have hq1 := hquad_pair B0 (by dsimp only [B0]; linarith [abs_nonneg c0, abs_nonneg c1])
  have hq2 := hquad_pair (B0 + 1) (by dsimp only [B0]; linarith [abs_nonneg c0, abs_nonneg c1])
  have hu_sum0 : u0 + u1 = 0 := by linarith
  rw [hu_sum0, mul_zero, zero_add, hu_sq] at hq1
  have hc0z : c0 = 0 := by nlinarith
  have hc1z : c1 = 0 := by nlinarith
  let ℓa := twoPointTuple i0 i1 1 3 4
  let ℓb := twoPointTuple i0 i1 2 2 4
  have hmono_a : Monotone ℓa := twoPointTuple_monotone rfl rfl (by norm_num) (by norm_num)
  have hmono_b : Monotone ℓb := twoPointTuple_monotone rfl rfl (by norm_num) (by norm_num)
  have hl_ab : lTypeTotalLoss c ℓa = lTypeTotalLoss c ℓb := by
    rw [lTypeTotalLoss_apply, lTypeTotalLoss_apply,
      Tuple.sortedFun_eq_self_of_monotone hmono_a,
      Tuple.sortedFun_eq_self_of_monotone hmono_b]
    refine (two_point_sum_eq hne (fun k ↦ c k * ℓa k) (fun k ↦ c k * ℓb k)
      fun k hk0 hk1 ↦ by simp [ℓa, ℓb, hk0, hk1]).mpr ?_
    have hc_i0 : c i0 = 0 := hc0z
    have hc_i1 : c i1 = 0 := hc1z
    simp [hc_i0, hc_i1]
  have hpa := hg ℓa fun i ↦ by
    change 0 < ℓa i; dsimp only [ℓa, twoPointTuple]; split_ifs <;> norm_num
  have hpb := hg ℓb fun i ↦ by
    change 0 < ℓb i; dsimp only [ℓb, twoPointTuple]; split_ifs <;> norm_num
  rw [hl_ab] at hpa
  have hp_ab : powerSumTotalLoss ℓa = powerSumTotalLoss ℓb := hpa.trans hpb.symm
  simp only [powerSumTotalLoss_apply] at hp_ab
  have h01 := (two_point_sum_eq hne (fun i ↦ (ℓa i) ^ 2) (fun i ↦ (ℓb i) ^ 2)
    fun i hi0 hi1 ↦ by simp [ℓa, ℓb, hi0, hi1]).mp hp_ab
  simp [ℓa, ℓb, hne] at h01
  norm_num at h01

/-- The index-weighted linear total loss `∑ i, ((i : ℝ) + 1) * ℓ i`. -/
def weightedSumTotalLoss {n : ℕ} (ℓ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ((i : ℝ) + 1) * ℓ i

theorem weightedSumTotalLoss_def {n : ℕ} (ℓ : Fin n → ℝ) :
    weightedSumTotalLoss ℓ = ∑ i : Fin n, ((i : ℝ) + 1) * ℓ i := by
  rfl

@[simp]
theorem weightedSumTotalLoss_apply {n : ℕ} (ℓ : Fin n → ℝ) :
    weightedSumTotalLoss ℓ = ∑ i : Fin n, ((i : ℝ) + 1) * ℓ i := by
  rfl

/-- `weightedSumTotalLoss` satisfies coordinatewise strict monotonicity on all of `ℝ` (and hence
on `(0, ∞)`). -/
theorem isStrictMonoTotalLoss_weightedSumTotalLoss (n : ℕ) :
    IsStrictMonoTotalLoss (weightedSumTotalLoss (n := n)) := by
  rw [isStrictMonoTotalLoss_def]
  intro ℓ ℓ' hle ⟨i₀, hlt⟩
  simp only [weightedSumTotalLoss_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hle i) (by positivity)
  · exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- Non-uniqueness under coordinatewise strict monotonicity alone: when `n ≥ 2`,
`weightedSumTotalLoss` satisfies `IsStrictMonoTotalLoss` but fails anonymity. -/
theorem weightedSumTotalLoss_not_anonymous {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAnonymousTotalLoss (weightedSumTotalLoss (n := n)) := by
  rw [isAnonymousTotalLoss_def]
  intro hanon
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let ℓ := twoPointTuple i0 i1 1 0 0
  have heq := hanon ℓ (Equiv.swap i0 i1)
  simp only [weightedSumTotalLoss_apply, Function.comp_apply] at heq
  have h01 := (two_point_sum_eq hne (fun x ↦ ((x : ℝ) + 1) * ℓ (Equiv.swap i0 i1 x))
    (fun x ↦ ((x : ℝ) + 1) * ℓ x)
    fun x hx0 hx1 ↦ by rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]).mp heq
  simp [ℓ, i0, i1, Equiv.swap_apply_left, Equiv.swap_apply_right, hne] at h01

end Papers.arxiv_2507_15136
