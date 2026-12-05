module

/- Source paper attribution (adapted work):
Title: Counting records in a random, non-uniform, permutation
Authors: Boris Pittel
Source: arXiv:2501.06905 (v1), https://arxiv.org/abs/2501.06905
Copyright: Copyright (c) 2025 Boris Pittel
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_06905.ErrataIdentities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancies, Counterexamples, and Repaired Bounds (`arXiv:2501.06905v1`)

Explicit counterexamples and repaired statements for four discrepancies in `arXiv:2501.06905v1`
(`main.tex`, Section 2):

1. **Endpoint equality in the marked-record upper bound (`\label{thm2}`, lines 312–317)**:
   at $p = 0$ and $p = 1$, every permutation $\bar X$ achieves the upper bound
   $\sum_{j=1}^n (1 - (1 - p)^j)/j$ (proved for arbitrary $n, \bar X$, with a concrete $n = 2$
   non-identity witness), whereas the iff $\bar X = (1, \dots, n)$ holds for $0 < p < 1$ (proved
   for all $n$ as `Papers.arxiv_2501_06905.expectedMarkedRecords_eq_sum_iff` in
   `Papers.arxiv_2501_06905.MarkedUpper`).
2. **Unmarked-record probability formulas (`\eqref{new1}`, `\eqref{0.86new}`, `\eqref{0.69new}`,
   lines 120–208)**: the derivation replaces the random number $r = m_{1,1} + n_{1,2}$ of marked
   positions left of $k$ by $k - 1$. At $n = 4$, $\bar X = \mathrm{id}$, 0-based $k = 1$ (1-based
   position $2$), $p = 1/2$, the true probability is $19/48$, whereas `\eqref{new1}` and
   `\eqref{0.86new}` give $7/48$ and `\eqref{0.69new}` gives $11/48 < 19/48$. (The repaired
   exact formula `probReal_unmarkedRecordEvent_eq` is proved in `ErrataIdentities`.)
3. **Marked-value-at-position probability (`\eqref{new2}`, lines 337–381)**: the same replacement
   of $r$ by $k - 1$ (plus omitting the $\bar x_k \ne \ell$ marking constraint) causes
   `\eqref{new2}` to fail both as an equality and as an upper bound. At $n = 2$, $\bar X =
   \mathrm{id}$, 0-based $\ell = 1, k = 1$ (1-based $\ell = 2, k = 2$), $p = 1/2$, the true
   probability is $3/8$ while `\eqref{new2}` gives $1/8 < 3/8$. (The repaired exact formula
   `probReal_markedValueRecordAtEvent_eq` is proved in `ErrataIdentities`.)
4. **Log-integrand Taylor bound and Beta integral ($H(\eta)$ and Beta bound, lines 244–267)**:
   line 244 has a sign typo in $H(\eta)$ and line 256 drops a factor of $\tilde\eta^{-1}$,
   causing the quadratic bound on line 259 to fail even with $c = p^{-1/2}$ (counterexample at
   $n = 512$, 1-based $k = 27$, $\bar\eta = 26/511$, $\eta = 1/2$, $p = 3/4$). We prove the
   direct Beta integral upper bound $\int_0^p \eta^{k-1}(1 - \eta)^{n-k}\,d\eta \le
   (n \binom{n-1}{k-1})^{-1}$ for all $1 \le k \le n$ and $p \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2501_06905.expectedMarkedRecords_zero`,
  `Papers.arxiv_2501_06905.expectedMarkedRecords_one`,
  `Papers.arxiv_2501_06905.erratum1_thm2_endpoint_counterexample`.
- `Papers.arxiv_2501_06905.pittelNew1RHS`, `Papers.arxiv_2501_06905.pittel086RHS`,
  `Papers.arxiv_2501_06905.pittel069Bound`,
  `Papers.arxiv_2501_06905.probReal_unmarkedRecordEvent_fin4_id_one_half`,
  `Papers.arxiv_2501_06905.pittelNew1RHS_fin4_id_one_half`,
  `Papers.arxiv_2501_06905.pittel086RHS_fin4_id_one_half`,
  `Papers.arxiv_2501_06905.pittel069Bound_fin4_id_one_half`,
  `Papers.arxiv_2501_06905.erratum2_new1_086_069_counterexample`.
- `Papers.arxiv_2501_06905.pittelNew2RHS`,
  `Papers.arxiv_2501_06905.probReal_markedValueRecordAtEvent_fin2_id_one_half`,
  `Papers.arxiv_2501_06905.pittelNew2RHS_fin2_id_one_half`,
  `Papers.arxiv_2501_06905.erratum3_new2_counterexample`.
- `Papers.arxiv_2501_06905.pittelHTypo`, `Papers.arxiv_2501_06905.pittelHTrue`,
  `Papers.arxiv_2501_06905.erratum4_H_sign_typo`,
  `Papers.arxiv_2501_06905.erratum4_H_taylor_counterexample`,
  `Papers.arxiv_2501_06905.beta_integral_unit`,
  `Papers.arxiv_2501_06905.beta_integral_le_inv_mul_choose`.

## Source correspondence

- `main.tex` (`arXiv:2501.06905v1`):
  lines 120–208 (`\eqref{new1}`, `\eqref{0.86new}`, `\eqref{0.69new}`),
  lines 244–267 ($H(\eta)$ and Beta bound),
  lines 312–317,
  lines 337–381 (`\eqref{new2}`).
-/

@[expose] public section

namespace Papers.arxiv_2501_06905

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

section Erratum1

/-- At $p = 0$, no elements are marked so $\mathbb{E}[\lambda_m(X)] = 0$, matching the upper bound
$\sum_{j=1}^n (1 - (1 - 0)^j) / j$ for every `n` and every permutation `xbar`. -/
theorem expectedMarkedRecords_zero {n : ℕ} (xbar : Equiv.Perm (Fin n)) :
    expectedMarkedRecords xbar (0 : unitInterval) =
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (0 : ℝ)) ^ j) / (j : ℝ) := by
  have hrhs : ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (0 : ℝ)) ^ j) / (j : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  rw [hrhs, expectedMarkedRecords_eq_sum_values]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  rw [probReal_markedValueRecordEvent_eq_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [probReal_markedPermMeasure_eq_sum_uniformMeasure]
  refine Finset.sum_eq_zero fun M _ ↦ ?_
  by_cases hM : M = ∅
  · subst hM
    have hset : {τ : Equiv.Perm {i : Fin n // i ∈ (∅ : Finset (Fin n))} |
        (⟨∅, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} = ∅ := by
      ext τ
      simp [mem_markedValueRecordAtEvent_iff]
    rw [hset, measureReal_empty, mul_zero]
  · have hpos : 0 < #M := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
    simp [zero_pow hpos.ne']

private lemma uniformMeasure_real_isLTRMax {n : ℕ} (k : Fin n) :
    (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real {σ : Equiv.Perm (Fin n) | IsLTRMax σ k} =
      1 / ((k : ℕ) + 1 : ℝ) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [Equiv.Perm.uniformMeasure_real_setOf]
  let S : Finset (Fin n) := Finset.Iic k
  have hS_card : #S = (k : ℕ) + 1 := by
    have heq : S = Finset.Iio k ∪ {k} := by
      ext j
      simp only [S, Finset.mem_Iic, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton]
      exact le_iff_lt_or_eq
    rw [heq, Finset.card_union_of_disjoint (by simp), Fin.card_Iio, Finset.card_singleton]
  have hswap_card (j : Fin n) (_hj : j ∈ S) :
      #{σ : Equiv.Perm (Fin n) | IsLTRMax (σ * Equiv.swap k j) k} =
        #{σ : Equiv.Perm (Fin n) | IsLTRMax σ k} := by
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap k j) (fun _ hσ ↦ by simpa using hσ)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun σ hσ ↦ ?_)
    refine ⟨σ * Equiv.swap k j, by
      simpa [mul_assoc, Equiv.swap_mul_self] using hσ,
      by simp [mul_assoc]⟩
  have huniq (σ : Equiv.Perm (Fin n)) :
      #(S.filter (fun j ↦ IsLTRMax (σ * Equiv.swap k j) k)) = 1 := by
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S σ ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    have hfilt : S.filter (fun j ↦ IsLTRMax (σ * Equiv.swap k j) k) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hjS, hjmax⟩ ↦ ?_, fun h ↦ h ▸ ⟨hj₀, ?_⟩⟩
      · by_contra hne
        have hlt : σ j < σ j₀ := lt_of_le_of_ne (hmax j hjS) (fun h ↦ hne (σ.injective h))
        let a : Fin n := Equiv.swap k j j₀
        have hak : a < k := by
          have ha_le : a ≤ k := by
            dsimp [a, Equiv.swap_apply_def]
            split_ifs
            · exact Finset.mem_Iic.mp hjS
            · exact le_rfl
            · exact Finset.mem_Iic.mp hj₀
          refine lt_of_le_of_ne ha_le fun heq ↦ ?_
          have hjk : j₀ = j := (Equiv.swap k j).injective (by simpa [a] using heq)
          exact hne hjk.symm
        have hlt2 := (isLTRMax_iff _ _).mp hjmax a hak
        have h1 : (σ * Equiv.swap k j) a = σ j₀ := by simp [a, Equiv.Perm.mul_apply]
        have h2 : (σ * Equiv.swap k j) k = σ j := by simp [Equiv.Perm.mul_apply]
        rw [h1, h2] at hlt2
        exact lt_asymm hlt hlt2
      · rw [isLTRMax_iff]
        intro a hak
        have haS : Equiv.swap k j₀ a ∈ S := by
          simp only [S, Finset.mem_Iic, Equiv.swap_apply_def]
          split_ifs
          · exact Finset.mem_Iic.mp hj₀
          · exact le_rfl
          · exact hak.le
        have hne : Equiv.swap k j₀ a ≠ j₀ := by
          intro h
          have h' : a = k := (Equiv.swap k j₀).injective (by simpa using h)
          exact hak.ne h'
        have hlt : σ (Equiv.swap k j₀ a) < σ j₀ :=
          lt_of_le_of_ne (hmax _ haS) (fun h ↦ hne (σ.injective h))
        simpa [Equiv.Perm.mul_apply] using hlt
    rw [hfilt, Finset.card_singleton]
  have hdouble :
      ((k : ℕ) + 1) * #{σ : Equiv.Perm (Fin n) | IsLTRMax σ k} =
        Fintype.card (Equiv.Perm (Fin n)) := by
    calc
      ((k : ℕ) + 1) * #{σ : Equiv.Perm (Fin n) | IsLTRMax σ k} =
          ∑ j ∈ S, #{σ : Equiv.Perm (Fin n) | IsLTRMax (σ * Equiv.swap k j) k} := by
        rw [Finset.sum_congr rfl hswap_card, Finset.sum_const, hS_card, smul_eq_mul]
      _ = ∑ j ∈ S, ∑ σ : Equiv.Perm (Fin n),
            if IsLTRMax (σ * Equiv.swap k j) k then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_filter]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ S,
            if IsLTRMax (σ * Equiv.swap k j) k then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin n), 1 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Finset.card_filter, huniq σ]
      _ = Fintype.card (Equiv.Perm (Fin n)) := by simp
  have hdoubleR :
      (((k : ℕ) + 1 : ℕ) : ℝ) * (#{σ : Equiv.Perm (Fin n) | IsLTRMax σ k} : ℝ) =
        ((Fintype.card (Fin n)).factorial : ℝ) := by
    exact_mod_cast (hdouble.trans (Fintype.card_perm))
  have hk_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((Fintype.card (Fin n)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Fintype.card_fin] at hdoubleR ⊢
  push_cast at hdoubleR
  field_simp [hk_pos.ne', hfac_pos.ne']
  linarith

/-- At $p = 1$, every element is marked and permuted uniformly at random, so
$\mathbb{E}[\lambda_m(X)] = H_n = \sum_{j=1}^n (1 - (1 - 1)^j)/j$ for every `n` and every
permutation `xbar`. -/
theorem expectedMarkedRecords_one {n : ℕ} (xbar : Equiv.Perm (Fin n)) :
    expectedMarkedRecords xbar (1 : unitInterval) =
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (1 : ℝ)) ^ j) / (j : ℝ) := by
  classical
  have hrhs : ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (1 : ℝ)) ^ j) / (j : ℝ) =
      ∑ k : Fin n, 1 / ((k : ℕ) + 1 : ℝ) := by
    have hcongr : ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (1 : ℝ)) ^ j) / (j : ℝ) =
        ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := by
        have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        omega
      simp [zero_pow hj0]
    rw [hcongr]
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.isLt⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by
        have h1 := (Finset.mem_Icc.mp hj).1
        have h2 := (Finset.mem_Icc.mp hj).2
        omega⟩, Finset.mem_univ _, by
        have h1 := (Finset.mem_Icc.mp hj).1
        change j - 1 + 1 = j
        omega⟩)
      (fun k _ ↦ by simp)
  rw [hrhs, expectedMarkedRecords_eq_sum_values]
  simp_rw [probReal_markedValueRecordEvent_eq_sum, probReal_markedPermMeasure_eq_sum_uniformMeasure]
  have hfilter (ℓ k : Fin n) :
      (∑ M : Finset (Fin n), ((1 : unitInterval) : ℝ) ^ #M *
          (1 - ((1 : unitInterval) : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k}) =
        (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ Finset.univ} ⊤).real
          {τ : Equiv.Perm {i : Fin n // i ∈ Finset.univ} |
            (⟨Finset.univ, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} := by
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro M _ hne
      have hlt : #M < n := by
        have hss : M ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
        simpa [Fintype.card_fin] using Finset.card_lt_card hss
      have hsub : n - #M ≠ 0 := by omega
      simp [zero_pow hsub]
    · intro h
      exact absurd (Finset.mem_univ Finset.univ) h
  simp_rw [hfilter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let e : Equiv.Perm {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} ≃ Equiv.Perm (Fin n) :=
    (Equiv.permCongr (Equiv.subtypeUnivEquiv (fun i ↦ Finset.mem_univ i))).trans
      (Equiv.mulLeft xbar)
  have he_apply (τ : Equiv.Perm {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))}) :
      e τ = markedPermApply xbar ⟨Finset.univ, τ⟩ := by
    ext j
    have heq : Equiv.Perm.ofSubtype τ j = (τ ⟨j, Finset.mem_univ j⟩).1 :=
      Equiv.Perm.ofSubtype_apply_of_mem τ (Finset.mem_univ j)
    rw [markedPermApply_def, Equiv.Perm.mul_apply, heq]
    rfl
  let _ : MeasurableSpace (Equiv.Perm {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))}) := ⊤
  let _ : MeasurableSingletonClass
      (Equiv.Perm {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))}) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hsum_ℓ :
      (∑ ℓ : Fin n, (@Equiv.Perm.uniformMeasure
          {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} ⊤).real
          {τ | (⟨Finset.univ, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k}) =
        (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real
          {σ : Equiv.Perm (Fin n) | IsLTRMax σ k} := by
    have hcard_each (ℓ : Fin n) :
        #{τ : Equiv.Perm {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} |
            (⟨Finset.univ, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} =
          #{σ : Equiv.Perm (Fin n) | σ k = ℓ ∧ IsLTRMax σ k} := by
      refine Finset.card_bij (fun τ _ ↦ e τ) (fun τ hτ ↦ ?_)
        (fun τ₁ _ τ₂ _ h ↦ e.injective h) (fun σ hσ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_markedValueRecordAtEvent_iff] at hτ ⊢
        rw [he_apply]
        exact hτ
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨e.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply σ⟩
        rw [mem_markedValueRecordAtEvent_iff, ← he_apply, e.apply_symm_apply]
        exact ⟨Finset.mem_univ k, hσ.1, hσ.2⟩
    simp_rw [Equiv.Perm.uniformMeasure_real_setOf, hcard_each, Fintype.card_coe, Finset.card_univ,
      Fintype.card_fin]
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    have hpart :
        ∑ ℓ : Fin n, #{σ : Equiv.Perm (Fin n) | σ k = ℓ ∧ IsLTRMax σ k} =
          #{σ : Equiv.Perm (Fin n) | IsLTRMax σ k} := by
      have hσ (σ : Equiv.Perm (Fin n)) :
          (∑ ℓ : Fin n, if σ k = ℓ ∧ IsLTRMax σ k then (1 : ℕ) else 0) =
            if IsLTRMax σ k then 1 else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single (σ k)]
          · split_ifs with h'
            · rfl
            · exact absurd ⟨rfl, h⟩ h'
          · intro ℓ _ hne
            split_ifs with h'
            · exact absurd h'.1.symm hne
            · rfl
          · intro hmem
            exact absurd (Finset.mem_univ (σ k)) hmem
        · refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          split_ifs with h'
          · exact absurd h'.2 h
          · rfl
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ ↦ hσ σ
    exact hpart
  rw [hsum_ℓ, uniformMeasure_real_isLTRMax k]

/-- Endpoint equality characterization witness: the equality
$\mathbb{E}[\lambda_m(X(\bar X))] = \sum_{j=1}^n (1 - (1 - p)^j) / j$ holds at both endpoints
$p = 0$ and $p = 1$ for a non-identity permutation, witnessed by $\bar X = (2, 1)$ for $n = 2$. -/
theorem erratum1_thm2_endpoint_counterexample :
    ∃ xbar : Equiv.Perm (Fin 2), xbar ≠ 1 ∧
      expectedMarkedRecords xbar (0 : unitInterval) =
        ∑ j ∈ Finset.Icc (1 : ℕ) 2, (1 - (1 - (0 : ℝ)) ^ j) / (j : ℝ) ∧
      expectedMarkedRecords xbar (1 : unitInterval) =
        ∑ j ∈ Finset.Icc (1 : ℕ) 2, (1 - (1 - (1 : ℝ)) ^ j) / (j : ℝ) := by
  refine ⟨Equiv.swap (0 : Fin 2) 1, ?_, expectedMarkedRecords_zero _, expectedMarkedRecords_one _⟩
  intro h
  have h0 : Equiv.swap (0 : Fin 2) 1 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
  simp at h0

end Erratum1

section Erratum2

/-- Candidate unmarked-record discrete sum using fixed left marked count `k` in 0-based `Fin n`
indexing. -/
noncomputable def pittelNew1RHS (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) : ℝ :=
  let n₁₂ : ℕ := #(quadN₁₂ xbar k (xbar k))
  ∑ m ∈ Finset.Ico (n₁₂ + (k : ℕ)) n,
    ((m.choose (k : ℕ) : ℝ)⁻¹ * ((xbar k : ℕ).choose (k : ℕ) : ℝ) *
      ((n - n₁₂ - (k : ℕ) - 1).choose (m - (n₁₂ + (k : ℕ))) : ℝ)) *
      (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m)

/-- Definitional unfolding of `Papers.arxiv_2501_06905.pittelNew1RHS`. -/
theorem pittelNew1RHS_def (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) :
    pittelNew1RHS n xbar k p =
      let n₁₂ : ℕ := #(quadN₁₂ xbar k (xbar k))
      ∑ m ∈ Finset.Ico (n₁₂ + (k : ℕ)) n,
        ((m.choose (k : ℕ) : ℝ)⁻¹ * ((xbar k : ℕ).choose (k : ℕ) : ℝ) *
          ((n - n₁₂ - (k : ℕ) - 1).choose (m - (n₁₂ + (k : ℕ))) : ℝ)) *
          (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) :=
  rfl

/-- Integral transform of `pittelNew1RHS` on `[0, 1]` in 0-based `Fin n` indexing. -/
noncomputable def pittel086RHS (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) : ℝ :=
  let n₁₂ : ℕ := #(quadN₁₂ xbar k (xbar k))
  ((xbar k : ℕ).choose (k : ℕ) : ℝ) * (p : ℝ) ^ (n₁₂ + (k : ℕ)) * (1 - (p : ℝ)) *
    ∫ ξ in (0 : ℝ)..1,
      ξ ^ (k : ℕ) * (1 - ξ) ^ n₁₂ * (1 - (p : ℝ) * ξ) ^ (n - (n₁₂ + (k : ℕ) + 2)) *
        (((n₁₂ + (k : ℕ) + 1 : ℕ) : ℝ) * (1 - (p : ℝ) * ξ) +
          ((n - (n₁₂ + (k : ℕ) + 1) : ℕ) : ℝ) * (p : ℝ) * (1 - ξ))

/-- Definitional unfolding of `Papers.arxiv_2501_06905.pittel086RHS`. -/
theorem pittel086RHS_def (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) :
    pittel086RHS n xbar k p =
      let n₁₂ : ℕ := #(quadN₁₂ xbar k (xbar k))
      ((xbar k : ℕ).choose (k : ℕ) : ℝ) * (p : ℝ) ^ (n₁₂ + (k : ℕ)) * (1 - (p : ℝ)) *
        ∫ ξ in (0 : ℝ)..1,
          ξ ^ (k : ℕ) * (1 - ξ) ^ n₁₂ * (1 - (p : ℝ) * ξ) ^ (n - (n₁₂ + (k : ℕ) + 2)) *
            (((n₁₂ + (k : ℕ) + 1 : ℕ) : ℝ) * (1 - (p : ℝ) * ξ) +
              ((n - (n₁₂ + (k : ℕ) + 1) : ℕ) : ℝ) * (p : ℝ) * (1 - ξ)) :=
  rfl

/-- Candidate Beta-integral upper bound associated with `pittel086RHS` in 0-based `Fin n`
indexing. -/
noncomputable def pittel069Bound (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) : ℝ :=
  (n : ℝ) * ((xbar k : ℕ).choose (k : ℕ) : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) *
    ∫ η in (0 : ℝ)..(p : ℝ), η ^ (k : ℕ) * (1 - η) ^ (n - ((k : ℕ) + 1))

/-- Definitional unfolding of `Papers.arxiv_2501_06905.pittel069Bound`. -/
theorem pittel069Bound_def (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) :
    pittel069Bound n xbar k p =
      (n : ℝ) * ((xbar k : ℕ).choose (k : ℕ) : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) *
        ∫ η in (0 : ℝ)..(p : ℝ), η ^ (k : ℕ) * (1 - η) ^ (n - ((k : ℕ) + 1)) :=
  rfl

/-- True probability $\mathbb{P}(A_k)$ at $n = 4$, $\bar X = \mathrm{id}$, 0-based $k = 1$
(1-based position $2$), $p = 1/2$ equals $19 / 48$. -/
theorem probReal_unmarkedRecordEvent_fin4_id_one_half :
    (markedPermMeasure 4 (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval)).real
        (unmarkedRecordEvent (1 : Equiv.Perm (Fin 4)) 1) = 19 / 48 := by
  rw [probReal_unmarkedRecordEvent_eq]
  have h11 : quadN₁₁ (1 : Equiv.Perm (Fin 4)) 1 1 = {0} := by
    ext a
    rw [mem_quadN₁₁_iff]
    fin_cases a <;> simp
  have h12 : quadN₁₂ (1 : Equiv.Perm (Fin 4)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₁₂_iff]
    fin_cases a <;> simp
  have h21 : quadN₂₁ (1 : Equiv.Perm (Fin 4)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₂₁_iff]
    fin_cases a <;> simp
  have h22 : quadN₂₂ (1 : Equiv.Perm (Fin 4)) 1 1 = {2, 3} := by
    ext a
    rw [mem_quadN₂₂_iff]
    fin_cases a <;> simp
  dsimp only
  simp only [Equiv.Perm.one_apply]
  rw [h11, h12, h21, h22]
  simp only [Finset.card_singleton, Finset.card_empty,
    Finset.card_pair (by decide : (2 : Fin 4) ≠ 3), Nat.reduceAdd]
  simp [Finset.sum_range_succ, Nat.choose]
  norm_num

/-- `pittelNew1RHS` evaluates to $7 / 48$ at $n = 4, \bar X = \mathrm{id}, k = 1, p = 1/2$. -/
theorem pittelNew1RHS_fin4_id_one_half :
    pittelNew1RHS 4 (1 : Equiv.Perm (Fin 4)) 1
        (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) = 7 / 48 := by
  rw [pittelNew1RHS_def]
  have h12 : quadN₁₂ (1 : Equiv.Perm (Fin 4)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₁₂_iff]
    fin_cases a <;> simp
  dsimp only
  simp only [Equiv.Perm.one_apply, h12, Finset.card_empty, Fin.val_one]
  rw [show Finset.Ico (0 + (1 : ℕ)) 4 = {1, 2, 3} from by decide]
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
  norm_num [Nat.choose]

/-- `pittel086RHS` evaluates to $7 / 48$ at $n = 4, \bar X = \mathrm{id}, k = 1, p = 1/2$. -/
theorem pittel086RHS_fin4_id_one_half :
    pittel086RHS 4 (1 : Equiv.Perm (Fin 4)) 1
        (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) = 7 / 48 := by
  rw [pittel086RHS_def]
  have h12 : quadN₁₂ (1 : Equiv.Perm (Fin 4)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₁₂_iff]
    fin_cases a <;> simp
  dsimp only
  simp only [Equiv.Perm.one_apply, h12, Finset.card_empty, Fin.val_one]
  norm_num [Nat.choose]
  have hint :
      (∫ ξ in (0 : ℝ)..1, ξ * (1 - 1 / 2 * ξ) * (2 * (1 - 1 / 2 * ξ) + (1 - ξ))) =
        ∫ ξ in (0 : ℝ)..1, ((3 : ℝ) * ξ ^ 1 - (7 / 2 : ℝ) * ξ ^ 2 + ξ ^ 3) :=
    intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [hint, intervalIntegral.integral_add
      (((by fun_prop : Continuous fun ξ : ℝ ↦ (3 : ℝ) * ξ ^ 1).intervalIntegrable 0 1).sub
        ((by fun_prop : Continuous fun ξ : ℝ ↦ (7 / 2 : ℝ) * ξ ^ 2).intervalIntegrable 0 1))
      ((by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ 3).intervalIntegrable 0 1),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun ξ : ℝ ↦ (3 : ℝ) * ξ ^ 1).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun ξ : ℝ ↦ (7 / 2 : ℝ) * ξ ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  norm_num

/-- `pittel069Bound` evaluates to $11 / 48$ at $n = 4, \bar X = \mathrm{id}, k = 1, p = 1/2$. -/
theorem pittel069Bound_fin4_id_one_half :
    pittel069Bound 4 (1 : Equiv.Perm (Fin 4)) 1
        (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) = 11 / 48 := by
  rw [pittel069Bound_def]
  simp only [Equiv.Perm.one_apply, Fin.val_one]
  norm_num [Nat.choose]
  have hint :
      (∫ η in (0 : ℝ)..(1 / 2 : ℝ), η * (1 - η) ^ 2) =
        ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η ^ 1 - (2 : ℝ) * η ^ 2 + η ^ 3) :=
    intervalIntegral.integral_congr fun η _ ↦ by ring
  rw [hint, intervalIntegral.integral_add
      (((by fun_prop : Continuous fun η : ℝ ↦ η ^ 1).intervalIntegrable 0 (1 / 2)).sub
        ((by fun_prop : Continuous fun η : ℝ ↦ (2 : ℝ) * η ^ 2).intervalIntegrable 0 (1 / 2)))
      ((by fun_prop : Continuous fun η : ℝ ↦ η ^ 3).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun η : ℝ ↦ η ^ 1).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous fun η : ℝ ↦ (2 : ℝ) * η ^ 2).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

/-- Counterexample showing that at $n = 4$, $\bar X = \mathrm{id}$, 0-based $k = 1$
(1-based position $2$), and $p = 1/2$, both `pittelNew1RHS` and `pittel086RHS` differ from the
true probability ($7/48 \ne 19/48$) and `pittel069Bound` falls strictly below it
($11/48 < 19/48$). -/
theorem erratum2_new1_086_069_counterexample :
    let half : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    (markedPermMeasure 4 half).real (unmarkedRecordEvent (1 : Equiv.Perm (Fin 4)) 1) = 19 / 48 ∧
      pittelNew1RHS 4 1 1 half = 7 / 48 ∧
      pittel086RHS 4 1 1 half = 7 / 48 ∧
      pittel069Bound 4 1 1 half = 11 / 48 ∧
      (markedPermMeasure 4 half).real (unmarkedRecordEvent (1 : Equiv.Perm (Fin 4)) 1) ≠
        pittelNew1RHS 4 1 1 half ∧
      (markedPermMeasure 4 half).real (unmarkedRecordEvent (1 : Equiv.Perm (Fin 4)) 1) ≠
        pittel086RHS 4 1 1 half ∧
      pittel069Bound 4 1 1 half <
        (markedPermMeasure 4 half).real (unmarkedRecordEvent (1 : Equiv.Perm (Fin 4)) 1) := by
  dsimp only
  rw [probReal_unmarkedRecordEvent_fin4_id_one_half, pittelNew1RHS_fin4_id_one_half,
    pittel086RHS_fin4_id_one_half, pittel069Bound_fin4_id_one_half]
  refine ⟨rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

end Erratum2

section Erratum3

/-- Candidate marked-value-at-position discrete sum using fixed left marked count `k` in 0-based
`Fin n` indexing. -/
noncomputable def pittelNew2RHS (n : ℕ) (xbar : Equiv.Perm (Fin n)) (ℓ k : Fin n)
    (p : unitInterval) : ℝ :=
  let n₁₂ : ℕ := #(quadN₁₂ xbar k ℓ)
  ∑ m ∈ Finset.Ico (n₁₂ + (k : ℕ)) n,
    ((((m + 1 : ℕ) : ℝ) * (m.choose (k : ℕ) : ℝ))⁻¹ * ((ℓ : ℕ).choose (k : ℕ) : ℝ) *
      ((n - 1 - n₁₂ - (k : ℕ)).choose (m - (n₁₂ + (k : ℕ))) : ℝ)) *
      (p : ℝ) ^ (m + 1) * (1 - (p : ℝ)) ^ (n - 1 - m)

/-- Definitional unfolding of `Papers.arxiv_2501_06905.pittelNew2RHS`. -/
theorem pittelNew2RHS_def (n : ℕ) (xbar : Equiv.Perm (Fin n)) (ℓ k : Fin n)
    (p : unitInterval) :
    pittelNew2RHS n xbar ℓ k p =
      let n₁₂ : ℕ := #(quadN₁₂ xbar k ℓ)
      ∑ m ∈ Finset.Ico (n₁₂ + (k : ℕ)) n,
        ((((m + 1 : ℕ) : ℝ) * (m.choose (k : ℕ) : ℝ))⁻¹ * ((ℓ : ℕ).choose (k : ℕ) : ℝ) *
          ((n - 1 - n₁₂ - (k : ℕ)).choose (m - (n₁₂ + (k : ℕ))) : ℝ)) *
          (p : ℝ) ^ (m + 1) * (1 - (p : ℝ)) ^ (n - 1 - m) :=
  rfl

/-- True probability $\mathbb{P}(B_{1, 1})$ (0-based; 1-based $\mathbb{P}(B_{2, 2})$) at
$n = 2$, $\bar X = \mathrm{id}$, $p = 1/2$ equals $3 / 8$. -/
theorem probReal_markedValueRecordAtEvent_fin2_id_one_half :
    (markedPermMeasure 2 (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval)).real
        (markedValueRecordAtEvent (1 : Equiv.Perm (Fin 2)) 1 1) = 3 / 8 := by
  rw [probReal_markedValueRecordAtEvent_eq]
  have h11 : quadN₁₁ (1 : Equiv.Perm (Fin 2)) 1 1 = {0} := by
    ext a
    rw [mem_quadN₁₁_iff]
    fin_cases a <;> simp
  have h12 : quadN₁₂ (1 : Equiv.Perm (Fin 2)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₁₂_iff]
    fin_cases a <;> simp
  have h21 : quadN₂₁ (1 : Equiv.Perm (Fin 2)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₂₁_iff]
    fin_cases a <;> simp
  have h22 : quadN₂₂ (1 : Equiv.Perm (Fin 2)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₂₂_iff]
    fin_cases a <;> simp
  dsimp only
  simp only [Equiv.Perm.one_apply, inv_one]
  rw [h11, h12, h21, h22]
  simp only [↓reduceIte, lt_self_iff_false, Finset.card_singleton, Finset.card_empty,
    Nat.reduceAdd]
  simp [Finset.sum_range_succ, Nat.choose]
  norm_num

/-- `pittelNew2RHS` evaluates to $1 / 8$ at $n = 2, \bar X = \mathrm{id}, \ell = 1, k = 1,
p = 1/2$. -/
theorem pittelNew2RHS_fin2_id_one_half :
    pittelNew2RHS 2 (1 : Equiv.Perm (Fin 2)) 1 1
        (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 / 8 := by
  rw [pittelNew2RHS_def]
  have h12 : quadN₁₂ (1 : Equiv.Perm (Fin 2)) 1 1 = ∅ := by
    ext a
    rw [mem_quadN₁₂_iff]
    fin_cases a <;> simp
  dsimp only
  simp only [h12, Finset.card_empty, Fin.val_one]
  rw [show Finset.Ico (0 + (1 : ℕ)) 2 = {1} from by decide, Finset.sum_singleton]
  norm_num [Nat.choose]

/-- Counterexample showing that at $n = 2$, $\bar X = \mathrm{id}$, 0-based $\ell = 1$, $k = 1$
(1-based $\ell = 2, k = 2$), and $p = 1/2$, `pittelNew2RHS` falls strictly below the true
probability ($1/8 < 3/8$). -/
theorem erratum3_new2_counterexample :
    let half : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    (markedPermMeasure 2 half).real (markedValueRecordAtEvent (1 : Equiv.Perm (Fin 2)) 1 1) =
        3 / 8 ∧
      pittelNew2RHS 2 1 1 1 half = 1 / 8 ∧
      (markedPermMeasure 2 half).real (markedValueRecordAtEvent (1 : Equiv.Perm (Fin 2)) 1 1) ≠
        pittelNew2RHS 2 1 1 1 half ∧
      pittelNew2RHS 2 1 1 1 half <
        (markedPermMeasure 2 half).real
          (markedValueRecordAtEvent (1 : Equiv.Perm (Fin 2)) 1 1) := by
  dsimp only
  rw [probReal_markedValueRecordAtEvent_fin2_id_one_half, pittelNew2RHS_fin2_id_one_half]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

end Erratum3

section Erratum4

/-- Sign-switched log-integrand formula $(k - 1)\log \eta - (n - k)\log(1 - \eta)$. -/
noncomputable def pittelHTypo (n k : ℕ) (η : ℝ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * Real.log η - ((n - k : ℕ) : ℝ) * Real.log (1 - η)

/-- Definitional unfolding of `Papers.arxiv_2501_06905.pittelHTypo`. -/
theorem pittelHTypo_def (n k : ℕ) (η : ℝ) :
    pittelHTypo n k η =
      ((k - 1 : ℕ) : ℝ) * Real.log η - ((n - k : ℕ) : ℝ) * Real.log (1 - η) :=
  rfl

/-- True log-integrand $H(\eta) = (k - 1)\log \eta + (n - k)\log(1 - \eta)$ matching
$\exp(H(\eta)) = \eta^{k - 1} (1 - \eta)^{n - k}$. -/
noncomputable def pittelHTrue (n k : ℕ) (η : ℝ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * Real.log η + ((n - k : ℕ) : ℝ) * Real.log (1 - η)

/-- Definitional unfolding of `Papers.arxiv_2501_06905.pittelHTrue`. -/
theorem pittelHTrue_def (n k : ℕ) (η : ℝ) :
    pittelHTrue n k η =
      ((k - 1 : ℕ) : ℝ) * Real.log η + ((n - k : ℕ) : ℝ) * Real.log (1 - η) :=
  rfl

/-- The sign-switched formula `pittelHTypo` disagrees with `pittelHTrue` at
$n = 64, k = 2, \eta = 1/2$. -/
theorem erratum4_H_sign_typo :
    pittelHTypo 64 2 (1 / 2) ≠ pittelHTrue 64 2 (1 / 2) := by
  rw [pittelHTypo_def, pittelHTrue_def]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h12, hlog]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  linarith

/-- Counterexample showing that at $n = 512$, 1-based $k = 27$, $\bar\eta = 26/511$, $\eta = 1/2$,
and $p = 3/4$, every local hypothesis (including $p^{-1/2}\sqrt{n} \le k \le (1-\varepsilon)(n-1)p$)
holds yet the quadratic Taylor upper bound fails strictly. -/
theorem erratum4_H_taylor_counterexample :
    let n : ℕ := 512
    let k : ℕ := 27
    let ηbar : ℝ := ((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
    let η : ℝ := 1 / 2
    let p : ℝ := 3 / 4
    let c : ℝ := p ^ (-(1 / 2 : ℝ))
    let ε : ℝ := (1 - p) / Real.sqrt (p * (n : ℝ))
    2 ≤ k ∧ k < n ∧ c * Real.sqrt (n : ℝ) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (1 - ε) * ((n - 1 : ℕ) : ℝ) * p ∧
      ηbar < η ∧ η < p ∧ p < 1 ∧
      pittelHTrue 512 27 (1 / 2) >
        pittelHTrue 512 27 (26 / 511) -
          ((511 : ℝ) ^ 3 / (6 * 26 * 485)) * (1 / 2 - 26 / 511) ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · have hc_eq : ((3 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt (3 / 4 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [hc_eq, inv_mul_eq_div]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    push_cast
    have hmul : (27 : ℝ) * Real.sqrt (3 / 4 : ℝ) = Real.sqrt ((27 : ℝ) ^ 2 * (3 / 4 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hmul]
    exact Real.sqrt_le_sqrt (by norm_num)
  · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((3 / 4 : ℝ) * ((512 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hε : (1 - (3 / 4 : ℝ)) / Real.sqrt ((3 / 4 : ℝ) * ((512 : ℕ) : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hsqrt_ge)]
      nlinarith
    nlinarith
  · rw [pittelHTrue_def, pittelHTrue_def]
    have hL : ((27 - 1 : ℕ) : ℝ) * Real.log (1 / 2) +
        ((512 - 27 : ℕ) : ℝ) * Real.log (1 - 1 / 2) = -511 * Real.log 2 := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      norm_num [h12, hlog]
      ring
    have hlog2 := Real.log_two_lt_d9
    have hL_gt : -355 < -511 * Real.log 2 := by linarith
    have hR1 : Real.log (26 / 511 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hR2 : Real.log ((1 : ℝ) - 26 / 511) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hR_le : ((27 - 1 : ℕ) : ℝ) * Real.log (26 / 511) +
        ((512 - 27 : ℕ) : ℝ) * Real.log (1 - 26 / 511) ≤ 0 := by
      norm_num
      linarith
    have hQ : (355 : ℝ) < ((511 : ℝ) ^ 3 / (6 * 26 * 485)) * (1 / 2 - 26 / 511) ^ 2 := by
      norm_num
    rw [hL]
    linarith

/-- Exact Beta integral identity on $[0, 1]$ for natural exponents `a, b : ℕ`. -/
theorem beta_integral_unit (a b : ℕ) :
    ∫ η in (0 : ℝ)..1, η ^ a * (1 - η) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero, Nat.cast_one,
      Nat.add_zero, Nat.factorial_zero, mul_one, Nat.factorial_succ]
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    push_cast
    field_simp [ha, hfac]
  | succ b ih =>
    let u : ℝ → ℝ := fun η ↦ (1 - η) ^ (b + 1)
    let u' : ℝ → ℝ := fun η ↦ -((b + 1 : ℕ) : ℝ) * (1 - η) ^ b
    let v : ℝ → ℝ := fun η ↦ η ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun η ↦ η ^ a
    have hu : ∀ η ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' η) η := fun η _ ↦
      (((hasDerivAt_id' η).const_sub (1 : ℝ)).fun_pow (b + 1)).congr_deriv (by
        simp only [Nat.add_sub_cancel]
        dsimp only [u']
        ring)
    have hv : ∀ η ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' η) η := fun η _ ↦ by
      have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact ((hasDerivAt_pow (a + 1) η).div_const ((a + 1 : ℕ) : ℝ)).congr_deriv (by
        simp only [Nat.add_sub_cancel]
        dsimp only [v']
        field_simp [hne])
    have hu' : IntervalIntegrable u' volume 0 1 :=
      (by fun_prop : Continuous u').intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 :=
      (by fun_prop : Continuous v').intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hlhs : ∫ η in (0 : ℝ)..1, η ^ a * (1 - η) ^ (b + 1) =
        ∫ η in (0 : ℝ)..1, u η * v' η := by
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      dsimp only [u, v']
      ring
    have hrhs : (∫ η in (0 : ℝ)..1, u' η * v η) =
        -((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) *
          ∫ η in (0 : ℝ)..1, η ^ (a + 1) * (1 - η) ^ b := by
      have hcongr : (∫ η in (0 : ℝ)..1, u' η * v η) =
          ∫ η in (0 : ℝ)..1,
            (-((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (η ^ (a + 1) * (1 - η) ^ b) := by
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        dsimp only [u', v]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v]
    rw [hlhs, hibp, hbd, zero_sub, hrhs, ih (a + 1)]
    have ha_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hab_eq : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hab_eq, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp [ha_ne]

/-- Beta integral upper bound: for all `1 ≤ k`, `k ≤ n`, and `p ∈ Set.Icc (0 : ℝ) 1`,
`∫ η in (0 : ℝ)..p, η ^ (k - 1) * (1 - η) ^ (n - k) ≤ ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))⁻¹`
holds directly without Taylor approximation. -/
theorem beta_integral_le_inv_mul_choose {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ η in (0 : ℝ)..p, η ^ (k - 1) * (1 - η) ^ (n - k) ≤
      ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))⁻¹ := by
  let f : ℝ → ℝ := fun η ↦ η ^ (k - 1) * (1 - η) ^ (n - k)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    (by fun_prop : Continuous f).intervalIntegrable 0 1
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 1)] f := by
    change ∀ᵐ η ∂volume.restrict (Set.Ioc 0 1), 0 ≤ f η
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with η hη
    exact mul_nonneg (pow_nonneg hη.1.le _) (pow_nonneg (sub_nonneg.mpr hη.2) _)
  have hmono : ∫ η in (0 : ℝ)..p, f η ≤ ∫ η in (0 : ℝ)..1, f η :=
    intervalIntegral.integral_mono_interval le_rfl hp.1 hp.2 hf_nonneg hf_int
  refine hmono.trans_eq ?_
  rw [show ∫ η in (0 : ℝ)..1, f η = ∫ η in (0 : ℝ)..1, η ^ (k - 1) * (1 - η) ^ (n - k) from rfl,
    beta_integral_unit (k - 1) (n - k)]
  have hsum_eq : k - 1 + (n - k) + 1 = n := by omega
  have hk_le : k - 1 ≤ n - 1 := by omega
  have hsub_eq : n - 1 - (k - 1) = n - k := by omega
  have hn_pos : 1 ≤ n := hk₁.trans hk₂
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk_le
  rw [hsub_eq] at hchoose
  have hfac_n : n * (n - 1).factorial = n.factorial := by
    calc
      n * (n - 1).factorial = (n - 1 + 1) * (n - 1).factorial := by
        rw [Nat.sub_add_cancel hn_pos]
      _ = n.factorial := by
        rw [← Nat.factorial_succ, Nat.sub_add_cancel hn_pos]
  have hprod :
      ((k - 1).factorial : ℝ) * ((n - k).factorial : ℝ) *
          ((n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ)) =
        ((k - 1 + (n - k) + 1).factorial : ℝ) := by
    rw [hsum_eq]
    exact_mod_cast (by
      calc
        (k - 1).factorial * (n - k).factorial * (n * (n - 1).choose (k - 1)) =
            n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) := by ring
        _ = n * (n - 1).factorial := by rw [hchoose]
        _ = n.factorial := hfac_n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : ((n - 1).choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  have hfac_ne : ((k - 1 + (n - k) + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn_ne, hc_ne, hfac_ne]
  linarith [hprod]

end Erratum4

end Papers.arxiv_2501_06905
