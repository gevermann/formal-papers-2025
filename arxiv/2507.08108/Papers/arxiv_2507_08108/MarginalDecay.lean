module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.MarginalDecayAlphaOne

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unified Exponential Marginal Decay in the $L_\alpha$-Mallows Model (`arXiv:2507.08108v1`)

Building on `MarginalDecayMappings` and `MarginalDecayAlphaOne`, this module establishes the
explicit $\alpha > 1$ step-ratio bound and the unified dimension-free geometric marginal decay
theorem for all $\alpha \ge 1$ and $\beta > 0$ under standard Lean axioms:

1. **Explicit $\alpha > 1$ adjacent marginal ratio bound**: closed-form prefactor `alphaGtOneBound`
   ($M(\alpha, \beta)$) independent of $n$ and $j$ such that for all $\alpha > 1, \beta > 0$,
   $i \le j$, $j_1 = j + 1$, and $k \le j - i$,
   $$P_n(i, j_1) / P_n(i, j) \le e^{-\beta \alpha k^{\alpha - 1}} M(\alpha, \beta)$$
   (`mallowsMarginal_ratio_le_of_one_lt_alpha`).
2. **Unified dimension-free geometric marginal decay**: explicit rank-displacement threshold
   `marginalDecayThreshold` ($k_0(\alpha, \beta)$, equal to $0$ at $\alpha = 1$) such that for all
   $\alpha \ge 1, \beta > 0, n \in \mathbb{N}$, and $i, j : \mathrm{Fin}\, n$ with
   $|j - i| \ge k_0(\alpha, \beta)$,
   $$P_n(i, j) \le \mathrm{marginalDecayRate}(\alpha, \beta)^{|j - i|}$$
   (`mallowsMarginal_le_marginalDecayRate_pow`, `exists_marginal_exponential_decay`).

## Main declarations

* `Papers.«arxiv-2507.08108».alphaGtOneBound`,
  `Papers.«arxiv-2507.08108».mallowsMarginal_ratio_le_of_one_lt_alpha`.
* `Papers.«arxiv-2507.08108».marginalDecayThreshold`,
  `Papers.«arxiv-2507.08108».mallowsMarginal_le_marginalDecayRate_pow`,
  `Papers.«arxiv-2507.08108».exists_marginal_exponential_decay`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/sampling.tex` (`\label{lm:Pij_decay}`, lines 32–40): unified dimension-free geometric
  marginal decay away from the diagonal for $\alpha \ge 1$ and $\beta > 0$.
* `text/appendix.tex` (`\label{lm:Pij_decay_restate}`, lines 1091–1141): $\alpha > 1$ adjacent
  marginal ratio bound.

## Formalization notes

* For $\alpha > 1$, `text/appendix.tex` (lines 1132–1140) omits the $r = 0$ summand and additive
  prefactor terms when bounding $1 + e^\beta + \sum_{r=0}^{j-1} e^{-\beta \alpha r^{\alpha - 1}}$
  by $\int_0^\infty e^{-\beta \alpha x^{\alpha - 1}}\,dx$; `alphaGtOneBound` retains these terms
  explicitly while preserving uniform decay strictly below $1$ for $j - i \ge k_0(\alpha, \beta)$.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators
open Finset

/-! ### Explicit $\alpha > 1$ Step-Ratio Bound and Unified Exponential Marginal Decay -/

/-- Closed-form prefactor $M(\alpha, \beta)$ bounding $2 + \sum_{r=0}^{j-1}
e^{-\beta \alpha r^{\alpha - 1}}$ uniformly in $n$ and $j$ for all $\alpha > 1$ and $\beta > 0$. -/
noncomputable def alphaGtOneBound (α β : ℝ) : ℝ :=
  3 + 2 * ((Nat.floor (2 / (α - 1)) + 1).factorial : ℝ) /
    (β * α) ^ (Nat.floor (2 / (α - 1)) + 1)

/-- Definitional unfolding of `alphaGtOneBound`. -/
theorem alphaGtOneBound_def (α β : ℝ) :
    alphaGtOneBound α β =
      3 + 2 * ((Nat.floor (2 / (α - 1)) + 1).factorial : ℝ) /
        (β * α) ^ (Nat.floor (2 / (α - 1)) + 1) :=
  rfl

private lemma sum_inv_sq_le_two (J : ℕ) :
    ∑ r ∈ Finset.range J, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  have hstrong : ∀ m : ℕ,
      ∑ r ∈ Finset.range m, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤
        if m = 0 then 0 else 2 - 1 / (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k'
      · simp
        norm_num
      · rw [Finset.sum_range_succ]
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hk1 : (0 : ℝ) < ((k' : ℝ) + 1) := by positivity
        have hk2 : (0 : ℝ) < ((k' : ℝ) + 2) := by positivity
        have hstep : 1 / ((k' : ℝ) + 2) ^ 2 ≤ 1 / ((k' : ℝ) + 1) - 1 / ((k' : ℝ) + 2) := by
          rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        simp only [Nat.cast_succ] at ih ⊢
        have hcast : ((k' : ℝ) + 1 + 1) = (k' : ℝ) + 2 := by ring
        rw [hcast]
        linarith
  refine (hstrong J).trans ?_
  split_ifs
  · norm_num
  · have : 0 ≤ 1 / (J : ℝ) := by positivity
    linarith

private lemma rpow_succ_sub_ge_deriv {α x : ℝ} (hα : 1 < α) (hx : 0 ≤ x) :
    α * x ^ (α - 1) ≤ (x + 1) ^ α - x ^ α := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [zero_add, Real.one_rpow, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    norm_num
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
      (fun t ↦ α * t ^ (α - 1)) (by linarith : x < x + 1)
      (fun t ht ↦ ContinuousAt.continuousWithinAt
        (Real.continuousAt_rpow_const t α (Or.inl (by linarith [ht.1]))))
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans hx_pos ht.1))))
    have hc_ge : x ^ (α - 1) ≤ c ^ (α - 1) :=
      Real.rpow_le_rpow hx (le_of_lt hc_mem.1) (by linarith)
    rw [add_sub_cancel_left, div_one] at hc_eq
    nlinarith

/-- Explicit step-ratio bound for $\alpha > 1$: for all $n \in \mathbb{N}$, $\beta > 0$,
$i \le j$, $j_1 = j + 1$, and $k \le j - i$,
$P_n(i, j_1) / P_n(i, j) \le e^{-\beta \alpha k^{\alpha - 1}} M(\alpha, \beta)$. -/
theorem mallowsMarginal_ratio_le_of_one_lt_alpha {n : ℕ} {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {i j j1 : Fin n} (hij : i ≤ j) (hj1 : j1.val = j.val + 1) {k : ℕ}
    (hk : k ≤ j.val - i.val) :
    mallowsMarginal n α β i j1 / mallowsMarginal n α β i j ≤
      Real.exp (-β * α * (k : ℝ) ^ (α - 1)) * alphaGtOneBound α β := by
  have hα1 : 1 ≤ α := hα.le
  have hj1_lt : j < j1 := by rw [Fin.lt_def]; omega
  rw [mallowsMarginal_div_eq_setMallowsWeight_div]
  let Wp := setMallowsWeight n α β (permUpperSlice n i j j1)
  have hWp_pos : 0 < Wp := by
    refine setMallowsWeight_pos_of_nonempty α β ⟨Equiv.swap i j, ?_⟩
    rw [mem_permUpperSlice]
    have hj1i : j1 ≠ i := (lt_of_le_of_lt hij hj1_lt).ne'
    exact ⟨by simp, j1, hj1_lt, Equiv.swap_apply_of_ne_of_ne hj1i hj1_lt.ne'⟩
  have hden_ge : Wp ≤ setMallowsWeight n α β (permSlice n i j) := by
    dsimp only [Wp]
    rw [setMallowsWeight_def, setMallowsWeight_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ ?_) fun π _ _ ↦
      mallowsWeight_nonneg α β π 1
    exact mem_permSlice.mpr (mem_permUpperSlice.mp hπ).1
  let E_k := Real.exp (-β * (((k : ℝ) + 1) ^ α - (k : ℝ) ^ α))
  have hEk_pos : 0 < E_k := Real.exp_pos _
  have hEk_le : E_k ≤ Real.exp (-β * α * (k : ℝ) ^ (α - 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hd := rpow_succ_sub_ge_deriv hα (Nat.cast_nonneg k)
    nlinarith
  have hup_sum : ∑ l ∈ Finset.univ.filter (j < ·),
        setMallowsWeight n α β (permPairSlice n i j1 l j) ≤ E_k * Wp := by
    dsimp only [Wp]
    rw [setMallowsWeight_permUpperSlice_eq_sum α β i j j1, Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl ↦
      setMallowsWeight_permPairSlice_le_firstRound_gt' hα1 hβ hij hj1
        (Finset.mem_filter.mp hl).2 hk
  have hlj_term : setMallowsWeight n α β (permPairSlice n i j1 j j) ≤ E_k * Wp := by
    by_cases hji : j = i
    · subst hji
      rw [permPairSlice_self_eq_empty j hj1_lt.ne.symm, setMallowsWeight_def, Finset.sum_empty]
      exact mul_nonneg hEk_pos.le hWp_pos.le
    · have h1 := setMallowsWeight_permPairSlice_le_firstRound_le hα1 hβ hij hj1 le_rfl hji hk
      have h2 : setMallowsWeight n α β (permPairSlice n i j j j1) ≤
          Real.exp (-β * (2 : ℝ) ^ α) * Wp := by
        dsimp only [Wp]
        rw [setMallowsWeight_def, setMallowsWeight_def]
        have hpt : ∀ π ∈ permPairSlice n i j j j1,
            mallowsWeight α β π 1 ≤
              Real.exp (-β * (2 : ℝ) ^ α) * mallowsWeight α β (secondRoundMap j j π) 1 := by
          intro π hπ
          rw [mallowsWeight_def, mallowsWeight_def, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hd := mallowsDist_sub_secondRoundMap_ge hα1 hij le_rfl hj1 hπ
          have habs : |(j.val : ℝ) - 1 - (j.val : ℝ)| = 1 := by
            rw [show (j.val : ℝ) - 1 - (j.val : ℝ) = -1 by ring, abs_neg, abs_one]
          rw [show (j.val : ℝ) + 1 - (j.val : ℝ) = 1 by ring, habs, Real.one_rpow] at hd
          nlinarith
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.mul_sum,
          ← Finset.sum_image (f := fun π' ↦ mallowsWeight α β π' 1) (injOn_secondRoundMap i j j1 j)]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun π' hπ' ↦ ?_) fun π _ _ ↦ mallowsWeight_nonneg α β π 1) (Real.exp_nonneg _)
        obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hπ'
        exact secondRoundMap_mem_permUpperSlice hij le_rfl hj1_lt hπ
      have hsub : ((j.val + 1 - j.val : ℕ) : ℝ) ^ α - ((j.val - j.val : ℕ) : ℝ) ^ α = 1 := by
        rw [Nat.sub_self, show j.val + 1 - j.val = 1 by omega, Nat.cast_one, Nat.cast_zero,
          Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
      rw [hsub] at h1
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
      have hexp1 : Real.exp (β * 1) * Real.exp (-β * (2 : ℝ) ^ α) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        setMallowsWeight n α β (permPairSlice n i j1 j j)
          ≤ E_k * Real.exp (β * 1) * (Real.exp (-β * (2 : ℝ) ^ α) * Wp) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hEk_pos.le (Real.exp_nonneg _)))
        _ = E_k * (Real.exp (β * 1) * Real.exp (-β * (2 : ℝ) ^ α)) * Wp := by ring
        _ ≤ E_k * 1 * Wp := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp1 hEk_pos.le) hWp_pos.le
        _ = E_k * Wp := by ring
  have hlt_sum : ∑ l ∈ Finset.univ.filter (· < j),
        setMallowsWeight n α β (permPairSlice n i j1 l j) ≤
      E_k * (∑ r ∈ Finset.range j.val, Real.exp (-β * α * (r : ℝ) ^ (α - 1))) * Wp := by
    have hpt : ∀ l ∈ Finset.univ.filter (· < j),
        setMallowsWeight n α β (permPairSlice n i j1 l j) ≤
          E_k * Real.exp (-β * α * ((j.val - 1 - l.val : ℕ) : ℝ) ^ (α - 1)) * Wp := by
      intro l hl
      have hlj_lt : l < j := (Finset.mem_filter.mp hl).2
      by_cases hli : l = i
      · subst hli
        rw [permPairSlice_self_eq_empty l hj1_lt.ne.symm, setMallowsWeight_def, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg hEk_pos.le (Real.exp_nonneg _)) hWp_pos.le
      · have h1 := setMallowsWeight_permPairSlice_le_firstRound_le hα1 hβ hij hj1 hlj_lt.le hli hk
        have h2 := setMallowsWeight_permPairSlice_le_secondRound hα1 hβ hij hj1 hlj_lt.le
        set r := j.val - 1 - l.val
        have hl_lt_val : l.val < j.val := hlj_lt
        have hr1 : ((j.val + 1 - l.val : ℕ) : ℝ) = (j.val : ℝ) + 1 - (l.val : ℝ) := by
          rw [Nat.cast_sub (by omega : l.val ≤ j.val + 1), Nat.cast_add, Nat.cast_one]
        have hr2 : ((j.val - l.val : ℕ) : ℝ) = (r : ℝ) + 1 := by
          have : j.val - l.val = r + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        have hr3 : |(j.val : ℝ) - 1 - (l.val : ℝ)| = (r : ℝ) := by
          have : (r : ℝ) = (j.val : ℝ) - 1 - (l.val : ℝ) := by
            dsimp [r]
            rw [Nat.cast_sub (by omega : l.val ≤ j.val - 1),
              Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
          rw [← this, abs_of_nonneg (Nat.cast_nonneg r)]
        have hd := rpow_succ_sub_ge_deriv hα (Nat.cast_nonneg r)
        have hexp : Real.exp (β * (((j.val + 1 - l.val : ℕ) : ℝ) ^ α -
              ((j.val - l.val : ℕ) : ℝ) ^ α)) *
            Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
              β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α) ≤
            Real.exp (-β * α * (r : ℝ) ^ (α - 1)) := by
          rw [← Real.exp_add, hr1, hr2, hr3]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          setMallowsWeight n α β (permPairSlice n i j1 l j)
            ≤ E_k * (Real.exp (β * (((j.val + 1 - l.val : ℕ) : ℝ) ^ α -
                  ((j.val - l.val : ℕ) : ℝ) ^ α)) *
                Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
                  β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α)) * Wp := by
              have hm := h1.trans (mul_le_mul_of_nonneg_left h2
                (mul_nonneg hEk_pos.le (Real.exp_nonneg _)))
              dsimp only [Wp, E_k] at hm ⊢
              linarith
          _ ≤ E_k * Real.exp (-β * α * (r : ℝ) ^ (α - 1)) * Wp :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hEk_pos.le) hWp_pos.le
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine le_of_eq ?_
    refine Finset.sum_bij (fun l _ ↦ j.val - 1 - l.val) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · have : l.val < j.val := (Finset.mem_filter.mp hl).2
      exact Finset.mem_range.mpr (by omega)
    · have h1 : l₁.val < j.val := (Finset.mem_filter.mp hl₁).2
      have h2 : l₂.val < j.val := (Finset.mem_filter.mp hl₂).2
      exact Fin.ext (by omega)
    · have hr_lt : r < j.val := Finset.mem_range.mp hr
      refine ⟨⟨j.val - 1 - r, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
  have hM_pos : 0 < alphaGtOneBound α β := by rw [alphaGtOneBound_def]; positivity
  have hseries_le : 2 + ∑ r ∈ Finset.range j.val, Real.exp (-β * α * (r : ℝ) ^ (α - 1)) ≤
      alphaGtOneBound α β := by
    rw [alphaGtOneBound_def]
    set m := Nat.floor (2 / (α - 1)) + 1
    have hm_gt : 2 < (m : ℝ) * (α - 1) := by
      have hpos : 0 < α - 1 := by linarith
      have hlt : 2 / (α - 1) < (m : ℝ) := by
        dsimp [m]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hpos).mp hlt
    rcases eq_or_ne j.val 0 with hj0 | hj_pos
    · rw [hj0, Finset.sum_range_zero]
      have : 0 ≤ 2 * (m.factorial : ℝ) / (β * α) ^ m := by positivity
      linarith
    · obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos
      rw [hJ, Finset.sum_range_succ']
      have hr0 : Real.exp (-β * α * ((0 : ℕ) : ℝ) ^ (α - 1)) = 1 := by
        rw [Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero, Real.exp_zero]
      rw [hr0]
      have hterm_le : ∀ r ∈ Finset.range J,
          Real.exp (-β * α * ((r + 1 : ℕ) : ℝ) ^ (α - 1)) ≤
            ((m.factorial : ℝ) / (β * α) ^ m) * (1 / ((r : ℝ) + 1) ^ 2) := by
        intro r _
        set x := (r : ℝ) + 1
        have hx1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg r)
        have hx_cast : ((r + 1 : ℕ) : ℝ) = x := by dsimp [x]; push_cast; ring
        rw [hx_cast, show -β * α * x ^ (α - 1) = -(β * α * x ^ (α - 1)) by ring, Real.exp_neg]
        have ht_nn : 0 ≤ β * α * x ^ (α - 1) := by positivity
        have hfac := Real.pow_div_factorial_le_exp (β * α * x ^ (α - 1)) ht_nn m
        have hpow_eq : (β * α * x ^ (α - 1)) ^ m = (β * α) ^ m * x ^ ((α - 1) * (m : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (α - 1)) m, ← Real.rpow_mul (by linarith)]
        have hrpow_ge : x ^ (2 : ℝ) ≤ x ^ ((α - 1) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have hx2 : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two x
        have hlow : (β * α) ^ m * x ^ 2 / (m.factorial : ℝ) ≤
            Real.exp (β * α * x ^ (α - 1)) := by
          refine le_trans ?_ hfac
          rw [hpow_eq, ← hx2]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge (by positivity))
            (by positivity)
        have hlow_pos : 0 < (β * α) ^ m * x ^ 2 / (m.factorial : ℝ) := by positivity
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using inv_anti₀ hlow_pos hlow
      have hsum_J : ∑ r ∈ Finset.range J, Real.exp (-β * α * ((r + 1 : ℕ) : ℝ) ^ (α - 1)) ≤
          2 * (m.factorial : ℝ) / (β * α) ^ m := by
        calc
          ∑ r ∈ Finset.range J, Real.exp (-β * α * ((r + 1 : ℕ) : ℝ) ^ (α - 1))
            ≤ ∑ r ∈ Finset.range J,
                ((m.factorial : ℝ) / (β * α) ^ m) * (1 / ((r : ℝ) + 1) ^ 2) :=
              Finset.sum_le_sum hterm_le
          _ = ((m.factorial : ℝ) / (β * α) ^ m) *
                ∑ r ∈ Finset.range J, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]
          _ ≤ ((m.factorial : ℝ) / (β * α) ^ m) * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_le_two J) (by positivity)
          _ = 2 * (m.factorial : ℝ) / (β * α) ^ m := by ring
      linarith
  have hnum_split : setMallowsWeight n α β (permSlice n i j1) =
      (∑ l ∈ Finset.univ.filter (j < ·), setMallowsWeight n α β (permPairSlice n i j1 l j)) +
        setMallowsWeight n α β (permPairSlice n i j1 j j) +
        (∑ l ∈ Finset.univ.filter (· < j), setMallowsWeight n α β (permPairSlice n i j1 l j)) := by
    rw [setMallowsWeight_permSlice_eq_sum_pairSlice α β i j1 j,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (j < ·)]
    have hnot : (Finset.univ.filter fun l : Fin n ↦ ¬j < l) =
        insert j (Finset.univ.filter (· < j)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_insert]
      exact ⟨eq_or_lt_of_le, fun h ↦ h.elim (fun hl ↦ hl ▸ le_rfl) le_of_lt⟩
    rw [hnot, Finset.sum_insert (by simp), ← add_assoc]
  have hseries_nn :
      0 ≤ 2 + ∑ r ∈ Finset.range j.val, Real.exp (-β * α * (r : ℝ) ^ (α - 1)) :=
    add_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hnum_le : setMallowsWeight n α β (permSlice n i j1) ≤
      Real.exp (-β * α * (k : ℝ) ^ (α - 1)) * alphaGtOneBound α β * Wp := by
    calc
      setMallowsWeight n α β (permSlice n i j1)
        ≤ E_k * Wp + E_k * Wp +
            E_k * (∑ r ∈ Finset.range j.val, Real.exp (-β * α * (r : ℝ) ^ (α - 1))) * Wp := by
          rw [hnum_split]; linarith
      _ = E_k * (2 + ∑ r ∈ Finset.range j.val, Real.exp (-β * α * (r : ℝ) ^ (α - 1))) * Wp := by
          ring
      _ ≤ Real.exp (-β * α * (k : ℝ) ^ (α - 1)) * alphaGtOneBound α β * Wp :=
          mul_le_mul_of_nonneg_right (mul_le_mul hEk_le hseries_le hseries_nn (Real.exp_nonneg _))
            hWp_pos.le
  have hden_pos : 0 < setMallowsWeight n α β (permSlice n i j) := lt_of_lt_of_le hWp_pos hden_ge
  rw [div_le_iff₀ hden_pos]
  exact hnum_le.trans (mul_le_mul_of_nonneg_left hden_ge
    (mul_nonneg (Real.exp_nonneg _) hM_pos.le))

/-- Explicit rank-displacement threshold $k_0(\alpha, \beta) \in \mathbb{N}$ (equal to $0$ at
$\alpha = 1$) above which $P_n(i, j) \le \mathrm{marginalDecayRate}(\alpha, \beta)^{|j - i|}$ holds
uniformly for all $n$. -/
noncomputable def marginalDecayThreshold (α β : ℝ) : ℕ :=
  if α = 1 then 0
  else 2 * (Nat.ceil ((max 1 (Real.log (alphaGtOneBound α β /
    (marginalDecayRate α β) ^ 2) / (β * α))) ^ (1 / (α - 1))) + 1)

/-- Definitional unfolding of `marginalDecayThreshold`. -/
theorem marginalDecayThreshold_def (α β : ℝ) :
    marginalDecayThreshold α β =
      if α = 1 then 0
      else 2 * (Nat.ceil ((max 1 (Real.log (alphaGtOneBound α β /
        (marginalDecayRate α β) ^ 2) / (β * α))) ^ (1 / (α - 1))) + 1) :=
  rfl

@[simp]
theorem marginalDecayThreshold_one (β : ℝ) : marginalDecayThreshold 1 β = 0 := by
  simp [marginalDecayThreshold_def]

/-- Dimension-free geometric marginal decay: for all $\alpha \ge 1, \beta > 0, n \in \mathbb{N}$,
and $i, j : \mathrm{Fin}\, n$ with `marginalDecayThreshold α β ≤ |j - i|`,
$P_n(i, j) \le \mathrm{marginalDecayRate}(\alpha, \beta)^{|j - i|}$. -/
theorem mallowsMarginal_le_marginalDecayRate_pow {n : ℕ} {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β)
    {i j : Fin n} (hk : marginalDecayThreshold α β ≤ Int.natAbs ((j : ℤ) - (i : ℤ))) :
    mallowsMarginal n α β i j ≤
      (marginalDecayRate α β) ^ Int.natAbs ((j : ℤ) - (i : ℤ)) := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · simpa [marginalDecayRate_def] using mallowsMarginal_le_pow_of_alpha_eq_one n hβ i j
  · have hα_ne : α ≠ 1 := hα_gt.ne'
    let L := max 1 (Real.log (alphaGtOneBound α β / (marginalDecayRate α β) ^ 2) / (β * α))
    let k₁ := Nat.ceil (L ^ (1 / (α - 1))) + 1
    have hthresh : marginalDecayThreshold α β = 2 * k₁ := by
      simp [marginalDecayThreshold_def, hα_ne, k₁, L]
    rw [hthresh] at hk
    let c := marginalDecayRate α β
    have hc_pos : 0 < c := marginalDecayRate_pos α β
    have hc_lt : c < 1 := marginalDecayRate_lt_one (by linarith) hβ
    have hk₁_step : Real.exp (-β * α * (k₁ : ℝ) ^ (α - 1)) * alphaGtOneBound α β ≤ c ^ 2 := by
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hp_pos : 0 < α - 1 := by linarith
      have hk₁_ge : L ^ (1 / (α - 1)) ≤ (k₁ : ℝ) := by
        dsimp [k₁]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (L ^ (1 / (α - 1)))]
      have hpow_ge : L ≤ (k₁ : ℝ) ^ (α - 1) := by
        have h1 : (L ^ (1 / (α - 1))) ^ (α - 1) ≤ (k₁ : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hk₁_ge hp_pos.le
        rwa [← Real.rpow_mul hL_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hlog_le : Real.log (alphaGtOneBound α β / c ^ 2) / (β * α) ≤ (k₁ : ℝ) ^ (α - 1) :=
        (le_max_right _ _).trans hpow_ge
      have hmul_ge : Real.log (alphaGtOneBound α β / c ^ 2) ≤ (k₁ : ℝ) ^ (α - 1) * (β * α) :=
        (div_le_iff₀ (show 0 < β * α by positivity)).mp hlog_le
      have hM_pos : 0 < alphaGtOneBound α β := by rw [alphaGtOneBound_def]; positivity
      have hexp_le : Real.exp (-β * α * (k₁ : ℝ) ^ (α - 1)) ≤
          Real.exp (-Real.log (alphaGtOneBound α β / c ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (div_pos hM_pos (by positivity)), inv_div] at hexp_le
      calc
        Real.exp (-β * α * (k₁ : ℝ) ^ (α - 1)) * alphaGtOneBound α β
          ≤ (c ^ 2 / alphaGtOneBound α β) * alphaGtOneBound α β :=
            mul_le_mul_of_nonneg_right hexp_le hM_pos.le
        _ = c ^ 2 := div_mul_cancel₀ _ hM_pos.ne'
    have hup : ∀ (u : Fin n) (m : ℕ) (hm : u.val + (k₁ + m) < n),
        mallowsMarginal n α β u ⟨u.val + (k₁ + m), hm⟩ ≤ (c ^ 2) ^ m := by
      intro u m
      induction m with
      | zero =>
        intro hm
        simpa using mallowsMarginal_le_one n α β u ⟨u.val + k₁, hm⟩
      | succ s ih =>
        intro hm
        let js : Fin n := ⟨u.val + (k₁ + s), by omega⟩
        let js1 : Fin n := ⟨u.val + (k₁ + (s + 1)), hm⟩
        have hrat := mallowsMarginal_ratio_le_of_one_lt_alpha hα_gt hβ
          (show u ≤ js by rw [Fin.le_def]; dsimp [js]; omega)
          (show js1.val = js.val + 1 by dsimp [js, js1]; omega)
          (show k₁ ≤ js.val - u.val by dsimp [js]; omega)
        rw [div_le_iff₀ (mallowsMarginal_pos n α β u js)] at hrat
        calc
          mallowsMarginal n α β u js1
            ≤ Real.exp (-β * α * (k₁ : ℝ) ^ (α - 1)) * alphaGtOneBound α β *
                mallowsMarginal n α β u js := hrat
          _ ≤ c ^ 2 * (c ^ 2) ^ s :=
            mul_le_mul hk₁_step (ih (by omega)) (mallowsMarginal_nonneg n α β u js) (by positivity)
          _ = (c ^ 2) ^ (s + 1) := by ring
    rcases le_total i.val j.val with hij | hji
    · set d := j.val - i.val
      have hd_eq : Int.natAbs ((j : ℤ) - (i : ℤ)) = d := by omega
      rw [hd_eq] at hk ⊢
      have hj_eq : j = ⟨i.val + (k₁ + (d - k₁)), by omega⟩ := Fin.ext (by dsimp [d]; omega)
      rw [hj_eq]
      calc
        mallowsMarginal n α β i ⟨i.val + (k₁ + (d - k₁)), _⟩
          ≤ (c ^ 2) ^ (d - k₁) := hup i (d - k₁) (by omega)
        _ = c ^ (2 * (d - k₁)) := by rw [← pow_mul]
        _ ≤ c ^ d := pow_le_pow_of_le_one hc_pos.le hc_lt.le (by omega)
    · rw [mallowsMarginal_comm]
      set d := i.val - j.val
      have hd_eq : Int.natAbs ((j : ℤ) - (i : ℤ)) = d := by omega
      rw [hd_eq] at hk ⊢
      have hi_eq : i = ⟨j.val + (k₁ + (d - k₁)), by omega⟩ := Fin.ext (by dsimp [d]; omega)
      rw [hi_eq]
      calc
        mallowsMarginal n α β j ⟨j.val + (k₁ + (d - k₁)), _⟩
          ≤ (c ^ 2) ^ (d - k₁) := hup j (d - k₁) (by omega)
        _ = c ^ (2 * (d - k₁)) := by rw [← pow_mul]
        _ ≤ c ^ d := pow_le_pow_of_le_one hc_pos.le hc_lt.le (by omega)

/-- Unified exponential marginal decay theorem: for every $\alpha \ge 1$ and $\beta > 0$, there
exist $k_0 \in \mathbb{N}$ and $c \in (0, 1)$ independent of $n$ (with
$c = \mathrm{marginalDecayRate}\, \alpha\, \beta$ strictly antitone in $\alpha$ and $\beta$, and
$k_0 = 0, c = \frac{2 e^{-2\beta}}{1 + e^{-4\beta}}$ at $\alpha = 1$) such that
$P_n(i, j) \le c^{|j - i|}$ whenever $|j - i| \ge k_0$. -/
theorem exists_marginal_exponential_decay {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) :
    ∃ (k₀ : ℕ) (c : ℝ),
      0 < c ∧ c < 1 ∧
      c = marginalDecayRate α β ∧
      (α = 1 → k₀ = 0 ∧ c = 2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) ∧
      ∀ (n : ℕ) (i j : Fin n),
        k₀ ≤ Int.natAbs ((j : ℤ) - (i : ℤ)) →
          mallowsMarginal n α β i j ≤ c ^ Int.natAbs ((j : ℤ) - (i : ℤ)) :=
  ⟨marginalDecayThreshold α β, marginalDecayRate α β,
    marginalDecayRate_pos α β,
    marginalDecayRate_lt_one (by linarith) hβ,
    rfl,
    fun h1 ↦ by subst h1; simp [marginalDecayRate_def],
    fun _ _ _ hk ↦ mallowsMarginal_le_marginalDecayRate_pow hα hβ hk⟩

end Papers.arxiv_2507_08108

end
