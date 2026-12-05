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

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import «Papers».arxiv_2507_08108.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.StrongLaw

/-!
# Population Optimality and Consistency of Central Ranking Estimation (`arXiv:2507.08108v1`)

This module formalizes population optimality and strong consistency of the central ranking estimator
$\hat{\sigma}_m \in \arg\min_{\sigma \in S_n} \sum_{l=1}^m d_{\tilde{\alpha}}(\pi^{(l)}, \sigma)$
in the $L_{\alpha_0}$-Mallows model under standard Lean axioms (`CentralRankingBounds` formalizes
the finite-sample Hoeffding bound and boundary counterexamples):

1. **Inversion-swap decrease and unique population minimizer**: monotonicity of `mallowsPowerDiff`,
   stochastic dominance of rank marginals (`mallowsMeasure_real_lt_of_lt`), inversion-swap decrease
   (`expectedMallowsDist_swap_lt_of_inversion`), and uniqueness of $\sigma_0$ as global minimizer
   (`expectedMallowsDist_one_sub_ge`, `expectedMallowsDist_lt_of_ne`,
   `argmin_expectedMallowsDist_eq_singleton`).
2. **Almost-sure and in-probability consistency**: via Etemadi's strong law of large numbers,
   $\hat{\sigma}_m = \sigma_0$ eventually a.s. (`eventually_centralRanking_eq_ae`), hence converges
   a.s. (`tendsto_centralRanking_ae`) and in probability
   (`tendsto_measureReal_centralRanking_ne_zero`, `tendsto_step1CentralRanking_ae_and_prob`).

## Main declarations

* `Papers.arxiv_2507_08108.mallowsPowerDiff`, `monotone_mallowsPowerDiff`,
  `mallowsDist_swap_right_sub`, `mallowsMeasure_real_lt_of_lt`, `expectedMallowsDist`,
  `expectedMallowsDist_swap_lt_of_inversion`, `expectedMallowsDist_one_sub_ge`,
  `expectedMallowsDist_lt_of_ne`, `argmin_expectedMallowsDist_eq_singleton`.
* `Papers.arxiv_2507_08108.integrable_mallowsMeasure`, `eventually_centralRanking_eq_ae`,
  `tendsto_centralRanking_ae`, `tendsto_measureReal_centralRanking_ne_zero`,
  `tendsto_step1CentralRanking_ae_and_prob`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex` (`\label{lm:unqiue minimizer}`, lines 40–50) & `text/appendix.tex`
  (lines 178–306): inversion-swap decrease and unique population minimizer.
* `text/mle.tex` (`\label{lm:unqiue minimizer}`, `\label{thm:main_mle}`(1), lines 40–47, 132–137)
  & `text/appendix.tex` (lines 308–352): almost-sure and in-probability consistency.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Inversion-Swap Decrease and Unique Population Minimizer -/

/-- Coordinate power-difference function $D_{\gamma, s, t}(x) = |x - s|^\gamma - |x - t|^\gamma$. -/
noncomputable def mallowsPowerDiff (γ s t x : ℝ) : ℝ := |x - s| ^ γ - |x - t| ^ γ

/-- Definitional unfolding of `mallowsPowerDiff`. -/
theorem mallowsPowerDiff_def (γ s t x : ℝ) :
    mallowsPowerDiff γ s t x = |x - s| ^ γ - |x - t| ^ γ := rfl

private lemma rpow_add_sub_rpow_le {γ u v h : ℝ} (hγ : 1 ≤ γ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hh : 0 ≤ h) : (u + h) ^ γ - u ^ γ ≤ (v + h) ^ γ - v ^ γ := by
  rcases eq_or_lt_of_le huv with rfl | huv'
  · exact le_rfl
  rcases eq_or_lt_of_le hh with rfl | hh'
  · simp
  have hS : 0 < v - u + h := by linarith
  have hconv := convexOn_rpow hγ
  have ha : u ∈ Set.Ici (0 : ℝ) := hu
  have hb : v + h ∈ Set.Ici (0 : ℝ) := by change 0 ≤ v + h; linarith
  have hθ0 : 0 ≤ (v - u) / (v - u + h) := div_nonneg (by linarith) hS.le
  have hθ1 : 0 ≤ h / (v - u + h) := div_nonneg hh'.le hS.le
  have hsum1 : (v - u) / (v - u + h) + h / (v - u + h) = 1 := by rw [← add_div, div_self hS.ne']
  have hc1 := hconv.2 ha hb hθ0 hθ1 hsum1
  have hc2 := hconv.2 ha hb hθ1 hθ0 (by linarith)
  simp only [smul_eq_mul] at hc1 hc2
  rw [show (v - u) / (v - u + h) * u + h / (v - u + h) * (v + h) = u + h by
    field_simp [hS.ne']; ring] at hc1
  rw [show h / (v - u + h) * u + (v - u) / (v - u + h) * (v + h) = v by
    field_simp [hS.ne']; ring] at hc2
  have hadd : ((v - u) / (v - u + h) * u ^ γ + h / (v - u + h) * (v + h) ^ γ) +
      (h / (v - u + h) * u ^ γ + (v - u) / (v - u + h) * (v + h) ^ γ) = u ^ γ + (v + h) ^ γ := by
    linear_combination u ^ γ * hsum1 + (v + h) ^ γ * hsum1
  linarith

/-- For $\gamma > 0$, `mallowsPowerDiff γ s t` is strictly increasing on $[s, t]$. -/
theorem strictMonoOn_mallowsPowerDiff_Icc {γ s t : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (mallowsPowerDiff γ s t) (Set.Icc s t) := by
  intro x hx y hy hxy
  rw [mallowsPowerDiff_def, mallowsPowerDiff_def,
    abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub,
    abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
  linarith [Real.rpow_lt_rpow (sub_nonneg.mpr hx.1) (by linarith : x - s < y - s) hγ,
    Real.rpow_lt_rpow (sub_nonneg.mpr hy.2) (by linarith : t - y < t - x) hγ]

private lemma monotoneOn_mallowsPowerDiff_Ici {γ s t : ℝ} (hγ : 1 ≤ γ) (hst : s < t) :
    MonotoneOn (mallowsPowerDiff γ s t) (Set.Ici t) := by
  intro x hx y hy hxy
  rw [mallowsPowerDiff_def, mallowsPowerDiff_def,
    abs_of_nonneg (by linarith [Set.mem_Ici.mp hx]), abs_of_nonneg (sub_nonneg.mpr hx),
    abs_of_nonneg (by linarith [Set.mem_Ici.mp hy]), abs_of_nonneg (sub_nonneg.mpr hy)]
  have h := rpow_add_sub_rpow_le hγ (u := x - t) (v := y - t) (h := t - s)
    (sub_nonneg.mpr hx) (by linarith) (by linarith)
  rw [show x - t + (t - s) = x - s by ring, show y - t + (t - s) = y - s by ring] at h
  linarith

private lemma monotoneOn_mallowsPowerDiff_Iic {γ s t : ℝ} (hγ : 1 ≤ γ) (hst : s < t) :
    MonotoneOn (mallowsPowerDiff γ s t) (Set.Iic s) := by
  intro x hx y hy hxy
  have h := monotoneOn_mallowsPowerDiff_Ici hγ (neg_lt_neg hst)
    (show -s ≤ -y from neg_le_neg hy) (show -s ≤ -x from neg_le_neg hx) (neg_le_neg hxy)
  have hsym : ∀ z : ℝ, mallowsPowerDiff γ (-t) (-s) (-z) = -mallowsPowerDiff γ s t z := fun z ↦ by
    simp only [mallowsPowerDiff_def, sub_neg_eq_add]
    rw [show -z + t = -(z - t) by ring, show -z + s = -(z - s) by ring, abs_neg, abs_neg]; ring
  rw [hsym, hsym] at h; linarith

/-- For $\gamma \ge 1$ and $s < t$, `mallowsPowerDiff γ s t` is monotone on all of $\mathbb{R}$. -/
theorem monotone_mallowsPowerDiff {γ s t : ℝ} (hγ : 1 ≤ γ) (hst : s < t) :
    Monotone (mallowsPowerDiff γ s t) := by
  have hIic := monotoneOn_mallowsPowerDiff_Iic hγ hst
  have hIcc := (strictMonoOn_mallowsPowerDiff_Icc (γ := γ) (s := s) (t := t)
    (by linarith)).monotoneOn
  have hIci := monotoneOn_mallowsPowerDiff_Ici hγ hst
  intro x y hxy
  rcases le_total y s with hys | hsy
  · exact hIic (hxy.trans hys) hys hxy
  · rcases le_total x s with hxs | hsx
    · have h1 := hIic hxs le_rfl hxs
      rcases le_total y t with hyt | hty
      · exact h1.trans (hIcc ⟨le_rfl, hst.le⟩ ⟨hsy, hyt⟩ hsy)
      · exact h1.trans ((hIcc ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le).trans
          (hIci le_rfl hty hty))
    · rcases le_total y t with hyt | hty
      · exact hIcc ⟨hsx, hxy.trans hyt⟩ ⟨hsy, hyt⟩ hxy
      · rcases le_total x t with hxt | htx
        · exact (hIcc ⟨hsx, hxt⟩ ⟨hst.le, le_rfl⟩ hxt).trans (hIci le_rfl hty hty)
        · exact hIci htx hty hxy

/-- For $\gamma > 0$ and $s < t$, $D_{\gamma, s, t}(s) < D_{\gamma, s, t}(t)$. -/
theorem mallowsPowerDiff_lt_self {γ s t : ℝ} (hγ : 0 < γ) (hst : s < t) :
    mallowsPowerDiff γ s t s < mallowsPowerDiff γ s t t :=
  strictMonoOn_mallowsPowerDiff_Icc hγ ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst

/-- For $\gamma > 0$, $s \le x - 1$, and $x \le t$,
$D_{\gamma, s, t}(x - 1) < D_{\gamma, s, t}(x)$. -/
theorem mallowsPowerDiff_sub_one_lt {γ s t x : ℝ} (hγ : 0 < γ)
    (hsx : s ≤ x - 1) (hxt : x ≤ t) :
    mallowsPowerDiff γ s t (x - 1) < mallowsPowerDiff γ s t x :=
  strictMonoOn_mallowsPowerDiff_Icc hγ ⟨hsx, by linarith⟩ ⟨by linarith, hxt⟩ (by linarith)

/-- Change in $L_\gamma$ ranking distance when right-multiplying $\sigma$ by `Equiv.swap k i`. -/
theorem mallowsDist_swap_right_sub {n : ℕ} (γ : ℝ) (π σ : Equiv.Perm (Fin n))
    {k i : Fin n} (hki : k ≠ i) :
    mallowsDist γ π (σ * Equiv.swap k i) - mallowsDist γ π σ =
      mallowsPowerDiff γ (σ k : ℝ) (σ i : ℝ) (π i : ℝ) -
        mallowsPowerDiff γ (σ k : ℝ) (σ i : ℝ) (π k : ℝ) := by
  rw [mallowsDist_def, mallowsDist_def, ← Finset.sum_sub_distrib]
  have hsub : ∀ u ∈ (Finset.univ \ {k, i} : Finset (Fin n)),
      mallowsCoordDist γ (π u) ((σ * Equiv.swap k i) u) - mallowsCoordDist γ (π u) (σ u) = 0 := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu.2.1 hu.2.2, sub_self]
  have huniv : (Finset.univ : Finset (Fin n)) = insert k (insert i (Finset.univ \ {k, i})) := by
    ext u; by_cases huk : u = k <;> by_cases hui : u = i <;> simp [huk, hui]
  rw [huniv, Finset.sum_insert (by simp [hki]), Finset.sum_insert (by simp),
    Finset.sum_eq_zero hsub, add_zero]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    mallowsCoordDist_def, coordAbsDiff_def, mallowsPowerDiff_def]; ring

private lemma mallowsMeasure_real_eq_sum_indicator (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n))
    (S : Set (Equiv.Perm (Fin n))) :
    (mallowsMeasure n α β σ).real S =
      ∑ π : Equiv.Perm (Fin n),
        (mallowsWeight α β π σ / mallowsPartition n α β σ) * S.indicator 1 π := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_mallowsMeasure]

private lemma mallowsDist_mul_swap_one_sub {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n))
    {k i : Fin n} (hki : k ≠ i) :
    mallowsDist γ (π * Equiv.swap k i) 1 - mallowsDist γ π 1 =
      mallowsPowerDiff γ (k : ℝ) (i : ℝ) (π i : ℝ) -
        mallowsPowerDiff γ (k : ℝ) (i : ℝ) (π k : ℝ) := by
  have h1 : mallowsDist γ (π * Equiv.swap k i) 1 = mallowsDist γ π (1 * Equiv.swap k i) := by
    rw [← mallowsDist_mul_right γ (π * Equiv.swap k i) 1 (Equiv.swap k i), mul_assoc,
      Equiv.swap_mul_self, mul_one]
  rw [h1]; simpa using mallowsDist_swap_right_sub γ π 1 hki

private def permMapPair {n : ℕ} (k i a b : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap (Equiv.swap k a i) b * Equiv.swap k a

private lemma permMapPair_apply_first {n : ℕ} {k i a b : Fin n} (hki : k ≠ i) (hab : a ≠ b) :
    permMapPair k i a b k = a := by
  have hne : a ≠ Equiv.swap k a i := fun h ↦
    hki ((Equiv.swap k a).injective ((Equiv.swap_apply_left k a).trans h))
  simp [permMapPair, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hab]

private lemma permMapPair_apply_second {n : ℕ} (k i a b : Fin n) : permMapPair k i a b i = b := by
  simp [permMapPair, Equiv.Perm.mul_apply]

private lemma mallowsPartition_le_factorial {n : ℕ} {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (α₀ : ℝ) (σ : Equiv.Perm (Fin n)) :
    mallowsPartition n α₀ β₀ σ ≤ (Nat.factorial n : ℝ) := by
  rw [mallowsPartition_def]
  calc ∑ π : Equiv.Perm (Fin n), mallowsWeight α₀ β₀ π σ
      ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_le_sum fun π _ ↦ by
        rw [mallowsWeight_def, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₀) (mallowsDist_nonneg α₀ π σ)
    _ = (Nat.factorial n : ℝ) := by simp [Fintype.card_perm]

private lemma gap_unit_pos (n : ℕ) (α₀ : ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    0 < (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
      (Nat.factorial n : ℝ) := by
  have hexp : Real.exp (-2 * β₀) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma rank_prob_diff_ge {n : ℕ} {α₀ β₀ : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀)
    {k i j : Fin n} (hki : k < i) (hj : 0 < j.val) :
    (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      (mallowsMeasure n α₀ β₀ 1).real {π | π k < j} -
        (mallowsMeasure n α₀ β₀ 1).real {π | π i < j} := by
  have hn2 : 2 ≤ n := by have := k.isLt; have := i.isLt; omega
  let p : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1
  let f : Equiv.Perm (Fin n) → ℝ := fun π ↦
    ({σ : Equiv.Perm (Fin n) | σ k < j}.indicator 1 π) -
      ({σ : Equiv.Perm (Fin n) | σ i < j}.indicator 1 π)
  let τ : Equiv.Perm (Fin n) := Equiv.swap k i
  have hLHS : (mallowsMeasure n α₀ β₀ 1).real {π | π k < j} -
      (mallowsMeasure n α₀ β₀ 1).real {π | π i < j} = ∑ π : Equiv.Perm (Fin n), p π * f π := by
    rw [mallowsMeasure_real_eq_sum_indicator, mallowsMeasure_real_eq_sum_indicator,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  have hf_swap : ∀ π : Equiv.Perm (Fin n), f (π * τ) = -f π := fun π ↦ by
    simp only [f, τ, Set.indicator, Set.mem_ofPred_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Pi.one_apply]; ring
  have havg : ∑ π : Equiv.Perm (Fin n), p π * f π =
      (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n), (p π - p (π * τ)) * f π := by
    have hcomp := (Equiv.sum_comp (Equiv.mulRight τ) fun π ↦ p π * f π).symm
    have hneg : ∑ π : Equiv.Perm (Fin n), p (π * τ) * f (π * τ) =
        -∑ π : Equiv.Perm (Fin n), p (π * τ) * f π := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hf_swap, mul_neg]
    have hsum : (2 : ℝ) * ∑ π : Equiv.Perm (Fin n), p π * f π =
        ∑ π : Equiv.Perm (Fin n), (p π - p (π * τ)) * f π := by
      conv_lhs => rw [two_mul]; rhs; rw [hcomp]; simp only [Equiv.coe_mulRight]; rw [hneg]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hp_le_of_lt : ∀ π : Equiv.Perm (Fin n), π k < π i → p (π * τ) ≤ p π := fun π hlt ↦ by
    have hm := monotone_mallowsPowerDiff hα₀ (by exact_mod_cast hki : (k : ℝ) < (i : ℝ))
      (by exact_mod_cast hlt.le : (π k : ℝ) ≤ (π i : ℝ))
    have hd : mallowsDist α₀ π 1 ≤ mallowsDist α₀ (π * τ) 1 := by
      linarith [mallowsDist_mul_swap_one_sub α₀ π hki.ne]
    exact div_le_div_of_nonneg_right
      (by rw [mallowsWeight_def, mallowsWeight_def, Real.exp_le_exp]; nlinarith)
      (mallowsPartition_pos n α₀ β₀ 1).le
  have hterm_nonneg : ∀ π : Equiv.Perm (Fin n), 0 ≤ (p π - p (π * τ)) * f π := fun π ↦ by
    by_cases h1 : π k < j <;> by_cases h2 : π i < j
    · simp [f, Set.indicator, h1, h2]
    · rw [show f π = 1 by simp [f, Set.indicator, h1, h2], mul_one, sub_nonneg]
      exact hp_le_of_lt π (h1.trans_le (not_lt.mp h2))
    · have hp' := hp_le_of_lt (π * τ)
        (by simpa [τ, Equiv.Perm.mul_apply] using h2.trans_le (not_lt.mp h1))
      rw [show π * τ * τ = π by simp [τ, mul_assoc]] at hp'
      rw [show f π = -1 by simp [f, Set.indicator, h1, h2]]; linarith
    · simp [f, Set.indicator, h1, h2]
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨n - 1, by omega⟩
  have ha : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]; omega
  let π₀ : Equiv.Perm (Fin n) := permMapPair k i a₀ a₁
  have hπ₀k : π₀ k = a₀ := permMapPair_apply_first hki.ne ha
  have hπ₀i : π₀ i = a₁ := permMapPair_apply_second k i a₀ a₁
  have hπ₀_ne : π₀ ≠ π₀ * τ := fun heq ↦ by
    have happ := congrArg (· k) heq; simp [τ, Equiv.Perm.mul_apply, hπ₀k, hπ₀i, ha] at happ
  have hfπ₀ : f π₀ = 1 := by
    have hklt : π₀ k < j := by rw [hπ₀k]; exact hj
    have hilt : ¬(π₀ i < j) := by rw [hπ₀i]; simp [a₁, Fin.lt_def]; omega
    simp [f, Set.indicator, hklt, hilt]
  have htwo : p π₀ - p (π₀ * τ) ≤
      (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n), (p π - p (π * τ)) * f π := by
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({π₀, π₀ * τ} : Finset (Equiv.Perm (Fin n)))) fun π _ _ ↦ hterm_nonneg π
    rw [Finset.sum_pair hπ₀_ne, hfπ₀, mul_one, show (p (π₀ * τ) - p (π₀ * τ * τ)) * f (π₀ * τ) =
      p π₀ - p (π₀ * τ) by rw [show π₀ * τ * τ = π₀ by simp [τ, mul_assoc], hf_swap, hfπ₀]; ring]
      at hpair
    linarith
  have hd_diff : 2 ≤ mallowsDist α₀ (π₀ * τ) 1 - mallowsDist α₀ π₀ 1 := by
    have hsub := mallowsDist_mul_swap_one_sub α₀ π₀ hki.ne
    have hmono := monotone_mallowsPowerDiff hα₀ (by exact_mod_cast hki : (k : ℝ) < (i : ℝ))
    have hlo : mallowsPowerDiff α₀ (k : ℝ) (i : ℝ) (π₀ k : ℝ) ≤
        mallowsPowerDiff α₀ (k : ℝ) (i : ℝ) (k : ℝ) := hmono (by rw [hπ₀k]; simp [a₀])
    have hhi : mallowsPowerDiff α₀ (k : ℝ) (i : ℝ) (i : ℝ) ≤
        mallowsPowerDiff α₀ (k : ℝ) (i : ℝ) (π₀ i : ℝ) :=
      hmono (by rw [hπ₀i]; exact_mod_cast Nat.le_sub_one_of_lt i.isLt)
    have hki1 : (1 : ℝ) ≤ (i : ℝ) - (k : ℝ) := by
      have : (k.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hki
      linarith
    have hrpow1 : (1 : ℝ) ≤ ((i : ℝ) - (k : ℝ)) ^ α₀ := by
      simpa using Real.rpow_le_rpow zero_le_one hki1 (by linarith : 0 ≤ α₀)
    have hDk : mallowsPowerDiff α₀ (k : ℝ) (i : ℝ) (k : ℝ) = -(((i : ℝ) - (k : ℝ)) ^ α₀) := by
      rw [mallowsPowerDiff_def, sub_self, abs_zero, Real.zero_rpow (by linarith), zero_sub,
        abs_of_nonpos (by linarith), neg_sub]
    have hDi : mallowsPowerDiff α₀ (k : ℝ) (i : ℝ) (i : ℝ) = ((i : ℝ) - (k : ℝ)) ^ α₀ := by
      rw [mallowsPowerDiff_def, sub_self, abs_zero, Real.zero_rpow (by linarith), sub_zero,
        abs_of_nonneg (by linarith)]
    linarith
  have hp_diff : (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
      (Nat.factorial n : ℝ) ≤ p π₀ - p (π₀ * τ) := by
    have hw_ratio : mallowsWeight α₀ β₀ (π₀ * τ) 1 ≤
        Real.exp (-2 * β₀) * mallowsWeight α₀ β₀ π₀ 1 := by
      rw [mallowsWeight_def, mallowsWeight_def, ← Real.exp_add, Real.exp_le_exp]; nlinarith
    have hw_lo : Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) ≤ mallowsWeight α₀ β₀ π₀ 1 := by
      rw [mallowsWeight_def, Real.exp_le_exp]
      nlinarith [mallowsDist_le_rpow_add_one (by linarith : (0 : ℝ) ≤ α₀) π₀ 1]
    have hexp_lt : Real.exp (-2 * β₀) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hZ_pos := mallowsPartition_pos n α₀ β₀ 1
    calc (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ)
        ≤ (1 - Real.exp (-2 * β₀)) * mallowsWeight α₀ β₀ π₀ 1 / (Nat.factorial n : ℝ) := by gcongr
      _ ≤ (1 - Real.exp (-2 * β₀)) * mallowsWeight α₀ β₀ π₀ 1 / mallowsPartition n α₀ β₀ 1 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by linarith) (mallowsWeight_nonneg α₀ β₀ π₀ 1)) hZ_pos
            (mallowsPartition_le_factorial hβ₀.le α₀ 1)
      _ ≤ (mallowsWeight α₀ β₀ π₀ 1 - mallowsWeight α₀ β₀ (π₀ * τ) 1) /
            mallowsPartition n α₀ β₀ 1 := div_le_div_of_nonneg_right (by linarith) hZ_pos.le
      _ = p π₀ - p (π₀ * τ) := sub_div _ _ _
  rw [hLHS, havg]; exact hp_diff.trans htwo

/-- Strict stochastic dominance of rank marginals under `mallowsMeasure n α₀ β₀ 1` for
$\alpha_0 \ge 1$, $\beta_0 > 0$, $k < i$, and $0 < j.\mathrm{val}$. -/
theorem mallowsMeasure_real_lt_of_lt {n : ℕ} {α₀ β₀ : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀)
    {k i j : Fin n} (hki : k < i) (hj : 0 < j.val) :
    (mallowsMeasure n α₀ β₀ 1).real {π | π i < j} <
      (mallowsMeasure n α₀ β₀ 1).real {π | π k < j} := by
  linarith [rank_prob_diff_ge hα₀ hβ₀ hki hj, gap_unit_pos n α₀ hβ₀]

/-- Expected $L_{\tilde{\alpha}}$ ranking distance under `mallowsMeasure n α₀ β₀ σ₀`. -/
noncomputable def expectedMallowsDist (n : ℕ) (α₀ β₀ α' : ℝ) (σ₀ σ : Equiv.Perm (Fin n)) : ℝ :=
  ∫ π, mallowsDist α' π σ ∂mallowsMeasure n α₀ β₀ σ₀

/-- Definitional unfolding of `expectedMallowsDist`. -/
theorem expectedMallowsDist_def (n : ℕ) (α₀ β₀ α' : ℝ) (σ₀ σ : Equiv.Perm (Fin n)) :
    expectedMallowsDist n α₀ β₀ α' σ₀ σ = ∫ π, mallowsDist α' π σ ∂mallowsMeasure n α₀ β₀ σ₀ :=
  rfl

/-- Right-invariance normalization reducing `expectedMallowsDist` at $\sigma_0$ to `1`. -/
theorem expectedMallowsDist_eq_one (n : ℕ) (α₀ β₀ α' : ℝ) (σ₀ σ : Equiv.Perm (Fin n)) :
    expectedMallowsDist n α₀ β₀ α' σ₀ σ = expectedMallowsDist n α₀ β₀ α' 1 (σ * σ₀⁻¹) := by
  rw [expectedMallowsDist_def, expectedMallowsDist_def,
    ← integral_mallowsMeasure_eq_one n α₀ β₀ σ₀ (fun π ↦ mallowsDist α' π (σ * σ₀⁻¹))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π ↦ ?_)
  dsimp only; rw [← mallowsDist_mul_right α' (π * σ₀⁻¹) (σ * σ₀⁻¹) σ₀, inv_mul_cancel_right,
    inv_mul_cancel_right]

private lemma fin_telescope_diff {n : ℕ} (D : ℝ → ℝ) (a b : Fin n) :
    D (b : ℝ) - D (a : ℝ) =
      ∑ r ∈ Finset.range (n - 1),
        (D ((r + 1 : ℕ) : ℝ) - D (r : ℝ)) *
          ((if a.val ≤ r then (1 : ℝ) else 0) - (if b.val ≤ r then (1 : ℝ) else 0)) := by
  have hsingle : ∀ x : Fin n, D (x : ℝ) - D 0 =
      ∑ r ∈ Finset.range (n - 1),
        (D ((r + 1 : ℕ) : ℝ) - D (r : ℝ)) * (if r < x.val then (1 : ℝ) else 0) := fun x ↦ by
    have hrange := Finset.sum_range_sub (fun m : ℕ ↦ D (m : ℝ)) x.val
    rw [Nat.cast_zero] at hrange; rw [← hrange]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext r; simp only [Finset.mem_range, Finset.mem_filter]; have := x.isLt; omega
  rw [show D (b : ℝ) - D (a : ℝ) = (D (b : ℝ) - D 0) - (D (a : ℝ) - D 0) by ring,
    hsingle b, hsingle a, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_sub]; congr 1
  by_cases ha : a.val ≤ r <;> by_cases hb : b.val ≤ r <;> simp [ha, hb, not_le.mp, not_lt_of_ge]

private lemma expectedMallowsDist_swap_diff_ge {n : ℕ} {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ : Equiv.Perm (Fin n)) {k i : Fin n} (hki : k < i) (hinv : σ i < σ k) :
    2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      expectedMallowsDist n α₀ β₀ α' 1 σ -
        expectedMallowsDist n α₀ β₀ α' 1 (σ * Equiv.swap k i) := by
  let s : Fin n := σ i
  let t : Fin n := σ k
  have hst : (s : ℝ) < (t : ℝ) := by exact_mod_cast hinv
  let D : ℝ → ℝ := mallowsPowerDiff α' (s : ℝ) (t : ℝ)
  have hdiff_pt : ∀ π : Equiv.Perm (Fin n),
      mallowsDist α' π σ - mallowsDist α' π (σ * Equiv.swap k i) =
        D (π i : ℝ) - D (π k : ℝ) := fun π ↦ by
    have h := mallowsDist_swap_right_sub α' π (σ * Equiv.swap k i) hki.ne
    rw [show σ * Equiv.swap k i * Equiv.swap k i = σ by simp [mul_assoc],
      show (σ * Equiv.swap k i) k = s by simp [s, Equiv.Perm.mul_apply],
      show (σ * Equiv.swap k i) i = t by simp [t, Equiv.Perm.mul_apply]] at h
    exact h
  let jOf : ∀ r ∈ Finset.range (n - 1), Fin n := fun r hr ↦
    ⟨r + 1, by rw [Finset.mem_range] at hr; omega⟩
  have hint_eq : expectedMallowsDist n α₀ β₀ α' 1 σ -
      expectedMallowsDist n α₀ β₀ α' 1 (σ * Equiv.swap k i) =
      ∑ r ∈ (Finset.range (n - 1)).attach,
        (D ((r.1 + 1 : ℕ) : ℝ) - D (r.1 : ℝ)) *
          ((mallowsMeasure n α₀ β₀ 1).real {π | π k < jOf r.1 r.2} -
            (mallowsMeasure n α₀ β₀ 1).real {π | π i < jOf r.1 r.2}) := by
    rw [expectedMallowsDist_def, expectedMallowsDist_def, integral_mallowsMeasure,
      integral_mallowsMeasure, ← Finset.sum_sub_distrib]
    have hsum1 : ∑ π : Equiv.Perm (Fin n),
        (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1 * mallowsDist α' π σ -
          mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1 *
            mallowsDist α' π (σ * Equiv.swap k i)) =
        ∑ π : Equiv.Perm (Fin n), ∑ r ∈ (Finset.range (n - 1)).attach,
          (D ((r.1 + 1 : ℕ) : ℝ) - D (r.1 : ℝ)) *
            ((mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1) *
              ((if (π k).val ≤ r.1 then (1 : ℝ) else 0) -
                (if (π i).val ≤ r.1 then (1 : ℝ) else 0))) := by
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [← mul_sub, hdiff_pt π, fin_telescope_diff D (π k) (π i), ← Finset.sum_attach,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [mallowsMeasure_real_eq_sum_indicator, mallowsMeasure_real_eq_sum_indicator,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hk_iff : π k < jOf r.1 r.2 ↔ (π k).val ≤ r.1 := by simp [jOf, Fin.lt_def]
    have hi_iff : π i < jOf r.1 r.2 ↔ (π i).val ≤ r.1 := by simp [jOf, Fin.lt_def]
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, hk_iff, hi_iff, mul_sub, mul_ite,
      mul_one, mul_zero]
  rw [hint_eq]
  have hmono := monotone_mallowsPowerDiff hα' hst
  have hterm_nonneg : ∀ r ∈ (Finset.range (n - 1)).attach,
      0 ≤ (D ((r.1 + 1 : ℕ) : ℝ) - D (r.1 : ℝ)) *
        ((mallowsMeasure n α₀ β₀ 1).real {π | π k < jOf r.1 r.2} -
          (mallowsMeasure n α₀ β₀ 1).real {π | π i < jOf r.1 r.2}) := fun r _ ↦
    mul_nonneg (sub_nonneg.mpr (hmono (by exact_mod_cast Nat.le_succ r.1)))
      (sub_nonneg.mpr (mallowsMeasure_real_lt_of_lt hα₀ hβ₀ hki (by simp [jOf])).le)
  have ht_pos : 0 < t.val := Nat.zero_lt_of_lt hinv
  let r₀ : {x // x ∈ Finset.range (n - 1)} :=
    ⟨t.val - 1, by rw [Finset.mem_range]; have := t.isLt; omega⟩
  have hr₀_succ : r₀.1 + 1 = t.val := by simp [r₀]; omega
  have hj₀_eq : jOf r₀.1 r₀.2 = t := by ext; exact hr₀_succ
  have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_attach _ r₀)
  have hDt : 2 ≤ D ((r₀.1 + 1 : ℕ) : ℝ) - D (r₀.1 : ℝ) := by
    have hsr : (s : ℝ) ≤ (r₀.1 : ℝ) := by
      have : s.val ≤ t.val - 1 := by have : s.val < t.val := hinv; omega
      exact_mod_cast this
    have hr1 : ((r₀.1 + 1 : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast hr₀_succ
    have hr0 : (r₀.1 : ℝ) = (t : ℝ) - 1 := by linarith [Nat.cast_add_one (R := ℝ) r₀.1]
    have hD1 : D ((r₀.1 + 1 : ℕ) : ℝ) = ((t : ℝ) - (s : ℝ)) ^ α' := by
      rw [hr1]; simp [D, mallowsPowerDiff_def, abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - (s : ℝ)),
        Real.zero_rpow (by linarith : α' ≠ 0)]
    have hD2 : D (r₀.1 : ℝ) = ((t : ℝ) - 1 - (s : ℝ)) ^ α' - 1 := by
      rw [hr0]; simp only [D, mallowsPowerDiff_def,
        abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - 1 - (s : ℝ))]
      have habs : |(t : ℝ) - 1 - (t : ℝ)| = 1 := by ring_nf; simp
      rw [habs, Real.one_rpow]
    have hstep := rpow_add_sub_rpow_le hα' (u := 0) (v := (t : ℝ) - 1 - (s : ℝ)) (h := 1)
      le_rfl (by linarith) zero_le_one
    rw [zero_add, Real.one_rpow, Real.zero_rpow (by linarith),
      show (t : ℝ) - 1 - (s : ℝ) + 1 = (t : ℝ) - (s : ℝ) by ring] at hstep
    linarith
  have hprob : (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
      (Nat.factorial n : ℝ) ≤
      (mallowsMeasure n α₀ β₀ 1).real {π | π k < jOf r₀.1 r₀.2} -
        (mallowsMeasure n α₀ β₀ 1).real {π | π i < jOf r₀.1 r₀.2} := by
    rw [hj₀_eq]; exact rank_prob_diff_ge hα₀ hβ₀ hki ht_pos
  have hmul := mul_le_mul hDt hprob (gap_unit_pos n α₀ hβ₀).le (by linarith)
  rw [show 2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
      (Nat.factorial n : ℝ) =
      2 * ((1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
        (Nat.factorial n : ℝ)) by ring]
  exact hmul.trans hsingle

private lemma two_gap_unit_pos (n : ℕ) (α₀ : ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    0 < 2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
      (Nat.factorial n : ℝ) := by
  linarith [show 2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
    (Nat.factorial n : ℝ) = 2 * ((1 - Real.exp (-2 * β₀)) *
      Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ)) by ring,
    gap_unit_pos n α₀ hβ₀]

/-- Swapping any inverted pair $k < i$ with $\sigma(i) < \sigma(k)$ strictly decreases
`expectedMallowsDist n α₀ β₀ α' 1` when $\alpha_0 \ge 1$, $\beta_0 > 0$, $\tilde{\alpha} \ge 1$. -/
theorem expectedMallowsDist_swap_lt_of_inversion {n : ℕ} {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ : Equiv.Perm (Fin n)) {k i : Fin n} (hki : k < i) (hinv : σ i < σ k) :
    expectedMallowsDist n α₀ β₀ α' 1 (σ * Equiv.swap k i) <
      expectedMallowsDist n α₀ β₀ α' 1 σ := by
  linarith [expectedMallowsDist_swap_diff_ge hα₀ hβ₀ hα' σ hki hinv, two_gap_unit_pos n α₀ hβ₀]

private lemma exists_inversion_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hne : σ ≠ 1) :
    ∃ k i : Fin n, k < i ∧ σ i < σ k := by
  obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.mp hne
  let S : Finset (Fin n) := Finset.univ.filter (fun u ↦ σ u ≠ u)
  have hS : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
  let k : Fin n := S.min' hS
  have hk_ne : σ k ≠ k := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hlt_min : ∀ u : Fin n, u < k → σ u = u := fun u huk ↦ by
    by_contra hnu
    exact not_le_of_gt huk (S.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩))
  have hk_lt_σk : k < σ k := by
    rcases lt_trichotomy (σ k) k with hlt | heq | hgt
    · exact absurd (σ.injective (hlt_min (σ k) hlt)) hk_ne
    · exact absurd heq hk_ne
    · exact hgt
  let i : Fin n := σ⁻¹ k
  have hσi : σ i = k := σ.apply_symm_apply k
  have hki : k < i := by
    rcases lt_trichotomy i k with hlt | heq | hgt
    · exact absurd (hσi.symm.trans (hlt_min i hlt)).symm hlt.ne
    · rw [heq] at hσi; exact absurd hσi hk_ne
    · exact hgt
  exact ⟨k, i, hki, hσi ▸ hk_lt_σk⟩

/-- Quantitative positive lower bound on the expected $L_{\tilde{\alpha}}$ optimality gap between
any $\sigma \ne 1$ and `1` when $\alpha_0 \ge 1$, $\beta_0 > 0$, and $\tilde{\alpha} \ge 1$. -/
theorem expectedMallowsDist_one_sub_ge {n : ℕ} {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    {σ : Equiv.Perm (Fin n)} (hne : σ ≠ 1) :
    2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      expectedMallowsDist n α₀ β₀ α' 1 σ - expectedMallowsDist n α₀ β₀ α' 1 1 := by
  obtain ⟨σ_min, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (expectedMallowsDist n α₀ β₀ α' 1) Finset.univ_nonempty
  have hσ_min : σ_min = 1 := by
    by_contra hne_min
    obtain ⟨k, i, hki, hinv⟩ := exists_inversion_of_ne_one hne_min
    exact not_lt_of_ge (hmin (σ_min * Equiv.swap k i) (Finset.mem_univ _))
      (expectedMallowsDist_swap_lt_of_inversion hα₀ hβ₀ hα' σ_min hki hinv)
  subst hσ_min
  obtain ⟨k, i, hki, hinv⟩ := exists_inversion_of_ne_one hne
  linarith [expectedMallowsDist_swap_diff_ge hα₀ hβ₀ hα' σ hki hinv,
    hmin (σ * Equiv.swap k i) (Finset.mem_univ _)]

/-- For $\alpha_0 \ge 1$, $\beta_0 > 0$, $\tilde{\alpha} \ge 1$, and $\sigma \ne 1$, the identity
ranking achieves strictly smaller expected $L_{\tilde{\alpha}}$ distance than $\sigma$. -/
theorem expectedMallowsDist_one_lt_of_ne {n : ℕ} {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    {σ : Equiv.Perm (Fin n)} (hne : σ ≠ 1) :
    expectedMallowsDist n α₀ β₀ α' 1 1 < expectedMallowsDist n α₀ β₀ α' 1 σ := by
  linarith [expectedMallowsDist_one_sub_ge hα₀ hβ₀ hα' hne, two_gap_unit_pos n α₀ hβ₀]

/-- For $\alpha_0 \ge 1$, $\beta_0 > 0$, $\tilde{\alpha} \ge 1$, and $\sigma \ne \sigma_0$,
$\sigma_0$ achieves strictly smaller expected $L_{\tilde{\alpha}}$ distance than $\sigma$. -/
theorem expectedMallowsDist_lt_of_ne {n : ℕ} {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ₀ : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)} (hne : σ ≠ σ₀) :
    expectedMallowsDist n α₀ β₀ α' σ₀ σ₀ < expectedMallowsDist n α₀ β₀ α' σ₀ σ := by
  rw [expectedMallowsDist_eq_one n α₀ β₀ α' σ₀ σ₀, mul_inv_cancel,
    expectedMallowsDist_eq_one n α₀ β₀ α' σ₀ σ]
  exact expectedMallowsDist_one_lt_of_ne hα₀ hβ₀ hα' (mt mul_inv_eq_one.mp hne)

/-- For all $n \in \mathbb{N}$, $\alpha_0 \ge 1$, $\beta_0 > 0$, $\tilde{\alpha} \ge 1$, and
$\sigma_0 \in S_n$, the global minimizers of expected $L_{\tilde{\alpha}}$ distance equal
$\{\sigma_0\}$. -/
theorem argmin_expectedMallowsDist_eq_singleton (n : ℕ) {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α') (σ₀ : Equiv.Perm (Fin n)) :
    {σ : Equiv.Perm (Fin n) |
      IsMinOn (fun τ ↦ ∫ π, mallowsDist α' π τ ∂mallowsMeasure n α₀ β₀ σ₀) Set.univ σ} =
      {σ₀} := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsMinOn, IsMinFilter,
    Filter.eventually_principal, Set.mem_univ, forall_true_left, ← expectedMallowsDist_def]
  refine ⟨fun hmin ↦ by_contra fun hne ↦ not_lt_of_ge (hmin σ₀)
    (expectedMallowsDist_lt_of_ne hα₀ hβ₀ hα' σ₀ hne), fun hσ τ ↦ ?_⟩
  rcases eq_or_ne τ σ₀ with rfl | hτ
  · rw [hσ]
  · exact hσ ▸ (expectedMallowsDist_lt_of_ne hα₀ hβ₀ hα' σ₀ hτ).le

/-! ### 2. Almost-Sure and In-Probability Consistency of $\hat{\sigma}_m$ -/

/-- Scoped discrete topological space on `Equiv.Perm (Fin n)`. -/
scoped instance instTopologicalSpacePerm (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥

/-- Scoped discrete-topology witness on `Equiv.Perm (Fin n)`. -/
scoped instance instDiscreteTopologyPerm (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩

/-- Every real-valued function on `Equiv.Perm (Fin n)` is integrable under `mallowsMeasure`. -/
theorem integrable_mallowsMeasure {n : ℕ} (α β : ℝ) (σ : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n) → ℝ) : Integrable g (mallowsMeasure n α β σ) :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun π ↦ |g π|)
    (Filter.Eventually.of_forall fun π ↦
      (Real.norm_eq_abs _).trans_le (Finset.le_sup' (fun π ↦ |g π|) (Finset.mem_univ π)))

private lemma slln_mallowsDist_diff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α₀ β₀ : ℝ} (α' : ℝ) {σ₀ : Equiv.Perm (Fin n)} {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂))
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    (τ : Equiv.Perm (Fin n)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ l ∈ Finset.range m,
        (mallowsDist α' (obs l ω) τ - mallowsDist α' (obs l ω) σ₀)) / (m : ℝ)) atTop
      (𝓝 (expectedMallowsDist n α₀ β₀ α' σ₀ τ - expectedMallowsDist n α₀ β₀ α' σ₀ σ₀)) := by
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsDist α' π τ - mallowsDist α' π σ₀
  have hg_meas : Measurable g := Measurable.of_discrete
  have hX_ident_mallows : ∀ l, IdentDistrib (g ∘ obs l) g P (mallowsMeasure n α₀ β₀ σ₀) :=
    fun l ↦ (h_ident l).comp hg_meas
  have hX_ident : ∀ l, IdentDistrib (g ∘ obs l) (g ∘ obs 0) P P :=
    fun l ↦ (hX_ident_mallows l).trans (hX_ident_mallows 0).symm
  have hX_int : Integrable (g ∘ obs 0) P :=
    (hX_ident_mallows 0).integrable_iff.mpr (integrable_mallowsMeasure α₀ β₀ σ₀ g)
  have hX_indep : Pairwise (fun l₁ l₂ ↦ (g ∘ obs l₁) ⟂ᵢ[P] (g ∘ obs l₂)) :=
    fun _ _ hne ↦ (h_indep hne).comp hg_meas hg_meas
  have hexp : P[g ∘ obs 0] =
      expectedMallowsDist n α₀ β₀ α' σ₀ τ - expectedMallowsDist n α₀ β₀ α' σ₀ σ₀ := by
    rw [(hX_ident_mallows 0).integral_eq,
      integral_sub (integrable_mallowsMeasure α₀ β₀ σ₀ _) (integrable_mallowsMeasure α₀ β₀ σ₀ _),
      ← expectedMallowsDist_def, ← expectedMallowsDist_def]
  exact hexp ▸ ProbabilityTheory.strong_law_ae_real (fun l ↦ g ∘ obs l) hX_int hX_indep hX_ident

/-- Under pairwise independent rankings identically distributed as `mallowsMeasure n α₀ β₀ σ₀`
with $\alpha_0 \ge 1$, $\beta_0 > 0$, and $\tilde{\alpha} \ge 1$, any empirical $L_{\tilde{\alpha}}$
minimizer $\hat{\sigma}_m$ equals $\sigma_0$ eventually almost surely. -/
theorem eventually_centralRanking_eq_ae {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α₀ β₀ α' : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂))
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ)
      Set.univ (σ_hat m ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀ := by
  have hall := ae_all_iff.mpr (slln_mallowsDist_diff P α' h_indep h_ident)
  filter_upwards [hall] with ω hω
  have hτ_ev : ∀ τ ∈ Finset.univ.erase σ₀, ∀ᶠ m in atTop,
      0 < (∑ l ∈ Finset.range m,
        (mallowsDist α' (obs l ω) τ - mallowsDist α' (obs l ω) σ₀)) / (m : ℝ) := fun τ hτ ↦
    (hω τ).eventually (lt_mem_nhds (sub_pos.mpr
      (expectedMallowsDist_lt_of_ne hα₀ hβ₀ hα' σ₀ (Finset.ne_of_mem_erase hτ))))
  rw [← Filter.eventually_all_finset] at hτ_ev
  filter_upwards [hτ_ev, Filter.Ici_mem_atTop 1] with m hm hm1
  by_contra hne
  have hdiv := hm (σ_hat m ω) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  have hsum_pos := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm1)).mp hdiv
  rw [Finset.sum_sub_distrib, sub_pos] at hsum_pos
  exact not_lt_of_ge (hmin m ω (Set.mem_univ σ₀)) hsum_pos

/-- Almost-sure convergence $\hat{\sigma}_m \to \sigma_0$ (in the discrete topology) of any
empirical $L_{\tilde{\alpha}}$ central ranking minimizer when $\alpha_0 \ge 1$, $\beta_0 > 0$,
and $\tilde{\alpha} \ge 1$. -/
theorem tendsto_centralRanking_ae {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α₀ β₀ α' : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂))
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ)
      Set.univ (σ_hat m ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀) := by
  filter_upwards [eventually_centralRanking_eq_ae P hα₀ hβ₀ hα' σ₀ h_indep h_ident hmin]
    with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ hm ↦ hm.symm)

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) : Tendsto (fun m ↦ ∑ x ∈ s, f x m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- In-probability consistency $\mathbb{P}(\hat{\sigma}_m \ne \sigma_0) \to 0$ of any empirical
$L_{\tilde{\alpha}}$ central ranking minimizer on a probability space `(Ω, P)` when
$\alpha_0 \ge 1$, $\beta_0 > 0$, and $\tilde{\alpha} \ge 1$. -/
theorem tendsto_measureReal_centralRanking_ne_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α₀ β₀ α' : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : Pairwise (fun l₁ l₂ ↦ obs l₁ ⟂ᵢ[P] obs l₂))
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ)
      Set.univ (σ_hat m ω)) :
    Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) := by
  let Z : Equiv.Perm (Fin n) → ℕ → Ω → ℝ := fun τ m ω ↦
    (∑ l ∈ Finset.range m, (mallowsDist α' (obs l ω) τ - mallowsDist α' (obs l ω) σ₀)) / (m : ℝ)
  let μ_diff : Equiv.Perm (Fin n) → ℝ := fun τ ↦
    expectedMallowsDist n α₀ β₀ α' σ₀ τ - expectedMallowsDist n α₀ β₀ α' σ₀ σ₀
  have h_in_meas : ∀ τ ∈ Finset.univ.erase σ₀,
      Tendsto (fun m ↦ P.real {ω | μ_diff τ ≤ |Z τ m ω - μ_diff τ|}) atTop (𝓝 0) := by
    intro τ hτ
    let gτ : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsDist α' π τ - mallowsDist α' π σ₀
    have hgτ : Measurable gτ := Measurable.of_discrete
    have hmeas : ∀ m, AEStronglyMeasurable (Z τ m) P := fun m ↦ by
      simp_rw [Z, div_eq_inv_mul, ← smul_eq_mul]
      exact AEStronglyMeasurable.const_smul
        (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
          (hgτ.comp_aemeasurable (h_ident l).aemeasurable_fst).aestronglyMeasurable) ((m : ℝ)⁻¹)
    have htm := tendstoInMeasure_of_tendsto_ae hmeas (slln_mallowsDist_diff P α' h_indep h_ident τ)
    have hpos : 0 < μ_diff τ :=
      sub_pos.mpr (expectedMallowsDist_lt_of_ne hα₀ hβ₀ hα' σ₀ (Finset.ne_of_mem_erase hτ))
    simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp htm) (μ_diff τ) hpos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sum_zero (Finset.univ.erase σ₀) h_in_meas)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with m _
  have hsub : {ω | σ_hat m ω ≠ σ₀} ⊆
      ⋃ τ ∈ Finset.univ.erase σ₀, {ω | μ_diff τ ≤ |Z τ m ω - μ_diff τ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    refine ⟨σ_hat m ω, Finset.mem_erase.mpr ⟨hω, Finset.mem_univ _⟩, ?_⟩
    have hZ_nonpos : Z (σ_hat m ω) m ω ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (by rw [Finset.sum_sub_distrib]; exact sub_nonpos.mpr (hmin m ω (Set.mem_univ σ₀)))
        (Nat.cast_nonneg m)
    have hpos : 0 < μ_diff (σ_hat m ω) :=
      sub_pos.mpr (expectedMallowsDist_lt_of_ne hα₀ hβ₀ hα' σ₀ hω)
    rw [abs_of_neg (by linarith)]; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le (Finset.univ.erase σ₀) _)

/-- Almost-sure and in-probability consistency for the Step 1 empirical $L_1$ central ranking
estimator ($\tilde{\alpha} = 1$) under mutually independent Mallows observations. -/
theorem tendsto_step1CentralRanking_ae_and_prob {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α₀ β₀ : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀)
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : iIndepFun obs P)
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l ω) τ)
      Set.univ (σ_hat m ω)) :
    (∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀)) ∧
      Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) :=
  ⟨tendsto_centralRanking_ae P hα₀ hβ₀ le_rfl σ₀ (fun _ _ hne ↦ h_indep.indepFun hne) h_ident
      hmin,
   tendsto_measureReal_centralRanking_ne_zero P hα₀ hβ₀ le_rfl σ₀
      (fun _ _ hne ↦ h_indep.indepFun hne) h_ident hmin⟩

end Papers.arxiv_2507_08108

end
