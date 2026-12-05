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

public import «Papers».arxiv_2507_08108.MarginalDecayMappings

import Mathlib.Algebra.Field.GeomSum

/-!
# Sharp $\alpha = 1$ Marginal Decay and `Fin 4` Constant Counterexample (`arXiv:2507.08108v1`)

Building on `MarginalDecayMappings`, this module establishes the `Fin 4` constant counterexample,
the canonical dimension-free decay rate `marginalDecayRate`, and the sharp $\alpha = 1$ adjacent
marginal ratio and global decay bounds under standard Lean axioms:

1. **`Fin 4` constant counterexample and canonical decay rate**: compiling counterexample
   `counterexample_lemma32_alpha_one_constant` showing $P_4(0, 3) / P_4(0, 2) >
   \frac{2 e^{-2}}{1 + e^{-2}}$ at $\alpha = 1, \beta = 1$, together with `marginalDecayRate`
   $c(\alpha, \beta) = \frac{2 e^{-2 \alpha \beta}}{1 + e^{-4 \alpha \beta}} \in (0, 1)$ strictly
   antitone in both $\alpha$ and $\beta$.
2. **Sharp $\alpha = 1$ ratio and marginal decay**: adjacent ratio bound
   $P_n(i, j+1) / P_n(i, j) \le \frac{2 e^{-2\beta}}{1 + e^{-4\beta}} < 1$
   (`mallowsMarginal_ratio_le_of_alpha_eq_one`) and global bound
   $P_n(i, j) \le \bigl(\frac{2 e^{-2\beta}}{1 + e^{-4\beta}}\bigr)^{|j - i|}$
   (`mallowsMarginal_le_pow_of_alpha_eq_one`) for all $n \in \mathbb{N}$, $\beta > 0$, and
   $i, j : \mathrm{Fin}\, n$.

## Main declarations

* `Papers.«arxiv-2507.08108».counterexample_lemma32_alpha_one_constant`,
  `Papers.«arxiv-2507.08108».marginalDecayRate`,
  `Papers.«arxiv-2507.08108».marginalDecayRate_lt_one`,
  `Papers.«arxiv-2507.08108».strictAntiOn_marginalDecayRate_beta`,
  `Papers.«arxiv-2507.08108».strictAntiOn_marginalDecayRate_alpha`.
* `Papers.«arxiv-2507.08108».mallowsMarginal_ratio_le_of_alpha_eq_one`,
  `Papers.«arxiv-2507.08108».mallowsMarginal_le_pow_of_alpha_eq_one`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/sampling.tex` (`\label{lm:Pij_decay}`, lines 32–40): $\alpha = 1$ specialization and
  parameter monotonicity of $c(\alpha, \beta)$.
* `text/appendix.tex` (`\label{lm:Pij_decay_restate}`, lines 1148–1165): $\alpha = 1$ adjacent
  marginal ratio analysis.

## Formalization notes

* At $\alpha = 1$, `text/sampling.tex` (`\label{lm:Pij_decay}`, line 38) and `text/appendix.tex`
  (`\label{lm:Pij_decay_restate}`, lines 1099 and 1155–1164) state the adjacent ratio bound
  $\frac{2 e^{-2\beta}}{1 + e^{-2\beta}}$ by bounding $w(S^{(i, j)}_{(j^-, j+1)}) \le e^{-2\beta}
  w(S^{(i, j)}_{(j^+, j+1)})$ without summing over $l \le j$. On `Fin 4` at $\alpha = 1, \beta = 1$,
  $P_4(0, 3) / P_4(0, 2) > \frac{2 e^{-2}}{1 + e^{-2}}$
  (`counterexample_lemma32_alpha_one_constant`). Accounting for fiber multiplicities over
  $\max(l, \pi'(l))$ yields the sharp dimension-free bound $\frac{2 e^{-2\beta}}{1 + e^{-4\beta}} <
  1$ (`mallowsMarginal_ratio_le_of_alpha_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators
open Finset

/-! ### 1. `Fin 4` Constant Counterexample and Canonical Decay Rate -/

private def l1NatDist {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, (max (π i).val i.val - min (π i).val i.val)

private lemma mallowsDist_one_eq_l1NatDist {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mallowsDist 1 π 1 = (l1NatDist π : ℝ) := by
  rw [mallowsDist_def, l1NatDist, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mallowsCoordDist_one, Equiv.Perm.one_apply, coordAbsDiff_def]
  rcases le_total (π i).val i.val with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma sum_filter_l1NatDist {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) (d : ℕ) :
    (∑ π ∈ S.filter (fun π ↦ l1NatDist π = d), mallowsWeight 1 1 π 1) =
      ((S.filter (fun π ↦ l1NatDist π = d)).card : ℝ) * Real.exp (-(d : ℝ)) := by
  have hcongr : ∀ π ∈ S.filter (fun π ↦ l1NatDist π = d),
      mallowsWeight 1 1 π 1 = Real.exp (-(d : ℝ)) := by
    intro π hπ
    rw [mallowsWeight_def, mallowsDist_one_eq_l1NatDist, (Finset.mem_filter.mp hπ).2]
    ring_nf
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Counterexample on `Fin 4` at $\alpha = 1, \beta = 1$: the adjacent marginal ratio
$P_4(0, 3) / P_4(0, 2)$ strictly exceeds $\frac{2 e^{-2}}{1 + e^{-2}}$. -/
theorem counterexample_lemma32_alpha_one_constant :
    2 * Real.exp (-2) / (1 + Real.exp (-2)) <
      mallowsMarginal 4 1 1 0 3 / mallowsMarginal 4 1 1 0 2 := by
  rw [mallowsMarginal_div_eq_setMallowsWeight_div, setMallowsWeight_def, setMallowsWeight_def]
  let S36 := (permSlice 4 0 3).filter fun π ↦ l1NatDist π = 6
  let S38 := (permSlice 4 0 3).filter fun π ↦ l1NatDist π = 8
  have h3_eq : permSlice 4 0 3 = S36 ∪ S38 := by decide
  have h3_disj : Disjoint S36 S38 := by decide
  have hc36 : S36.card = 4 := by decide
  have hc38 : S38.card = 2 := by decide
  have hw3 : ∑ π ∈ permSlice 4 0 3, mallowsWeight 1 1 π 1 =
      4 * Real.exp (-6) + 2 * Real.exp (-8) := by
    rw [h3_eq, Finset.sum_union h3_disj, sum_filter_l1NatDist, sum_filter_l1NatDist, hc36, hc38]
    norm_num
  let S24 := (permSlice 4 0 2).filter fun π ↦ l1NatDist π = 4
  let S26 := (permSlice 4 0 2).filter fun π ↦ l1NatDist π = 6
  let S28 := (permSlice 4 0 2).filter fun π ↦ l1NatDist π = 8
  have h2_eq : permSlice 4 0 2 = S24 ∪ (S26 ∪ S28) := by decide
  have h2_d1 : Disjoint S24 (S26 ∪ S28) := by decide
  have h2_d2 : Disjoint S26 S28 := by decide
  have hc24 : S24.card = 2 := by decide
  have hc26 : S26.card = 2 := by decide
  have hc28 : S28.card = 2 := by decide
  have hw2 : ∑ π ∈ permSlice 4 0 2, mallowsWeight 1 1 π 1 =
      2 * Real.exp (-4) + 2 * Real.exp (-6) + 2 * Real.exp (-8) := by
    rw [h2_eq, Finset.sum_union h2_d1, Finset.sum_union h2_d2,
      sum_filter_l1NatDist, sum_filter_l1NatDist, sum_filter_l1NatDist, hc24, hc26, hc28]
    norm_num
    ring
  rw [hw3, hw2]
  set q := Real.exp (-2) with hq_def
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he4 : Real.exp (-4) = q ^ 2 := by rw [hq_def, ← Real.exp_nat_mul]; norm_num
  have he6 : Real.exp (-6) = q ^ 3 := by rw [hq_def, ← Real.exp_nat_mul]; norm_num
  have he8 : Real.exp (-8) = q ^ 4 := by rw [hq_def, ← Real.exp_nat_mul]; norm_num
  rw [he4, he6, he8, div_lt_div_iff₀ (by linarith) (by positivity)]
  have hdiff : (4 * q ^ 3 + 2 * q ^ 4) * (1 + q) -
      2 * q * (2 * q ^ 2 + 2 * q ^ 3 + 2 * q ^ 4) = 2 * q ^ 4 * (1 - q) := by ring
  have hpos : 0 < 2 * q ^ 4 * (1 - q) := by positivity
  linarith

/-- Canonical dimension-free geometric marginal decay rate
$c(\alpha, \beta) = \frac{2 e^{-2 \alpha \beta}}{1 + e^{-4 \alpha \beta}}$. -/
noncomputable def marginalDecayRate (α β : ℝ) : ℝ :=
  2 * Real.exp (-2 * α * β) / (1 + Real.exp (-4 * α * β))

/-- Definitional unfolding of `marginalDecayRate`. -/
theorem marginalDecayRate_def (α β : ℝ) :
    marginalDecayRate α β = 2 * Real.exp (-2 * α * β) / (1 + Real.exp (-4 * α * β)) :=
  rfl

/-- Strict positivity of `marginalDecayRate α β` for all real parameters. -/
theorem marginalDecayRate_pos (α β : ℝ) : 0 < marginalDecayRate α β := by
  rw [marginalDecayRate_def]
  positivity

/-- For $\alpha > 0$ and $\beta > 0$, `marginalDecayRate α β < 1`. -/
theorem marginalDecayRate_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    marginalDecayRate α β < 1 := by
  rw [marginalDecayRate_def, div_lt_one (by positivity)]
  set q := Real.exp (-2 * α * β) with hq
  have hq2 : Real.exp (-4 * α * β) = q ^ 2 := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have hq_ne : q ≠ 1 := (Real.exp_lt_one_iff.mpr (by nlinarith)).ne
  rw [hq2]
  have hsq : 0 < (1 - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq_ne.symm)
  nlinarith

/-- Strict antitonicity of `marginalDecayRate α` in $\beta \in (0, \infty)$ for $\alpha > 0$. -/
theorem strictAntiOn_marginalDecayRate_beta {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (marginalDecayRate α) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rw [Set.mem_Ioi] at hβ₁ hβ₂
  rw [marginalDecayRate_def, marginalDecayRate_def]
  set q₁ := Real.exp (-2 * α * β₁) with hq₁
  set q₂ := Real.exp (-2 * α * β₂) with hq₂
  have h1 : Real.exp (-4 * α * β₁) = q₁ ^ 2 := by rw [hq₁, ← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-4 * α * β₂) = q₂ ^ 2 := by rw [hq₂, ← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hq_lt : q₂ < q₁ := Real.exp_lt_exp.mpr (by nlinarith)
  have hq₁_lt : q₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hq₂_pos : 0 < q₂ := Real.exp_pos _
  have hid : 2 * q₁ * (1 + q₂ ^ 2) - 2 * q₂ * (1 + q₁ ^ 2) =
      2 * (q₁ - q₂) * (1 - q₁ * q₂) := by ring
  have hprod : q₁ * q₂ < 1 := by nlinarith
  nlinarith

/-- Strict antitonicity of `fun α ↦ marginalDecayRate α β` on $(0, \infty)$ for $\beta > 0$. -/
theorem strictAntiOn_marginalDecayRate_alpha {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (fun α ↦ marginalDecayRate α β) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  have hsym : ∀ a : ℝ, marginalDecayRate a β = marginalDecayRate β a := fun a ↦ by
    simp only [marginalDecayRate_def]
    ring_nf
  rw [hsym α₁, hsym α₂]
  exact strictAntiOn_marginalDecayRate_beta hβ hα₁ hα₂ hlt

/-! ### 2. Sharp $\alpha = 1$ Ratio and Marginal Decay -/

private lemma alpha_one_fiber_weight_sum_le {n : ℕ} {β : ℝ} (hβ : 0 < β) (j : Fin n)
    (π' : Equiv.Perm (Fin n)) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j ∧ π' l < j),
        Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ)))) ≤
      Real.exp (-2 * β) * (1 + Real.exp (-2 * β)) / (1 - Real.exp (-2 * β)) := by
  set q := Real.exp (-2 * β) with hq_def
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let T := Finset.univ.filter fun l : Fin n ↦ l ≤ j ∧ π' l < j
  let rOf : Fin n → ℕ := fun l ↦ max l.val (π' l).val
  have hterm : ∀ l ∈ T,
      Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ))) =
        q ^ (j.val + 1 - rOf l) := by
    intro l hl
    obtain ⟨hlj, hπlj⟩ := (Finset.mem_filter.mp hl).2
    have hr_le : rOf l ≤ j.val + 1 := by
      have : rOf l ≤ j.val := max_le hlj hπlj.le
      omega
    have hmax_cast : max (l.val : ℝ) ((π' l).val : ℝ) = (rOf l : ℝ) := by
      dsimp [rOf]
      exact (Nat.cast_max (α := ℝ) l.val (π' l).val).symm
    rw [hq_def, ← Real.exp_nat_mul, hmax_cast, Nat.cast_sub hr_le, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  have hpart : T = (Finset.range (j.val + 1)).biUnion
      (fun r ↦ T.filter fun l ↦ rOf l = r) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun hl ↦ ⟨rOf l, ?_, hl, rfl⟩, fun ⟨_, _, hl, _⟩ ↦ hl⟩
    obtain ⟨hlj, hπlj⟩ := (Finset.mem_filter.mp hl).2
    have : rOf l ≤ j.val := max_le hlj hπlj.le
    omega
  have hdisj : ((Finset.range (j.val + 1)) : Set ℕ).PairwiseDisjoint
      (fun r ↦ T.filter fun l ↦ rOf l = r) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_range_succ]
  have htop : ∑ l ∈ T.filter (fun l ↦ rOf l = j.val), q ^ (j.val + 1 - rOf l) ≤ q := by
    have hsub : T.filter (fun l ↦ rOf l = j.val) ⊆ {j} := by
      intro l hl
      obtain ⟨hlT, hrl⟩ := Finset.mem_filter.mp hl
      obtain ⟨_, hπlj⟩ := (Finset.mem_filter.mp hlT).2
      have hval : l.val = j.val := by
        have hlt : (π' l).val < j.val := hπlj
        dsimp [rOf] at hrl
        omega
      exact Finset.mem_singleton.mpr (Fin.ext hval)
    calc
      ∑ l ∈ T.filter (fun l ↦ rOf l = j.val), q ^ (j.val + 1 - rOf l)
        = ∑ l ∈ T.filter (fun l ↦ rOf l = j.val), q := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [(Finset.mem_filter.mp hl).2, show j.val + 1 - j.val = 1 by omega, pow_one]
      _ ≤ ∑ _l ∈ ({j} : Finset (Fin n)), q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hq_pos.le
      _ = q := by simp
  have hbot : ∀ r ∈ Finset.range j.val,
      ∑ l ∈ T.filter (fun l ↦ rOf l = r), q ^ (j.val + 1 - rOf l) ≤
        2 * q ^ (j.val + 1 - r) := by
    intro r hr
    have hr_lt_n : r < n := lt_trans (Finset.mem_range.mp hr) j.isLt
    let rf : Fin n := ⟨r, hr_lt_n⟩
    have hsub : T.filter (fun l ↦ rOf l = r) ⊆ {rf, π'⁻¹ rf} := by
      intro l hl
      have hrl : max l.val (π' l).val = r := (Finset.mem_filter.mp hl).2
      rcases max_choice l.val (π' l).val with h1 | h2
      · rw [h1] at hrl
        exact Finset.mem_insert.mpr (Or.inl (Fin.ext hrl))
      · rw [h2] at hrl
        have hπ : π' l = rf := Fin.ext hrl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (by rw [← hπ, Equiv.Perm.inv_def, π'.symm_apply_apply])))
    have hcard : ({rf, π'⁻¹ rf} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    calc
      ∑ l ∈ T.filter (fun l ↦ rOf l = r), q ^ (j.val + 1 - rOf l)
        = ∑ _l ∈ T.filter (fun l ↦ rOf l = r), q ^ (j.val + 1 - r) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [(Finset.mem_filter.mp hl).2]
      _ ≤ ∑ _l ∈ ({rf, π'⁻¹ rf} : Finset (Fin n)), q ^ (j.val + 1 - r) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ({rf, π'⁻¹ rf} : Finset (Fin n)).card * q ^ (j.val + 1 - r) := by simp
      _ ≤ 2 * q ^ (j.val + 1 - r) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hgeom : ∑ r ∈ Finset.range j.val, 2 * q ^ (j.val + 1 - r) ≤
      2 * q ^ 2 / (1 - q) := by
    have hrev : ∑ r ∈ Finset.range j.val, 2 * q ^ (j.val + 1 - r) =
        2 * q ^ 2 * ∑ m ∈ Finset.range j.val, q ^ m := by
      rw [← Finset.sum_range_reflect (fun r ↦ 2 * q ^ (j.val + 1 - r)) j.val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < j.val := Finset.mem_range.mp hm
      have hexp : j.val + 1 - (j.val - 1 - m) = m + 2 := by omega
      rw [hexp, pow_add]
      ring
    rw [hrev, geom_sum_eq hq_lt.ne]
    have h1 : 1 - q ^ j.val ≤ 1 := by
      have : 0 ≤ q ^ j.val := by positivity
      linarith
    have h2 : (1 - q ^ j.val) / (1 - q) ≤ 1 / (1 - q) :=
      div_le_div_of_nonneg_right h1 (by linarith)
    calc
      2 * q ^ 2 * ((q ^ j.val - 1) / (q - 1))
        = 2 * q ^ 2 * ((1 - q ^ j.val) / (1 - q)) := by
          congr 1
          rw [← neg_div_neg_eq]
          ring_nf
      _ ≤ 2 * q ^ 2 * (1 / (1 - q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * q ^ 2 / (1 - q) := by ring
  have hsum_le : ∑ r ∈ Finset.range j.val,
        ∑ l ∈ T.filter (fun l ↦ rOf l = r), q ^ (j.val + 1 - rOf l) ≤
      2 * q ^ 2 / (1 - q) :=
    (Finset.sum_le_sum hbot).trans hgeom
  have hcomb : 2 * q ^ 2 / (1 - q) + q = q * (1 + q) / (1 - q) := by
    field_simp [(sub_ne_zero.mpr hq_lt.ne')]
    ring
  linarith

/-- Sharp $\alpha = 1$ adjacent marginal ratio bound: for all $n \in \mathbb{N}$, $\beta > 0$, and
$i \le j$ with $j_1 = j + 1$, $P_n(i, j_1) / P_n(i, j) \le \frac{2 e^{-2\beta}}{1 + e^{-4\beta}}
< 1$. -/
theorem mallowsMarginal_ratio_le_of_alpha_eq_one {n : ℕ} {β : ℝ} (hβ : 0 < β) {i j j1 : Fin n}
    (hij : i ≤ j) (hj1 : j1.val = j.val + 1) :
    mallowsMarginal n 1 β i j1 / mallowsMarginal n 1 β i j ≤
        2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β)) ∧
      2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β)) < 1 := by
  have hlt1 : 2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β)) < 1 := by
    simpa [marginalDecayRate_def] using marginalDecayRate_lt_one zero_lt_one hβ
  refine ⟨?_, hlt1⟩
  rw [mallowsMarginal_div_eq_setMallowsWeight_div]
  have hj1_lt : j < j1 := by rw [Fin.lt_def]; omega
  set q := Real.exp (-2 * β) with hq_def
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq2 : Real.exp (-4 * β) = q ^ 2 := by rw [hq_def, ← Real.exp_nat_mul]; congr 1; ring
  let Wp := setMallowsWeight n 1 β (permUpperSlice n i j j1)
  let Wm := setMallowsWeight n 1 β (permLowerSlice n i j j1)
  have hWp_pos : 0 < Wp := by
    refine setMallowsWeight_pos_of_nonempty 1 β ⟨Equiv.swap i j, ?_⟩
    rw [mem_permUpperSlice]
    have hj1i : j1 ≠ i := (lt_of_le_of_lt hij hj1_lt).ne'
    exact ⟨by simp, j1, hj1_lt, Equiv.swap_apply_of_ne_of_ne hj1i hj1_lt.ne'⟩
  have hWm_nn : 0 ≤ Wm := setMallowsWeight_nonneg n 1 β _
  have hden_eq : setMallowsWeight n 1 β (permSlice n i j) = Wp + Wm := by
    dsimp only [Wp, Wm]
    rw [setMallowsWeight_permSlice_eq_sum_pairSlice 1 β i j j1,
      setMallowsWeight_permUpperSlice_eq_sum, setMallowsWeight_permLowerSlice_eq_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (j < ·)]
    congr 1
    refine Finset.sum_congr (by ext l; simp [not_lt]) fun _ _ ↦ rfl
  have hnum_le : setMallowsWeight n 1 β (permSlice n i j1) ≤ q * Wp + Wm := by
    dsimp only [Wp, Wm]
    rw [setMallowsWeight_permSlice_eq_sum_pairSlice 1 β i j1 j,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (j < ·)]
    refine add_le_add ?_ ?_
    · rw [setMallowsWeight_permUpperSlice_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hgt := setMallowsWeight_permPairSlice_le_firstRound_gt le_rfl hβ hij hj1
        (Finset.mem_filter.mp hl).2 (Nat.zero_le _)
      have hl_ge : j.val + 1 ≤ l.val := (Finset.mem_filter.mp hl).2
      have hsub : ((l.val - j.val : ℕ) : ℝ) ^ (1 : ℝ) - ((l.val - 1 - j.val : ℕ) : ℝ) ^ (1 : ℝ) =
          1 := by
        simp only [Real.rpow_one]
        have : l.val - j.val = (l.val - 1 - j.val) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
        ring
      have h0 : (((0 : ℕ) : ℝ) + 1) ^ (1 : ℝ) - ((0 : ℕ) : ℝ) ^ (1 : ℝ) = 1 := by norm_num
      rw [h0, hsub, ← Real.exp_add, show -β * 1 + -β * 1 = -2 * β by ring] at hgt
      exact hgt
    · rw [setMallowsWeight_permLowerSlice_eq_sum]
      have hfilt : (Finset.univ.filter fun l : Fin n ↦ ¬j < l) = Finset.univ.filter (· ≤ j) := by
        ext l; simp [not_lt]
      rw [hfilt]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlj : l ≤ j := (Finset.mem_filter.mp hl).2
      by_cases hli : l = i
      · subst hli
        rw [permPairSlice_self_eq_empty l hj1_lt.ne.symm, setMallowsWeight_def, Finset.sum_empty]
        exact setMallowsWeight_nonneg n 1 β _
      · have hle := setMallowsWeight_permPairSlice_le_firstRound_le le_rfl hβ hij hj1 hlj hli
          (Nat.zero_le _)
        have hsub :
            ((j.val + 1 - l.val : ℕ) : ℝ) ^ (1 : ℝ) - ((j.val - l.val : ℕ) : ℝ) ^ (1 : ℝ) = 1 := by
          simp only [Real.rpow_one]
          have : j.val + 1 - l.val = (j.val - l.val) + 1 := by
            have : l.val ≤ j.val := hlj
            omega
          rw [this, Nat.cast_add, Nat.cast_one]
          ring
        have h0 : (((0 : ℕ) : ℝ) + 1) ^ (1 : ℝ) - ((0 : ℕ) : ℝ) ^ (1 : ℝ) = 1 := by norm_num
        rw [h0, hsub, ← Real.exp_add, show -β * 1 + β * 1 = 0 by ring, Real.exp_zero,
          one_mul] at hle
        exact hle
  have hWm_le : Wm ≤ q * (1 + q) / (1 - q) * Wp := by
    have hL : Wm = ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j ∧ l ≠ i),
        setMallowsWeight n 1 β (permPairSlice n i j l j1) := by
      dsimp only [Wm]
      rw [setMallowsWeight_permLowerSlice_eq_sum]
      refine (Finset.sum_subset (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2.1])
        fun l hl hnot ↦ ?_).symm
      have hli : l = i := by
        have hlj := (Finset.mem_filter.mp hl).2
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlj, hne⟩)
      subst hli
      rw [permPairSlice_self_eq_empty l hj1_lt.ne, setMallowsWeight_def, Finset.sum_empty]
    rw [hL]
    simp only [setMallowsWeight_def]
    have hinner : ∀ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j ∧ l ≠ i),
        ∑ π ∈ permPairSlice n i j l j1, mallowsWeight 1 β π 1 ≤
          ∑ π' ∈ permUpperSlice n i j j1,
            (if π' l < j then
              Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ))) *
                mallowsWeight 1 β π' 1
            else 0) := by
      intro l hl
      obtain ⟨hlj, _⟩ := (Finset.mem_filter.mp hl).2
      have hpt : ∀ π ∈ permPairSlice n i j l j1,
          mallowsWeight 1 β π 1 ≤
            (if secondRoundMap j l π l < j then
              Real.exp (-2 * β * ((j.val : ℝ) + 1 -
                  max (l.val : ℝ) ((secondRoundMap j l π l).val : ℝ))) *
                mallowsWeight 1 β (secondRoundMap j l π) 1
            else 0) := by
        intro π hπ
        have hlt_j : secondRoundMap j l π l < j := by
          have hmem := earliestBelowIdx_mem_belowAfterFinset hij hlj hj1_lt hπ
          simpa [secondRoundMap_def, Equiv.Perm.mul_apply] using (mem_belowAfterFinset.mp hmem).2
        simp only [hlt_j, ↓reduceIte]
        rw [mallowsWeight_def, mallowsWeight_def, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hd := mallowsDist_one_sub_secondRoundMap_eq hij hlj hj1 hπ
        nlinarith
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_image (f := fun π' ↦ if π' l < j then
          Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ))) *
            mallowsWeight 1 β π' 1
        else 0) (injOn_secondRoundMap i j j1 l)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun π' hπ' ↦ ?_) fun π' _ _ ↦ by
        split_ifs
        · exact mul_nonneg (Real.exp_nonneg _) (mallowsWeight_nonneg 1 β π' 1)
        · exact le_rfl
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hπ'
      exact secondRoundMap_mem_permUpperSlice hij hlj hj1_lt hπ
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [Finset.sum_comm]
    have hπ_bd : ∀ π' ∈ permUpperSlice n i j j1,
        (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j ∧ l ≠ i),
            if π' l < j then
              Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ))) *
                mallowsWeight 1 β π' 1
            else 0) ≤
          (q * (1 + q) / (1 - q)) * mallowsWeight 1 β π' 1 := by
      intro π' _
      have hsub : (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j ∧ l ≠ i),
            if π' l < j then
              Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ))) *
                mallowsWeight 1 β π' 1
            else 0) ≤
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j ∧ π' l < j),
            Real.exp (-2 * β * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((π' l).val : ℝ)))) *
            mallowsWeight 1 β π' 1 := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦
          mul_nonneg (Real.exp_nonneg _) (mallowsWeight_nonneg 1 β π' 1)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact ⟨hl.1.1, hl.2⟩
      exact hsub.trans (mul_le_mul_of_nonneg_right (alpha_one_fiber_weight_sum_le hβ j π')
        (mallowsWeight_nonneg 1 β π' 1))
    simpa [Wp, setMallowsWeight_def, Finset.mul_sum] using Finset.sum_le_sum hπ_bd
  rw [hden_eq, hq2]
  have hden_pos : 0 < Wp + Wm := by linarith
  refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans ?_
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hpos1 : 0 < 1 - q := by linarith
  have hcross : (1 - q) * Wm ≤ q * (1 + q) * Wp := by
    calc
      (1 - q) * Wm ≤ (1 - q) * (q * (1 + q) / (1 - q) * Wp) :=
        mul_le_mul_of_nonneg_left hWm_le hpos1.le
      _ = q * (1 + q) * Wp := by field_simp [hpos1.ne']
  have hid : 2 * q * (Wp + Wm) - (q * Wp + Wm) * (1 + q ^ 2) =
      (1 - q) * (q * (1 + q) * Wp - (1 - q) * Wm) := by ring
  have hnn : 0 ≤ (1 - q) * (q * (1 + q) * Wp - (1 - q) * Wm) :=
    mul_nonneg hpos1.le (by linarith)
  linarith

/-- Sharp $\alpha = 1$ marginal probability bound: for all $n \in \mathbb{N}$, $\beta > 0$, and
$i, j : \mathrm{Fin}\, n$,
$P_n(i, j) \le \bigl(\frac{2 e^{-2\beta}}{1 + e^{-4\beta}}\bigr)^{|j - i|}$. -/
theorem mallowsMarginal_le_pow_of_alpha_eq_one (n : ℕ) {β : ℝ} (hβ : 0 < β) (i j : Fin n) :
    mallowsMarginal n 1 β i j ≤
      (2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) ^ Int.natAbs ((j : ℤ) - (i : ℤ)) := by
  have hup : ∀ (u : Fin n) (d : ℕ) (hd : u.val + d < n),
      mallowsMarginal n 1 β u ⟨u.val + d, hd⟩ ≤
        (2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) ^ d := by
    intro u d
    induction d with
    | zero =>
      intro hd
      simpa using mallowsMarginal_le_one n 1 β u ⟨u.val, hd⟩
    | succ m ih =>
      intro hd
      let jm : Fin n := ⟨u.val + m, by omega⟩
      let jm1 : Fin n := ⟨u.val + (m + 1), hd⟩
      have hrat := (mallowsMarginal_ratio_le_of_alpha_eq_one hβ
        (show u ≤ jm by rw [Fin.le_def]; dsimp [jm]; omega)
        (show jm1.val = jm.val + 1 by dsimp [jm, jm1]; omega)).1
      rw [div_le_iff₀ (mallowsMarginal_pos n 1 β u jm)] at hrat
      calc
        mallowsMarginal n 1 β u jm1
          ≤ (2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) * mallowsMarginal n 1 β u jm := hrat
        _ ≤ (2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) *
              (2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) ^ m :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = (2 * Real.exp (-2 * β) / (1 + Real.exp (-4 * β))) ^ (m + 1) := by ring
  rcases le_total i.val j.val with hij | hji
  · set d := j.val - i.val
    have hnat : Int.natAbs ((j : ℤ) - (i : ℤ)) = d := by omega
    have hj_eq : j = ⟨i.val + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [hnat, hj_eq]
    exact hup i d (by omega)
  · rw [mallowsMarginal_comm]
    set d := i.val - j.val
    have hnat : Int.natAbs ((j : ℤ) - (i : ℤ)) = d := by omega
    have hi_eq : i = ⟨j.val + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [hnat, hi_eq]
    exact hup j d (by omega)

end Papers.arxiv_2507_08108

end
