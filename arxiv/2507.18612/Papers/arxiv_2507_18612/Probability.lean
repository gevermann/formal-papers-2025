module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration and Median Boosting for `pact`

This module proves the probabilistic concentration inequalities needed to analyze `pact`
(`arXiv:2507.18612`, Theorem 1):

1. **Shifted two-sided Markov / asymmetric Cantelli inequality** (`dens_filter_le_or_ge_le`) and
   **one-sided lower and upper Cantelli inequalities** (`dens_filter_le_sub_le`,
   `dens_filter_add_le_le`) for cell sizes under any `Cslib.Probability.IsPairwiseIndependentHash`
   family, plus averaging over a uniformly chosen target value (`dens_filter_prod_target_le`).
2. **Median estimator** `findMedian` and deterministic majority guarantee
   (`mem_Icc_findMedian_of_card_bad_lt`).
3. **Exact Bernoulli MGF tail bound** (`prob_card_bad_ge_half_le`) and **median confidence
   amplification** (`median_fail_prob_le_delta`): if a single iteration fails with probability at
   most `p < 1 / 2` satisfying `(4 * p * (1 - p)) ^ K ≤ 1 / 4`, then the median of
   `⌈K * log₂(3 / δ)⌉` independent iterations fails with probability at most `δ / 3 ≤ δ`.

## Main definitions

* `Papers.arxiv_2507_18612.findMedian`: median of `t` natural-number estimates (`FindMedian`).

## Main results

* `Papers.arxiv_2507_18612.dens_filter_le_or_ge_le`: shifted two-sided Markov bound for
  pairwise independent hash cell sizes.
* `Papers.arxiv_2507_18612.dens_filter_le_sub_le`,
  `Papers.arxiv_2507_18612.dens_filter_add_le_le`: one-sided Cantelli bounds.
* `Papers.arxiv_2507_18612.dens_filter_prod_target_le`: lifting fixed-target density bounds
  to uniformly sampled target constraints `(seed, α)`.
* `Papers.arxiv_2507_18612.mem_Icc_findMedian_of_card_bad_lt`: median lies in `[L, U]`
  whenever strictly fewer than `t / 2` trials fall outside `[L, U]`.
* `Papers.arxiv_2507_18612.prob_card_bad_ge_half_le`,
  `Papers.arxiv_2507_18612.median_fail_prob_le_delta`: exponential confidence amplification
  via the median of independent trials.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset Cslib.Probability
open scoped BigOperators

/-! ### Shifted Two-Sided Markov and Cantelli Bounds for Pairwise Independent Hashes -/

section HashTailBounds

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- For a pairwise independent hash family, the shifted second moment
`𝔼 i, ((X_i - μ) - u)^2` is at most `μ + u^2`, where `X_i = #{x ∈ S | h i x = y}` and
`μ = #S / |Y|`. -/
public theorem expect_sq_sub_shift_le {h : ι → X → Y} (hh : IsPairwiseIndependentHash h)
    (S : Finset X) (y : Y) (u : ℝ) :
    𝔼 i, (((#{x ∈ S | h i x = y} : ℝ) - (#S : ℝ) / Fintype.card Y) - u) ^ 2 ≤
      (#S : ℝ) / Fintype.card Y + u ^ 2 := by
  set μ : ℝ := (#S : ℝ) / Fintype.card Y
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hzero : (𝔼 i : ι, (((#{x ∈ S | h i x = y} : ℝ) - μ) - u) ^ 2) = 0 := by
      simp [Finset.expect]
    rw [hzero]
    positivity
  · have hsq : ∀ i : ι, (((#{x ∈ S | h i x = y} : ℝ) - μ) - u) ^ 2 =
        ((#{x ∈ S | h i x = y} : ℝ) - μ) ^ 2 -
          2 * u * ((#{x ∈ S | h i x = y} : ℝ) - μ) + u ^ 2 := fun i => by ring
    simp_rw [hsq]
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_sub_distrib,
      Fintype.expect_const, Fintype.expect_const, hh.expect_card_filter_apply_eq S y,
      sub_self, mul_zero, sub_zero]
    linarith [hh.expect_card_filter_sub_sq_le (𝕜 := ℝ) S y]

/-- Core shifted Markov tail step shared by two-sided and one-sided Cantelli bounds. -/
private theorem dens_filter_of_subset_abs_sub_ge {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) {u R : ℝ} (hR : 0 < R)
    {E : Finset ι}
    (hsub : ∀ i ∈ E, R ≤ |((#{x ∈ S | h i x = y} : ℝ) - (#S : ℝ) / Fintype.card Y) - u|) :
    (dens E : ℝ) ≤ ((#S : ℝ) / Fintype.card Y + u ^ 2) / R ^ 2 := by
  classical
  set μ : ℝ := (#S : ℝ) / Fintype.card Y
  have hsub' : E ⊆ univ.filter (fun i : ι => R ≤ |((#{x ∈ S | h i x = y} : ℝ) - μ) - u|) :=
    fun i hi => mem_filter.mpr ⟨mem_univ i, hsub i hi⟩
  calc (dens E : ℝ)
      ≤ (dens {i | R ≤ |((#{x ∈ S | h i x = y} : ℝ) - μ) - u|} : ℝ) := by
        exact_mod_cast Finset.dens_le_dens hsub'
    _ ≤ (𝔼 i, (((#{x ∈ S | h i x = y} : ℝ) - μ) - u) ^ 2) / R ^ 2 :=
        Fintype.dens_le_abs_le_expect_sq_div_sq
          (fun i => ((#{x ∈ S | h i x = y} : ℝ) - μ) - u) hR
    _ ≤ (μ + u ^ 2) / R ^ 2 :=
        div_le_div_of_nonneg_right (expect_sq_sub_shift_le hh S y u) (sq_nonneg R)

/-- **Shifted two-sided Markov bound** for pairwise independent hash cell sizes:
for any shift `u : ℝ` and positive radius `R` with `R ≤ A + u` and `R ≤ B - u`, the probability
that the cell size deviates by at least `A` below `μ` or `B` above `μ` is at most
`(μ + u^2) / R^2`. -/
public theorem dens_filter_le_or_ge_le {h : ι → X → Y} (hh : IsPairwiseIndependentHash h)
    (S : Finset X) (y : Y) {u A B R : ℝ} (hR : 0 < R) (hA : R ≤ A + u) (hB : R ≤ B - u) :
    (dens {i | (#{x ∈ S | h i x = y} : ℝ) ≤ (#S : ℝ) / Fintype.card Y - A ∨
        (#S : ℝ) / Fintype.card Y + B ≤ (#{x ∈ S | h i x = y} : ℝ)} : ℝ) ≤
      ((#S : ℝ) / Fintype.card Y + u ^ 2) / R ^ 2 := by
  classical
  set μ : ℝ := (#S : ℝ) / Fintype.card Y
  refine dens_filter_of_subset_abs_sub_ge hh S y hR fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  rcases hi with hL | hU
  · rw [le_abs]; exact Or.inr (by linarith)
  · rw [le_abs]; exact Or.inl (by linarith)

/-- **One-sided lower Cantelli inequality** for pairwise independent hash cell sizes:
for `a > 0`, `Pr[X ≤ μ - a] ≤ μ / (μ + a^2)`. -/
public theorem dens_filter_le_sub_le {h : ι → X → Y} (hh : IsPairwiseIndependentHash h)
    (S : Finset X) (y : Y) {a : ℝ} (ha : 0 < a) :
    (dens {i | (#{x ∈ S | h i x = y} : ℝ) ≤ (#S : ℝ) / Fintype.card Y - a} : ℝ) ≤
      ((#S : ℝ) / Fintype.card Y) / ((#S : ℝ) / Fintype.card Y + a ^ 2) := by
  classical
  set μ : ℝ := (#S : ℝ) / Fintype.card Y
  have hμ : 0 ≤ μ := by positivity
  set u : ℝ := μ / a
  set R : ℝ := a + u
  have hR : 0 < R := by positivity
  have hbound := dens_filter_of_subset_abs_sub_ge hh S y hR (u := u) (E := {i : ι |
      (#{x ∈ S | h i x = y} : ℝ) ≤ μ - a}) fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [le_abs]; exact Or.inr (by linarith)
  refine hbound.trans_eq ?_
  have hden : 0 < μ + a ^ 2 := by positivity
  change (μ + u ^ 2) / R ^ 2 = μ / (μ + a ^ 2)
  dsimp only [R, u]
  field_simp
  ring

/-- **One-sided upper Cantelli inequality** for pairwise independent hash cell sizes:
for `a > 0`, `Pr[X ≥ μ + a] ≤ μ / (μ + a^2)`. -/
public theorem dens_filter_add_le_le {h : ι → X → Y} (hh : IsPairwiseIndependentHash h)
    (S : Finset X) (y : Y) {a : ℝ} (ha : 0 < a) :
    (dens {i | (#S : ℝ) / Fintype.card Y + a ≤ (#{x ∈ S | h i x = y} : ℝ)} : ℝ) ≤
      ((#S : ℝ) / Fintype.card Y) / ((#S : ℝ) / Fintype.card Y + a ^ 2) := by
  classical
  set μ : ℝ := (#S : ℝ) / Fintype.card Y
  have hμ : 0 ≤ μ := by positivity
  set u : ℝ := -(μ / a)
  set R : ℝ := a + μ / a
  have hR : 0 < R := by positivity
  have hbound := dens_filter_of_subset_abs_sub_ge hh S y hR (u := u) (E := {i : ι |
      μ + a ≤ (#{x ∈ S | h i x = y} : ℝ)}) fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [le_abs]; exact Or.inl (by dsimp only [R, u]; linarith)
  refine hbound.trans_eq ?_
  have hden : 0 < μ + a ^ 2 := by positivity
  change (μ + u ^ 2) / R ^ 2 = μ / (μ + a ^ 2)
  dsimp only [R, u]
  field_simp
  ring

omit [DecidableEq Y] in
/-- Lifting a uniform-over-targets density bound to pairs `(seed, target) : ι × Y`:
if `Pr_i[P i y] ≤ B` for every target `y : Y`, then `Pr_{(i, y)}[P i y] ≤ B`. -/
public theorem dens_filter_prod_target_le [Nonempty ι] [Nonempty Y]
    (P : ι → Y → Prop) [∀ i y, Decidable (P i y)] {B : ℝ}
    (hB : ∀ y : Y, (dens {i : ι | P i y} : ℝ) ≤ B) :
    (dens {p : ι × Y | P p.1 p.2} : ℝ) ≤ B := by
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : #{p : ι × Y | P p.1 p.2} = ∑ y : Y, #{i : ι | P i y} := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun p => ⟨p.2, p.1⟩) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_sigma] at hp ⊢
      exact hp
    · intro q hq
      simp only [mem_coe, mem_sigma, mem_univ, mem_filter, true_and] at hq ⊢
      exact hq
    · intro _ _; rfl
    · intro _ _; rfl
  rw [dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    hcard, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul, div_le_iff₀ (mul_pos hι hY)]
  calc ∑ y : Y, (#{i : ι | P i y} : ℝ)
      ≤ ∑ _y : Y, B * Fintype.card ι := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hy := hB y
        rw [dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
          div_le_iff₀ hι] at hy
        exact hy
    _ = B * (Fintype.card ι * Fintype.card Y) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end HashTailBounds

/-! ### Median Estimator and Majority Accuracy Guarantee -/

section Median

/-- Median of `t` natural-number estimates (`FindMedian`, `main.tex:423`), defined by sorting the
list of estimates and selecting index `t / 2`. -/
public def findMedian {t : ℕ} (v : Fin t → ℕ) : ℕ :=
  ((List.ofFn v).mergeSort (· ≤ ·)).getD (t / 2) 0

private theorem countP_ofFn_eq_card_filter {t : ℕ} (v : Fin t → ℕ) (p : ℕ → Bool) :
    (List.ofFn v).countP p = #{j : Fin t | p (v j) = true} := by
  have hlen : ((List.ofFn v).filter p).length = #{j : Fin t | p (v j) = true} := by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    have hfin : (List.finRange t).filter (p ∘ v) =
        ((Finset.univ.filter fun j : Fin t => p (v j) = true).toList) ∨ True := Or.inr trivial
    clear hfin
    rw [← List.countP_eq_length_filter]
    have hcount : ∀ (l : List (Fin t)), l.Nodup →
        l.countP (fun j => p (v j)) = #(l.toFinset.filter fun j => p (v j) = true) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
        by_cases ha : p (v a) = true
        · have hnot : a ∉ tl.toFinset.filter (fun j => p (v j) = true) := by
            simp [hnd.1]
          simp only [ha, ↓reduceIte, Finset.card_insert_of_notMem hnot, ih hnd.2]
        · simp [ha, ih hnd.2]
    have h := hcount (List.finRange t) (List.nodup_finRange t)
    simpa [List.toFinset_finRange, Function.comp_def] using h
  rw [List.countP_eq_length_filter, hlen]

/-- If strictly fewer than `t / 2` entries of `v : Fin t → ℕ` fall outside `[L, U]` (equivalently
`2 * badCount < t`), then `findMedian v` lies in `[L, U]`. -/
public theorem mem_Icc_findMedian_of_card_bad_lt {t : ℕ} (ht : 0 < t)
    (v : Fin t → ℕ) {L U : ℝ}
    (hbad : 2 * #{j : Fin t | ¬ (L ≤ (v j : ℝ) ∧ (v j : ℝ) ≤ U)} < t) :
    L ≤ (findMedian v : ℝ) ∧ (findMedian v : ℝ) ≤ U := by
  classical
  let s : List ℕ := (List.ofFn v).mergeSort (· ≤ ·)
  have hlen : s.length = t := by simp [s]
  have hperm : s.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have hsorted : s.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c hab hbc =>
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total a b with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      (List.ofFn v)
  have hhalf_lt : t / 2 < s.length := by omega
  have hmed : findMedian v = s[t / 2]'hhalf_lt := by
    simp only [findMedian, s, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hhalf_lt, Option.getD_some]
  have hmono : ∀ {i j : ℕ} (hi : i < s.length) (hj : j < s.length), i ≤ j → s[i] ≤ s[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact of_decide_eq_true ((List.pairwise_iff_getElem.mp hsorted) i j hi hj hlt)
  have hcount_ge : ∀ (p : ℕ → Bool) (I : Finset (Fin t)),
      (∀ k ∈ I, p (s[k.val]'(by omega)) = true) →
      I.card ≤ #{j : Fin t | p (v j) = true} := by
    intro p I hI
    rw [← countP_ofFn_eq_card_filter, ← hperm.countP_eq p]
    have hlist : s = List.ofFn (fun k : Fin t => s[k.val]'(by omega)) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      simp
    rw [hlist, countP_ofFn_eq_card_filter]
    exact Finset.card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k, hI k hk⟩
  rw [hmed]
  constructor
  · by_contra hlt
    push Not at hlt
    let p : ℕ → Bool := fun x => decide ((x : ℝ) < L)
    let I : Finset (Fin t) := Finset.univ.filter fun k : Fin t => k.val ≤ t / 2
    have hI_card : I.card = t / 2 + 1 := by
      have hbij : I.card = (Finset.range (t / 2 + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk
          simp only [I, mem_filter, mem_univ, true_and] at hk
          exact mem_range.mpr (by omega)
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro n hn
          rw [mem_range] at hn
          exact ⟨⟨n, by omega⟩, by simp [I]; omega, rfl⟩
      rw [hbij, Finset.card_range]
    have hle1 : t / 2 + 1 ≤ #{j : Fin t | p (v j) = true} := by
      rw [← hI_card]
      refine hcount_ge p I fun k hk => ?_
      simp only [I, mem_filter, mem_univ, true_and] at hk
      have hsk : s[k.val]'(by omega) ≤ s[t / 2]'hhalf_lt := hmono _ _ hk
      have hskR : ((s[k.val]'(by omega) : ℕ) : ℝ) ≤ (s[t / 2]'hhalf_lt : ℝ) :=
        Nat.cast_le.mpr hsk
      exact decide_eq_true (lt_of_le_of_lt hskR hlt)
    have hle2 : #{j : Fin t | p (v j) = true} ≤
        #{j : Fin t | ¬ (L ≤ (v j : ℝ) ∧ (v j : ℝ) ≤ U)} := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [p, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      intro hLU; linarith
    omega
  · by_contra hgt
    push Not at hgt
    let p : ℕ → Bool := fun x => decide (U < (x : ℝ))
    let I : Finset (Fin t) := Finset.univ.filter fun k : Fin t => t / 2 ≤ k.val
    have hI_card : I.card = t - t / 2 := by
      have hbij : I.card = (Finset.Ico (t / 2) t).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk
          simp only [I, mem_filter, mem_univ, true_and] at hk
          exact mem_Ico.mpr ⟨hk, k.isLt⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro n hn
          rw [mem_Ico] at hn
          exact ⟨⟨n, hn.2⟩, by simp [I, hn.1], rfl⟩
      rw [hbij, Nat.card_Ico]
    have hle1 : t - t / 2 ≤ #{j : Fin t | p (v j) = true} := by
      rw [← hI_card]
      refine hcount_ge p I fun k hk => ?_
      simp only [I, mem_filter, mem_univ, true_and] at hk
      have hsk : s[t / 2]'hhalf_lt ≤ s[k.val]'(by omega) := hmono _ _ hk
      have hskR : (s[t / 2]'hhalf_lt : ℝ) ≤ ((s[k.val]'(by omega) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsk
      exact decide_eq_true (lt_of_lt_of_le hgt hskR)
    have hle2 : #{j : Fin t | p (v j) = true} ≤
        #{j : Fin t | ¬ (L ≤ (v j : ℝ) ∧ (v j : ℝ) ≤ U)} := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [p, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      intro hLU; linarith
    omega

end Median

/-! ### Exact Bernoulli MGF Tail Bound and Confidence Amplification -/

section BernoulliBoost

/-- **Exact Bernoulli MGF tail bound**: for `t` independent draws from `q : PMF α` where an
event `bad` holds with probability at most `p ∈ (0, 1 / 2)`, at least half of the trials are
bad with probability at most `(4 * p * (1 - p)) ^ (t / 2)`. -/
public theorem prob_card_bad_ge_half_le {α : Type*} [Finite α] (q : PMF α)
    (bad : α → Prop) [DecidablePred bad] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hbad : (q.toOuterMeasure {a | bad a}).toReal ≤ p) (t : ℕ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure
      {ω : Fin t → α | (t : ℝ) / 2 ≤ (#{j : Fin t | bad (ω j)} : ℝ)}).toReal ≤
      (4 * p * (1 - p)) ^ ((t : ℝ) / 2) := by
  classical
  cases nonempty_fintype α
  set r : ℝ := (1 - p) / p
  have hr1 : 1 < r := by
    rw [one_lt_div hp0]; linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  let f : α → ℝ := fun a => if bad a then r else 1
  have hf_nonneg : ∀ a, 0 ≤ f a := fun a => by
    dsimp only [f]; split_ifs <;> linarith
  set E : Set (Fin t → α) := {ω | (t : ℝ) / 2 ≤ (#{j : Fin t | bad (ω j)} : ℝ)}
  -- Step 1: On `E`, the product `∏ j, f (ω j)` is at least `r ^ (t / 2)`.
  have hprod_eq : ∀ ω : Fin t → α,
      (∏ j : Fin t, f (ω j)) = r ^ #{j : Fin t | bad (ω j)} := by
    intro ω
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j : Fin t => bad (ω j))]
    have h1 : ∏ j ∈ univ.filter (fun j : Fin t => bad (ω j)), f (ω j) =
        r ^ #{j : Fin t | bad (ω j)} := by
      calc ∏ j ∈ univ.filter (fun j : Fin t => bad (ω j)), f (ω j)
          = ∏ _j ∈ univ.filter (fun j : Fin t => bad (ω j)), r :=
            Finset.prod_congr rfl fun j hj => by simp [f, (mem_filter.mp hj).2]
        _ = r ^ #{j : Fin t | bad (ω j)} := Finset.prod_const r
    have h2 : ∏ j ∈ univ.filter (fun j : Fin t => ¬ bad (ω j)), f (ω j) = 1 := by
      calc ∏ j ∈ univ.filter (fun j : Fin t => ¬ bad (ω j)), f (ω j)
          = ∏ _j ∈ univ.filter (fun j : Fin t => ¬ bad (ω j)), (1 : ℝ) :=
            Finset.prod_congr rfl fun j hj => by simp [f, (mem_filter.mp hj).2]
        _ = 1 := Finset.prod_const_one
    rw [h1, h2, mul_one]
  -- Step 2: Markov inequality on `W ω = ∏ j, f (ω j)`.
  have hmarkov : r ^ ((t : ℝ) / 2) *
      ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure E).toReal ≤
      ∑ ω : Fin t → α, ((Cslib.Probability.PMF.pi fun _ : Fin t => q) ω).toReal *
        ∏ j : Fin t, f (ω j) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hω : ω ∈ E
    · simp only [hω, ↓reduceIte, hprod_eq ω]
      rw [← Real.rpow_natCast r]
      have hrpow : r ^ ((t : ℝ) / 2) ≤ r ^ (#{j : Fin t | bad (ω j)} : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1.le hω
      nlinarith [ENNReal.toReal_nonneg (a := (Cslib.Probability.PMF.pi fun _ : Fin t => q) ω)]
    · simp only [hω, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun j _ => hf_nonneg _)
  -- Step 3: Factor the product expectation using `PMF.pi_apply` and `Fintype.prod_sum`.
  have hfactor : ∑ ω : Fin t → α, ((Cslib.Probability.PMF.pi fun _ : Fin t => q) ω).toReal *
      ∏ j : Fin t, f (ω j) = (∑ a : α, (q a).toReal * f a) ^ t := by
    have hterm : ∀ ω : Fin t → α,
        ((Cslib.Probability.PMF.pi fun _ : Fin t => q) ω).toReal * ∏ j : Fin t, f (ω j) =
        ∏ j : Fin t, ((q (ω j)).toReal * f (ω j)) := by
      intro ω
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (a : α) => (q a).toReal * f a)]
    simp [Finset.prod_const]
  -- Step 4: Bound each coordinate expectation by `2 * (1 - p)`.
  have hcoord : ∑ a : α, (q a).toReal * f a ≤ 2 * (1 - p) := by
    have hsplit : ∑ a : α, (q a).toReal * f a =
        (∑ a : α, (q a).toReal) + (r - 1) * ∑ a : α, if bad a then (q a).toReal else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [f]
      split_ifs <;> ring
    have hq1 : ∑ a : α, (q a).toReal = 1 := Cslib.Probability.PMF.sum_toReal q
    have hqbad : (∑ a : α, if bad a then (q a).toReal else 0) =
        (q.toOuterMeasure {a | bad a}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : bad a <;> simp [ha]
    rw [hsplit, hq1, hqbad]
    have hcalc : 1 + (r - 1) * p = 2 * (1 - p) := by
      dsimp only [r]; field_simp; ring
    nlinarith
  have hcoord_nonneg : 0 ≤ ∑ a : α, (q a).toReal * f a :=
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf_nonneg a)
  have hpow_le : (∑ a : α, (q a).toReal * f a) ^ t ≤ (2 * (1 - p)) ^ t :=
    pow_le_pow_left₀ hcoord_nonneg hcoord t
  have hdiv : ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure E).toReal ≤
      (2 * (1 - p)) ^ t / r ^ ((t : ℝ) / 2) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hr0 _), mul_comm]
    exact hmarkov.trans (hfactor.le.trans hpow_le)
  -- Step 5: Simplify `(2 * (1 - p)) ^ t / ((1 - p) / p) ^ (t / 2) = (4 * p * (1 - p)) ^ (t / 2)`.
  have h1p : 0 < 1 - p := by linarith
  have hsimp : (2 * (1 - p)) ^ t / r ^ ((t : ℝ) / 2) = (4 * p * (1 - p)) ^ ((t : ℝ) / 2) := by
    have h2 : (2 * (1 - p)) ^ t = ((2 * (1 - p)) ^ 2) ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 * (1 - p)) t, ← Real.rpow_natCast (2 * (1 - p)) 2,
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [h2, ← Real.div_rpow (by positivity) hr0.le]
    congr 1
    dsimp only [r]
    field_simp
    ring
  exact hdiv.trans_eq hsimp

/-- **Confidence amplification via the median**: if each independent trial returns an estimate in
`[L, U]` with failure probability at most `p ∈ (0, 1 / 2)` satisfying
`(4 * p * (1 - p)) ^ K ≤ 1 / 4` for `K > 0`, and `t ≥ K * log₂(3 / δ)` with `0 < δ ≤ 1`, then the
median of `t` independent estimates fails to lie in `[L, U]` with probability at most
`δ / 3 ≤ δ`. -/
public theorem median_fail_prob_le_delta {α : Type*} [Finite α] (q : PMF α)
    (est : α → ℕ) {L U p δ : ℝ} {K t : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 0 < K) (hK_bound : (4 * p * (1 - p)) ^ K ≤ (1 / 4 : ℝ))
    (ht_pos : 0 < t) (ht_ge : (K : ℝ) * Real.logb 2 (3 / δ) ≤ (t : ℝ))
    (hsingle : (q.toOuterMeasure {a | ¬ (L ≤ (est a : ℝ) ∧ (est a : ℝ) ≤ U)}).toReal ≤ p) :
    ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure
      {ω : Fin t → α |
        ¬ (L ≤ (findMedian (fun j => est (ω j)) : ℝ) ∧
          (findMedian (fun j => est (ω j)) : ℝ) ≤ U)}).toReal ≤ δ := by
  classical
  let bad : α → Prop := fun a => ¬ (L ≤ (est a : ℝ) ∧ (est a : ℝ) ≤ U)
  have hsub : {ω : Fin t → α |
      ¬ (L ≤ (findMedian (fun j => est (ω j)) : ℝ) ∧
        (findMedian (fun j => est (ω j)) : ℝ) ≤ U)} ⊆
      {ω : Fin t → α | (t : ℝ) / 2 ≤ (#{j : Fin t | bad (ω j)} : ℝ)} := by
    intro ω hω
    by_contra hlt
    have hlt_real : (#{j : Fin t | bad (ω j)} : ℝ) < (t : ℝ) / 2 := not_le.mp hlt
    have hlt_nat : 2 * #{j : Fin t | bad (ω j)} < t := by
      have : ((2 * #{j : Fin t | bad (ω j)} : ℕ) : ℝ) < (t : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp this
    exact hω (mem_Icc_findMedian_of_card_bad_lt ht_pos (fun j => est (ω j)) hlt_nat)
  have hmono : ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure
      {ω | ¬ (L ≤ (findMedian (fun j => est (ω j)) : ℝ) ∧
        (findMedian (fun j => est (ω j)) : ℝ) ≤ U)}).toReal ≤
      ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure
      {ω | (t : ℝ) / 2 ≤ (#{j : Fin t | bad (ω j)} : ℝ)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi fun _ : Fin t => q).toOuterMeasure.mono hsub)
  have htail := prob_card_bad_ge_half_le q bad hp0 hp1 hsingle t
  set ρ : ℝ := 4 * p * (1 - p)
  have hρ0 : 0 < ρ := by dsimp only [ρ]; nlinarith
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; nlinarith [sq_nonneg (2 * p - 1)]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  -- From `ρ ^ K ≤ 1 / 4` we obtain `ρ ^ (t / 2) ≤ (1 / 4) ^ (t / (2 * K)) ≤ δ / 3`.
  have hstep1 : ρ ^ ((t : ℝ) / 2) ≤ (1 / 4 : ℝ) ^ ((t : ℝ) / (2 * (K : ℝ))) := by
    have hrw : ρ ^ ((t : ℝ) / 2) = (ρ ^ (K : ℝ)) ^ ((t : ℝ) / (2 * (K : ℝ))) := by
      rw [← Real.rpow_mul hρ0.le]
      congr 1; field_simp
    rw [hrw]
    refine Real.rpow_le_rpow (Real.rpow_nonneg hρ0.le _) ?_ (by positivity)
    simpa [Real.rpow_natCast] using hK_bound
  have hlog_pos : 0 ≤ Real.logb 2 (3 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hexp : Real.logb 2 (3 / δ) / 2 ≤ (t : ℝ) / (2 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hstep2 : (1 / 4 : ℝ) ^ ((t : ℝ) / (2 * (K : ℝ))) ≤
      (1 / 4 : ℝ) ^ (Real.logb 2 (3 / δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  have hstep3 : (1 / 4 : ℝ) ^ (Real.logb 2 (3 / δ) / 2) = δ / 3 := by
    have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ (-2 : ℝ)) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [h4, ← Real.rpow_mul (by norm_num),
      show (-2 : ℝ) * (Real.logb 2 (3 / δ) / 2) = -Real.logb 2 (3 / δ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    field_simp
  linarith [hmono.trans htail, hstep1.trans (hstep2.trans_eq hstep3)]

end BernoulliBoost

end Papers.arxiv_2507_18612
