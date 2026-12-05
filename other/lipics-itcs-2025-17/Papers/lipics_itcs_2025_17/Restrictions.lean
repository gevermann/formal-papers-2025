module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Restriction and Markov Lemmas (Section 5)

Formalizes the random-restriction and Markov lemmas from Section 5 of `lipics-itcs-2025-17`:

* `lemma13_reverse_markov`, `lemma13_reverse_markov_bernoulli`: reverse Markov inequality.
* `lemma15_tail_bound_general`, `lemma15_tail_bound_log`: repaired Chernoff Fourier-tail bound for
  random restrictions of low-degree functions (`exp(-r (log C - 1)) Var[f]`).
* `lemma16_expect_variance_ge`: `E_ρ[Var[f_ρ]] ≥ p Var[f]`.
* `lemma17_linear_level_restriction`: dyadic random restriction puts `≥ μ / 20` weight on level 1.
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset
open scoped BigOperators

public section

/-! ### Lemma 13: Reverse Markov inequality -/

/-- **Lemma 13 (Reverse Markov Inequality)**: if `X ≤ M` everywhere on a finite nonempty type `α`
and `μ ≤ E[X]` with `0 < M`, `0 < μ`, then `Pr[X ≥ μ / 2] ≥ μ / (2 M)`. -/
public theorem lemma13_reverse_markov {α : Type*} [Fintype α] [Nonempty α]
    (X : α → ℝ) {M μ : ℝ} (hM_pos : 0 < M) (hμ_pos : 0 < μ)
    (hX_le : ∀ x, X x ≤ M) (hEX : μ ≤ 𝔼 x, X x) :
    μ / (2 * M) ≤ (dens {x | μ / 2 ≤ X x} : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  let p : ℝ := (dens ({x | μ / 2 ≤ X x} : Finset α) : ℝ)
  have hp0 : 0 ≤ p := NNRat.cast_nonneg _
  have hpt (x : α) : X x ≤ μ / 2 + (if μ / 2 ≤ X x then M - μ / 2 else 0) := by
    split_ifs with hx
    · linarith [hX_le x]
    · push Not at hx
      linarith
  have hEX_le : 𝔼 x, X x ≤ μ / 2 + p * (M - μ / 2) := by
    calc 𝔼 x, X x
        ≤ 𝔼 x, (μ / 2 + if μ / 2 ≤ X x then M - μ / 2 else 0) :=
          Finset.expect_le_expect fun x _ => hpt x
      _ = μ / 2 + (𝔼 x, if μ / 2 ≤ X x then (1 : ℝ) else 0) * (M - μ / 2) := by
          simp only [Finset.expect_add_distrib, Fintype.expect_const]
          congr 1
          rw [Finset.expect_mul]
          refine Finset.expect_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ = μ / 2 + p * (M - μ / 2) := by
          rw [Fintype.expect_boole]
  have hpM : p * (M - μ / 2) < μ / 2 := by
    have h1 : p * (2 * M) < μ := (lt_div_iff₀ (by positivity)).1 hlt
    nlinarith
  linarith

/-- **Lemma 13 (`bernoulliAverage` version)**: if `X ≤ M` everywhere and `μ ≤ bernoulliAverage p X`
for `0 ≤ p ≤ 1`, then `bernoulliAverage p 1_{X ≥ μ/2} ≥ μ / (2 M)`. -/
public theorem lemma13_reverse_markov_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : (ι → Bool) → ℝ) {M μ : ℝ}
    (hM_pos : 0 < M) (hμ_pos : 0 < μ) (hX_le : ∀ s, X s ≤ M)
    (hEX : μ ≤ bernoulliAverage p X) :
    μ / (2 * M) ≤ bernoulliAverage p (fun s => if μ / 2 ≤ X s then (1 : ℝ) else 0) := by
  by_contra hlt
  push Not at hlt
  let q : ℝ := bernoulliAverage p (fun s => if μ / 2 ≤ X s then (1 : ℝ) else 0)
  have hq0 : 0 ≤ q := by
    have := bernoulliAverage_mono hp0 hp1 (f := fun _ : ι → Bool => (0 : ℝ))
      (g := fun s => if μ / 2 ≤ X s then 1 else 0) fun _ => by split_ifs <;> norm_num
    simpa [bernoulliAverage_const] using this
  have hpt (s : ι → Bool) :
      X s ≤ μ / 2 + (if μ / 2 ≤ X s then (1 : ℝ) else 0) * (M - μ / 2) := by
    split_ifs with hs
    · linarith [hX_le s]
    · push Not at hs
      linarith
  have hle : bernoulliAverage p X ≤ μ / 2 + q * (M - μ / 2) := by
    calc bernoulliAverage p X
        ≤ bernoulliAverage p (fun s => μ / 2 + (if μ / 2 ≤ X s then 1 else 0) * (M - μ / 2)) :=
          bernoulliAverage_mono hp0 hp1 hpt
      _ = μ / 2 + q * (M - μ / 2) := by
          rw [bernoulliAverage_add, bernoulliAverage_const]
          congr 1
          simp only [q, bernoulliAverage, Finset.sum_mul, mul_assoc]
  have hqm : q * (M - μ / 2) < μ / 2 := by
    have h1 : q * (2 * M) < μ := (lt_div_iff₀ (by positivity)).1 hlt
    nlinarith
  linarith

/-! ### Lemma 15: Random restrictions have small Fourier tail -/

section Restrictions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem bernoulliAverage_card_inter_gt_le {p r C : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 < r) (hC : 1 ≤ C) {U : Finset ι} {d : ℕ} (hUd : #U ≤ d)
    (hpd : p * d ≤ r / C) :
    bernoulliAverage p (fun s => if r < (#(U ∩ liveSet s) : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-r * (Real.log C - 1)) := by
  let t : ℝ := Real.log C
  have ht0 : 0 ≤ t := Real.log_nonneg hC
  have hpt (s : ι → Bool) :
      (if r < (#(U ∩ liveSet s) : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-t * r) * Real.exp (t * (#(U ∩ liveSet s) : ℝ)) := by
    split_ifs with h
    · rw [← Real.exp_add]
      have harg : 0 ≤ -t * r + t * (#(U ∩ liveSet s) : ℝ) := by nlinarith
      linarith [Real.one_le_exp harg]
    · positivity
  have hmono :
      bernoulliAverage p (fun s => if r < (#(U ∩ liveSet s) : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-t * r) *
          bernoulliAverage p (fun s => Real.exp (t * (#(U ∩ liveSet s) : ℝ))) := by
    rw [← bernoulliAverage_const_mul]
    exact bernoulliAverage_mono hp0 hp1 hpt
  have hprod_eq (s : ι → Bool) :
      Real.exp (t * (#(U ∩ liveSet s) : ℝ)) =
        ∏ i : ι, (if i ∈ U ∧ s i = true then Real.exp t else 1) := by
    have hcard : (#(U ∩ liveSet s) : ℝ) = ∑ i : ι, if i ∈ U ∧ s i = true then (1 : ℝ) else 0 := by
      rw [eq_comm, Finset.sum_boole]
      congr 2
      ext i
      simp [mem_liveSet]
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hber_prod :
      bernoulliAverage p (fun s => Real.exp (t * (#(U ∩ liveSet s) : ℝ))) =
        (1 + p * (C - 1)) ^ #U := by
    simp_rw [hprod_eq]
    rw [bernoulliAverage_prod p fun i b => if i ∈ U ∧ b = true then Real.exp t else 1]
    refine (Finset.prod_congr (g := fun i => if i ∈ U then 1 + p * (C - 1) else 1) rfl
      fun i _ => ?_).trans ?_
    · have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
      by_cases hi : i ∈ U
      · simp [hi, t, Real.exp_log hC_pos]; ring
      · simp [hi]
    · rw [Finset.prod_ite_mem Finset.univ U (fun _ => 1 + p * (C - 1)), Finset.univ_inter,
        Finset.prod_const]
  have h1p : (1 + p * (C - 1)) ^ #U ≤ Real.exp (#U * p * (C - 1)) := by
    have hnonneg : 0 ≤ 1 + p * (C - 1) := by nlinarith
    calc (1 + p * (C - 1)) ^ #U
        ≤ (Real.exp (p * (C - 1))) ^ #U :=
          pow_le_pow_left₀ hnonneg (by linarith [Real.add_one_le_exp (p * (C - 1))]) _
      _ = Real.exp (#U * p * (C - 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hUpC : (#U : ℝ) * p * (C - 1) ≤ r := by
    have hU' : (#U : ℝ) * p ≤ r / C := by
      calc (#U : ℝ) * p = p * #U := mul_comm _ _
        _ ≤ p * d := mul_le_mul_of_nonneg_left (by exact_mod_cast hUd) hp0
        _ ≤ r / C := hpd
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    calc (#U : ℝ) * p * (C - 1)
        ≤ (r / C) * (C - 1) := mul_le_mul_of_nonneg_right hU' (sub_nonneg.2 hC)
      _ ≤ (r / C) * C := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr.le hC_pos.le)
      _ = r := div_mul_cancel₀ r hC_pos.ne'
  calc bernoulliAverage p (fun s => if r < (#(U ∩ liveSet s) : ℝ) then (1 : ℝ) else 0)
      ≤ Real.exp (-t * r) * Real.exp (#U * p * (C - 1)) := by
        rw [hber_prod] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left h1p (Real.exp_pos _).le)
    _ = Real.exp (-t * r + #U * p * (C - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-r * (Real.log C - 1)) := by
        refine Real.exp_le_exp.2 ?_
        dsimp only [t]
        linarith

/-- **Lemma 15 (Repaired general Chernoff Fourier tail bound)**: if `f` has degree at most `d` and
the survival probability `p ∈ [0, 1]` satisfies `p * d ≤ r / C` for `r > 0` and `C ≥ 1`, then
the expected Fourier weight of `f_ρ` above level `r` is at most
`exp (-r * (log C - 1)) * Var[f]`. -/
public theorem lemma15_tail_bound_general {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) {p r C : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 < r) (hC : 1 ≤ C) (hpd : p * d ≤ r / C) :
    bernoulliAverage p (fun s => 𝔼 y,
        ∑ T with r < (#T : ℝ), fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) ≤
      Real.exp (-r * (Real.log C - 1)) * 𝔼 x, (f x - 𝔼 z, f z) ^ 2 := by
  let m : ℕ := Nat.floor r + 1
  have hm_iff (k : ℕ) : r < (k : ℝ) ↔ m ≤ k := by
    rw [← Nat.lt_iff_add_one_le]
    exact (Nat.floor_lt hr.le).symm
  have hswap (s : ι → Bool) :
      𝔼 y, (∑ T with r < (#T : ℝ), fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) =
        ∑ U with U ≠ ∅ ∧ #U ≤ d,
          fourierCoeff f U ^ 2 * if r < (#(U ∩ liveSet s) : ℝ) then (1 : ℝ) else 0 := by
    have hfilt : (Finset.univ.filter fun T : Finset ι => r < (#T : ℝ)) =
        Finset.univ.filter fun T : Finset ι => m ≤ #T := by
      ext T
      simp [hm_iff]
    rw [hfilt, expect_sum_fourierCoeff_restrictFun_sq]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU0 : U = ∅
    · subst hU0
      have hm0 : ¬ m ≤ 0 := by omega
      simp [hm0]
    · by_cases hUd : #U ≤ d
      · simp [hU0, hUd, hm_iff]
      · have hfc := fourierCoeff_eq_zero_of_mem_lowDegree hf (not_le.1 hUd)
        simp [hU0, hUd, hfc]
  simp_rw [hswap, bernoulliAverage_sum, bernoulliAverage_const_mul]
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, Finset.mul_sum]
  calc ∑ U with U ≠ ∅ ∧ #U ≤ d,
        fourierCoeff f U ^ 2 *
          bernoulliAverage p (fun s => if r < (#(U ∩ liveSet s) : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ U with U ≠ ∅ ∧ #U ≤ d,
          Real.exp (-r * (Real.log C - 1)) * fourierCoeff f U ^ 2 := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [mul_comm (Real.exp _)]
        refine mul_le_mul_of_nonneg_left
          (bernoulliAverage_card_inter_gt_le hp0 hp1 hr hC (Finset.mem_filter.1 hU).2.2 hpd)
          (sq_nonneg _)
    _ ≤ ∑ U with U ≠ ∅, Real.exp (-r * (Real.log C - 1)) * fourierCoeff f U ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        intro U hU
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hU).2.1⟩

/-- **Lemma 15 (Logarithmic level specialization)**: at level `r = log d` (`d ≥ 2`) and
survival probability `p = log d / (C * d)`, the expected tail weight above level `log d` is at most
`d ^ (-(log C - 1)) * Var[f]`. -/
public theorem lemma15_tail_bound_log {d : ℕ} (hd : 2 ≤ d) {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) {C : ℝ} (hC : 1 ≤ C)
    (hple : Real.log d / (C * d) ≤ 1) :
    bernoulliAverage (Real.log d / (C * d)) (fun s => 𝔼 y,
        ∑ T with Real.log d < (#T : ℝ), fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) ≤
      (d : ℝ) ^ (-(Real.log C - 1)) * 𝔼 x, (f x - 𝔼 z, f z) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hr : 0 < Real.log d := Real.log_pos hd1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hp0 : 0 ≤ Real.log d / (C * d) := by positivity
  have hpd : Real.log d / (C * d) * d ≤ Real.log d / C := by
    exact le_of_eq (by field_simp [hd_pos.ne', hC_pos.ne'])
  have h := lemma15_tail_bound_general hf hp0 hple hr hC hpd
  rw [show -Real.log d * (Real.log C - 1) = Real.log d * -(Real.log C - 1) by ring,
    ← Real.rpow_def_of_pos hd_pos] at h
  exact h

/-! ### Lemma 16: Random restrictions preserve variance in expectation -/

/-- **Lemma 16**: for any function `f` and survival probability `p ∈ [0, 1]`,
`E_ρ[Var[f_ρ]] ≥ p * Var[f]`. -/
public theorem lemma16_expect_variance_ge (f : (ι → Bool) → ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * 𝔼 x, (f x - 𝔼 z, f z) ^ 2 ≤
      bernoulliAverage p (fun s =>
        𝔼 y, (𝔼 x, (restrictFun f (liveSet s) y x -
          𝔼 x', restrictFun f (liveSet s) y x') ^ 2)) := by
  simp_rw [expect_variance_restrictFun]
  have hswap :
      bernoulliAverage p (fun s => ∑ U with ¬ Disjoint U (liveSet s), fourierCoeff f U ^ 2) =
        ∑ U with U ≠ ∅, fourierCoeff f U ^ 2 *
          bernoulliAverage p (fun s => if ¬ Disjoint U (liveSet s) then (1 : ℝ) else 0) := by
    have hpt (s : ι → Bool) :
        ∑ U with ¬ Disjoint U (liveSet s), fourierCoeff f U ^ 2 =
          ∑ U with U ≠ ∅, fourierCoeff f U ^ 2 *
            if ¬ Disjoint U (liveSet s) then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU0 : U = ∅
      · subst hU0
        simp
      · simp only [ne_eq, hU0, not_false_eq_true, ↓reduceIte]
        split_ifs <;> ring
    simp_rw [hpt, bernoulliAverage_sum, bernoulliAverage_const_mul]
  rw [hswap, expect_sub_expect_sq_eq_sum_fourierCoeff_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have hU_ne : U ≠ ∅ := (Finset.mem_filter.1 hU).2
  have hhit :
      bernoulliAverage p (fun s => if ¬ Disjoint U (liveSet s) then (1 : ℝ) else 0) =
        1 - (1 - p) ^ #U := by
    have heq (s : ι → Bool) :
        (if ¬ Disjoint U (liveSet s) then (1 : ℝ) else 0) =
          if ∃ i, decide (i ∈ U) = true ∧ s i = true then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      rw [Finset.not_disjoint_iff]
      simp [mem_liveSet]
    simp_rw [heq, bernoulliAverage_hits]
    congr 2
    simp [weight]
  rw [hhit, mul_comm p]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hU_pos : 1 ≤ #U := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hU_ne)
  have hpow : (1 - p) ^ #U ≤ 1 - p := by
    simpa only [pow_one] using pow_le_pow_of_le_one (sub_nonneg.2 hp1) (by linarith) hU_pos
  linarith

/-- Upper bound companion to Lemma 16: `E_ρ[Var[f_ρ]] ≤ Var[f]`. -/
public theorem expect_variance_restrictFun_bernoulli_le (f : (ι → Bool) → ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliAverage p (fun s =>
        𝔼 y, (𝔼 x, (restrictFun f (liveSet s) y x -
          𝔼 x', restrictFun f (liveSet s) y x') ^ 2)) ≤
      𝔼 x, (f x - 𝔼 z, f z) ^ 2 := by
  calc bernoulliAverage p (fun s =>
          𝔼 y, (𝔼 x, (restrictFun f (liveSet s) y x -
            𝔼 x', restrictFun f (liveSet s) y x') ^ 2))
      ≤ bernoulliAverage p (fun _ => 𝔼 x, (f x - 𝔼 z, f z) ^ 2) :=
        bernoulliAverage_mono hp0 hp1 fun s => expect_variance_restrictFun_le f (liveSet s)
    _ = 𝔼 x, (f x - 𝔼 z, f z) ^ 2 := bernoulliAverage_const p _

/-! ### Lemma 17: Dyadic level random restrictions put mass on level 1 -/

private theorem one_eighth_le_mul_half_pow_mul_one_sub {t m : ℕ}
    (hm_lo : 2 ^ t ≤ m) (hm_hi : m < 2 ^ (t + 1)) :
    (1 / 8 : ℝ) ≤ (m : ℝ) * (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hm1 : m = 1 := by omega
    subst hm1
    norm_num
  · have hk2 : (2 : ℕ) ≤ 2 ^ t := by
      have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      simpa using this
    set k : ℕ := 2 ^ t
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hmp : (1 : ℝ) ≤ (m : ℝ) * (1 / 2 : ℝ) ^ t := by
      have hmR : (k : ℝ) ≤ m := by exact_mod_cast hm_lo
      calc (1 : ℝ) = ((2 ^ t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ t := by
            push_cast; rw [← mul_pow]; norm_num
        _ = (k : ℝ) * (1 / 2 : ℝ) ^ t := rfl
        _ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ t := by gcongr
    have hsub : 1 - (1 / 2 : ℝ) ^ t = (1 + ((k : ℝ) - 1)⁻¹)⁻¹ := by
      have hk_def : (k : ℝ) = (2 : ℝ) ^ t := by simp [k]
      rw [one_div, inv_pow, hk_def.symm]
      field_simp [hk1_pos.ne']
      ring
    have hpow_le : (1 + ((k : ℝ) - 1)⁻¹) ^ (m - 1) ≤ Real.exp 2 := by
      have h1 : (1 + ((k : ℝ) - 1)⁻¹) ^ (m - 1) ≤ (Real.exp (((k : ℝ) - 1)⁻¹)) ^ (m - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (((k : ℝ) - 1)⁻¹)]) _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      have hm_sub : m - 1 ≤ 2 * (k - 1) := by
        have : m < 2 * k := by simpa [k, pow_succ'] using hm_hi
        omega
      have hm_subR : ((m - 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
        have h1' : ((m - 1 : ℕ) : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hm_sub
        have h1_le : (1 : ℕ) ≤ k := by omega
        push_cast [h1_le] at h1'
        exact h1'
      calc ((m - 1 : ℕ) : ℝ) * ((k : ℝ) - 1)⁻¹
          ≤ (2 * ((k : ℝ) - 1)) * ((k : ℝ) - 1)⁻¹ :=
            mul_le_mul_of_nonneg_right hm_subR (inv_nonneg.2 hk1_pos.le)
        _ = 2 := by field_simp [hk1_pos.ne']
    have hexp2_lt : Real.exp 2 < 8 := by
      have h := Real.exp_one_lt_d9
      have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 2.7182818286 * 2.7182818286 := by nlinarith
        _ < 8 := by norm_num
    have hinv_exp : (1 / 8 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ t) ^ (m - 1) := by
      rw [hsub, inv_pow]
      have hpos_pow : 0 < (1 + ((k : ℝ) - 1)⁻¹) ^ (m - 1) := by positivity
      calc (1 / 8 : ℝ) ≤ (Real.exp 2)⁻¹ := by
            rw [one_div]
            exact (inv_anti₀ (Real.exp_pos 2) hexp2_lt.le)
        _ ≤ ((1 + ((k : ℝ) - 1)⁻¹) ^ (m - 1))⁻¹ := inv_anti₀ hpos_pow hpow_le
    nlinarith [mul_le_mul hmp hinv_exp (by norm_num) (by positivity)]

/-- **Lemma 17**: if `∑_{2^t ≤ |T \ J| < 2^{t+1}} f̂(T)² ≥ μ`, then fixing `J` uniformly at random
and keeping each `i ∉ J` alive independently with probability `2^{-t}` yields expected linear
Fourier weight `E[∑_{j ∈ S} f̂_y({j})²] ≥ μ / 20`. -/
public theorem lemma17_linear_level_restriction (f : (ι → Bool) → ℝ) (J : Finset ι) (t : ℕ)
    {μ : ℝ} (hμ : μ ≤ ∑ T with 2 ^ t ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (t + 1), fourierCoeff f T ^ 2) :
    μ / 20 ≤
      bernoulliAverage ((1 / 2 : ℝ) ^ t) (fun s =>
        𝔼 y, ∑ j ∈ liveSet s \ J, fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2) := by
  let p : ℝ := (1 / 2 : ℝ) ^ t
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hinner (s : ι → Bool) :
      𝔼 y, (∑ j ∈ liveSet s \ J, fourierCoeff (restrictFun f (liveSet s \ J) y) {j} ^ 2) =
        ∑ T with #(T ∩ (liveSet s \ J)) = 1, fourierCoeff f T ^ 2 := by
    rw [expect_sum_comm]
    simp_rw [expect_fourierCoeff_restrictFun_sq]
    have hsplit :
        ∑ j ∈ liveSet s \ J, ∑ T with T ∩ (liveSet s \ J) = {j}, fourierCoeff f T ^ 2 =
          ∑ j ∈ liveSet s \ J, ∑ T,
            if T ∩ (liveSet s \ J) = {j} then fourierCoeff f T ^ 2 else 0 := by
      simp only [Finset.sum_filter]
    rw [hsplit, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hcard : #(T ∩ (liveSet s \ J)) = 1
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 hcard
      have hj₀_mem : j₀ ∈ liveSet s \ J :=
        Finset.inter_subset_right (hj₀ ▸ Finset.mem_singleton_self j₀)
      rw [Finset.sum_eq_single_of_mem j₀ hj₀_mem]
      · simp [hj₀]
      · intro j _ hjne
        have hne : T ∩ (liveSet s \ J) ≠ {j} := by
          rw [hj₀]
          intro h
          exact hjne (Finset.singleton_injective h).symm
        simp [hne]
    · simp only [hcard, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : T ∩ (liveSet s \ J) ≠ {j} := fun h => hcard (h ▸ Finset.card_singleton j)
      simp [hne]
  simp_rw [hinner]
  have hswap :
      bernoulliAverage p (fun s => ∑ T with #(T ∩ (liveSet s \ J)) = 1, fourierCoeff f T ^ 2) =
        ∑ T : Finset ι, fourierCoeff f T ^ 2 *
          bernoulliAverage p (fun s => if #(T ∩ (liveSet s \ J)) = 1 then (1 : ℝ) else 0) := by
    have hpt (s : ι → Bool) :
        ∑ T with #(T ∩ (liveSet s \ J)) = 1, fourierCoeff f T ^ 2 =
          ∑ T : Finset ι, fourierCoeff f T ^ 2 *
            if #(T ∩ (liveSet s \ J)) = 1 then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    simp_rw [hpt, bernoulliAverage_sum, bernoulliAverage_const_mul]
  rw [hswap]
  have hprob (T : Finset ι) (j : ι) (hj : j ∈ T \ J) :
      bernoulliAverage p (fun s => if T ∩ (liveSet s \ J) = {j} then (1 : ℝ) else 0) =
        p * (1 - p) ^ (#(T \ J) - 1) := by
    have hprod (s : ι → Bool) :
        (if T ∩ (liveSet s \ J) = {j} then (1 : ℝ) else 0) =
          ∏ i : ι, (if i ∈ T \ J then
            (if i = j then (if s i then 1 else 0) else (if s i then 0 else 1)) else 1) := by
      have hind (s : ι → Bool) :
          T ∩ (liveSet s \ J) = {j} ↔
            ∀ i ∈ T \ J, if i = j then s i = true else s i = false := by
        rw [Finset.ext_iff]
        constructor
        · intro h i hi
          have hiT : i ∈ T := (Finset.mem_sdiff.1 hi).1
          have hiJ : i ∉ J := (Finset.mem_sdiff.1 hi).2
          have := h i
          simp only [Finset.mem_inter, Finset.mem_sdiff, mem_liveSet, Finset.mem_singleton] at this
          split_ifs with hij
          · subst hij
            exact (this.2 rfl).2.1
          · by_contra hsi
            have hst : s i = true := by cases h' : s i <;> simp_all
            exact hij (this.1 ⟨hiT, hst, hiJ⟩)
        · intro h i
          simp only [Finset.mem_inter, Finset.mem_sdiff, mem_liveSet, Finset.mem_singleton]
          constructor
          · rintro ⟨hiT, hsi, hiJ⟩
            have hi' := h i (Finset.mem_sdiff.2 ⟨hiT, hiJ⟩)
            by_contra hij
            simp [hij] at hi'
            simp [hi'] at hsi
          · intro hij
            subst hij
            have hi' := h i hj
            simp only [↓reduceIte] at hi'
            exact ⟨(Finset.mem_sdiff.1 hj).1, hi', (Finset.mem_sdiff.1 hj).2⟩
      by_cases hcond : T ∩ (liveSet s \ J) = {j}
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i ∈ T \ J
        · have hsi := (hind s).1 hcond i hi
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte] at hsi
            simp [hij, hsi]
          · simp only [hij, ↓reduceIte] at hsi
            simp [hij, hsi]
        · simp [hi]
      · simp only [hcond, ↓reduceIte]
        symm
        have hnot := mt (hind s).2 hcond
        push Not at hnot
        obtain ⟨i, hi, hfail⟩ := hnot
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [hi, ↓reduceIte]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte] at hfail ⊢
          simp [hfail]
        · simp only [hij, ↓reduceIte] at hfail ⊢
          have hs : s i = true := by cases h' : s i <;> simp_all
          simp [hs]
    simp_rw [hprod]
    rw [bernoulliAverage_prod p fun i b =>
      if i ∈ T \ J then (if i = j then (if b then 1 else 0) else (if b then 0 else 1)) else 1]
    refine (Finset.prod_congr
      (g := fun i => if i ∈ T \ J then (if i = j then p else 1 - p) else 1) rfl
      fun i _ => ?_).trans ?_
    · by_cases hi : i ∈ T \ J <;> by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hij]
      · subst hij; exact absurd hj hi
      · simp [hi]
    · rw [Finset.prod_ite_mem Finset.univ (T \ J) (fun i => if i = j then p else 1 - p),
        Finset.univ_inter, ← Finset.mul_prod_erase (T \ J) _ hj]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.prod_congr (g := fun _ => 1 - p) rfl fun i hi => by
            have hne : i ≠ j := (Finset.mem_erase.1 hi).1
            simp only [hne, ↓reduceIte],
        Finset.prod_const, Finset.card_erase_of_mem hj]
  have hprob_card (T : Finset ι) :
      bernoulliAverage p (fun s => if #(T ∩ (liveSet s \ J)) = 1 then (1 : ℝ) else 0) =
        (#(T \ J) : ℝ) * p * (1 - p) ^ (#(T \ J) - 1) := by
    have hpt (s : ι → Bool) :
        (if #(T ∩ (liveSet s \ J)) = 1 then (1 : ℝ) else 0) =
          ∑ j ∈ T \ J, if T ∩ (liveSet s \ J) = {j} then 1 else 0 := by
      by_cases hc : #(T ∩ (liveSet s \ J)) = 1
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 hc
        have hj₀_mem : j₀ ∈ T \ J := by
          have : j₀ ∈ T ∩ (liveSet s \ J) := hj₀ ▸ Finset.mem_singleton_self j₀
          exact Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 this).1,
            (Finset.mem_sdiff.1 (Finset.mem_inter.1 this).2).2⟩
        simp only [hc, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single_of_mem j₀ hj₀_mem]
        · simp [hj₀]
        · intro j _ hjne
          have hne : T ∩ (liveSet s \ J) ≠ {j} := by
            rw [hj₀]
            intro h
            exact hjne (Finset.singleton_injective h).symm
          simp [hne]
      · simp only [hc, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : T ∩ (liveSet s \ J) ≠ {j} := fun h => hc (h ▸ Finset.card_singleton j)
        simp [hne]
    simp_rw [hpt, bernoulliAverage_sum]
    calc ∑ j ∈ T \ J, bernoulliAverage p (fun s => if T ∩ (liveSet s \ J) = {j} then (1 : ℝ) else 0)
        = ∑ j ∈ T \ J, p * (1 - p) ^ (#(T \ J) - 1) :=
          Finset.sum_congr rfl fun j hj => hprob T j hj
      _ = (#(T \ J) : ℝ) * p * (1 - p) ^ (#(T \ J) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc μ / 20
      ≤ (1 / 20 : ℝ) * ∑ T with 2 ^ t ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (t + 1),
          fourierCoeff f T ^ 2 := by linarith
    _ = ∑ T with 2 ^ t ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (t + 1),
          fourierCoeff f T ^ 2 * (1 / 20 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => mul_comm _ _
    _ ≤ ∑ T with 2 ^ t ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (t + 1),
          fourierCoeff f T ^ 2 *
            bernoulliAverage p (fun s => if #(T ∩ (liveSet s \ J)) = 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [hprob_card T]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        obtain ⟨hm_lo, hm_hi⟩ := (Finset.mem_filter.1 hT).2
        exact (show (1 / 20 : ℝ) ≤ 1 / 8 by norm_num).trans
          (one_eighth_le_mul_half_pow_mul_one_sub hm_lo hm_hi)
    _ ≤ ∑ T : Finset ι,
          fourierCoeff f T ^ 2 *
            bernoulliAverage p (fun s => if #(T ∩ (liveSet s \ J)) = 1 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ =>
          mul_nonneg (sq_nonneg _) (by
            have := bernoulliAverage_mono hp0 hp1 (f := fun _ : ι → Bool => (0 : ℝ))
              (g := fun s => if #(T ∩ (liveSet s \ J)) = 1 then 1 else 0)
              fun _ => by split_ifs <;> norm_num
            simpa [bernoulliAverage_const] using this)

end Restrictions

end

end Papers.lipics_itcs_2025_17
