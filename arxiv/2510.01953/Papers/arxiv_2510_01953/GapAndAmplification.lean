module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import Papers.arxiv_2510_01953.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap Lemma, Amplification, Kolmogorov Comparison, and Relative Queasiness

This module proves:
* **Lemma 1** (`gap_lemma`, plus `lemma1_literal_counterexample` for the off-by-one boundary
  `1 ≤ i < k` vs `1 ≤ i ≤ k`),
* **Theorem 1** (Chernoff amplification tail bound `amplification_tail_bound` and the `QC^{t,ε}`
  circuit amplification theorem),
* **Remark 1** (comparing `plainC`, `QCTimeBounded`, and `timeBoundedC`), and
* **Definition 14** (`relQueasy_nonneg_of_le`, `relQueasy_lt_one_of_pos`, `relQueasy_mem_Ico`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Probability.PMF
open Turing.MultiTapeTM Finset

/-! ### Lemma 1: Subnormalized Probability Gap -/

/-- Counterexample showing why Lemma 1 requires allowing the final boundary gap `i = k - 1`
(comparing against `p_k = 0`) rather than strictly `i < k - 1`: for `k = 2` and
`p = ![1/2, 1/2, 0]`, there is only one interior gap `p 0 - p 1 = 0 < (1/2)^2 / (2 + 1/2)`. -/
theorem lemma1_literal_counterexample :
    ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
      1 ≤ k ∧ Antitone p ∧ (∀ i, 0 ≤ p i) ∧ p ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
      (∑ i : Fin k, p i.castSucc ≤ 1) ∧
      ∀ i : Fin (k - 1), ¬ ((p 0) ^ 2 / (2 + p 0) ≤
        p ⟨i.1, by omega⟩ - p ⟨i.1 + 1, by omega⟩) := by
  refine ⟨2, ![1 / 2, 1 / 2, 0], by omega, ?_, ?_, by simp, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i
    norm_num

private theorem sq_div_two_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / (2 + a) ≤ b ^ 2 / (2 + b) := by
  have h1 : 0 < 2 + a := by linarith
  have h2 : 0 < 2 + b := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hpos : 0 ≤ (b - a) * (2 * (a + b) + a * b) := by
    refine mul_nonneg (sub_nonneg.mpr hab) ?_
    nlinarith
  linarith

/-- **Lemma 1 (Probability gap lemma)**: for any antitone nonnegative sequence
`p 0 ≥ p 1 ≥ ... ≥ p k = 0` with `∑_{i < k} p i ≤ 1` and `p 0 > 0`, there is some index `i : Fin k`
such that `p i - p (i + 1) ≥ (p 0)^2 / (2 + p 0)`. -/
theorem gap_lemma {k : ℕ} (hk : 1 ≤ k) (p : Fin (k + 1) → ℝ)
    (_hant : Antitone p) (hnonneg : ∀ i, 0 ≤ p i) (hlast : p ⟨k, Nat.lt_succ_self k⟩ = 0)
    (hsum : ∑ i : Fin k, p i.castSucc ≤ 1) (hp0 : 0 < p 0) :
    ∃ i : Fin k, (p 0) ^ 2 / (2 + p 0) ≤ p i.castSucc - p i.succ := by
  by_contra! hlt
  set δ : ℝ := (p 0) ^ 2 / (2 + p 0)
  have hstep : ∀ (j : ℕ) (hj : j < k),
      p ⟨j, Nat.lt_succ_of_lt hj⟩ - p ⟨j + 1, Nat.succ_lt_succ hj⟩ < δ :=
    fun j hj => hlt ⟨j, hj⟩
  have hdiff_bound : ∀ (j : ℕ) (hj : j < k + 1), p 0 - (j : ℝ) * δ ≤ p ⟨j, hj⟩ := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjk : j < k := Nat.succ_lt_succ_iff.mp hj
      have hprev := ih (Nat.lt_succ_of_lt hjk)
      have hs := hstep j hjk
      push_cast
      linarith
  have hdiff_strict : ∀ {j : ℕ} (hj : 1 ≤ j) (hjk : j < k + 1),
      p 0 - (j : ℝ) * δ < p ⟨j, hjk⟩ := by
    intro j hj hjk
    induction j with
    | zero => omega
    | succ j ih =>
      have hk' : j < k := Nat.succ_lt_succ_iff.mp hjk
      have hs := hstep j hk'
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have hp0' : p ⟨0, Nat.lt_succ_of_lt hk'⟩ = p 0 := rfl
        push_cast
        linarith
      · have hprev := ih hjpos (Nat.lt_succ_of_lt hk')
        push_cast
        linarith
  rcases le_or_gt (k : ℝ) (2 / p 0) with hk_le | hk_gt
  · have hstrict_k := hdiff_strict hk (Nat.lt_succ_self k)
    rw [hlast] at hstrict_k
    have hkδ : (k : ℝ) * δ ≤ (2 / p 0) * δ :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    have h2delta : (2 / p 0) * δ = 2 * p 0 / (2 + p 0) := by
      dsimp only [δ]
      field_simp
    have hlt_p0 : 2 * p 0 / (2 + p 0) < p 0 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · set m : ℕ := Nat.floor (2 / p 0) + 1
    have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
    have hm_lt_k : m ≤ k := by
      have hm_le : (m : ℝ) < (k : ℝ) + 1 := by
        dsimp only [m]
        push_cast
        have := Nat.floor_le (by positivity : 0 ≤ 2 / p 0)
        linarith
      exact Nat.lt_add_one_iff.mp (by exact_mod_cast hm_le)
    have hm_lower : 2 / p 0 < (m : ℝ) := by
      dsimp only [m]
      push_cast
      exact Nat.lt_floor_add_one (2 / p 0)
    have hm_upper : (m : ℝ) ≤ 2 / p 0 + 1 := by
      dsimp only [m]
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 / p 0)]
    have hm_ge2 : 2 ≤ m := by
      have h2m : (2 : ℝ) ≤ m * p 0 := by
        have := (div_lt_iff₀ hp0).mp hm_lower
        linarith
      rcases Nat.lt_or_ge m 2 with hm1 | hm2
      · have hm_eq : m = 1 := by omega
        rw [hm_eq] at h2m
        norm_num at h2m
        have hp0_le1 : p 0 ≤ 1 := by
          calc p 0 = p (⟨0, hk⟩ : Fin k).castSucc := rfl
            _ ≤ ∑ i : Fin k, p i.castSucc :=
                Finset.single_le_sum (fun (i : Fin k) _ => hnonneg i.castSucc) (Finset.mem_univ _)
            _ ≤ 1 := hsum
        linarith
      · exact hm2
    let f : Fin m → Fin k := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hm_lt_k⟩
    have hf_inj : Function.Injective f := fun a b h => Fin.ext (Fin.mk.inj h)
    have hsub : ∑ j : Fin m, p (f j).castSucc ≤ ∑ i : Fin k, p i.castSucc := by
      have hmap : ∑ j : Fin m, p (f j).castSucc =
          ∑ i ∈ Finset.univ.map ⟨f, hf_inj⟩, p i.castSucc := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => hnonneg i.castSucc
    have hterm : ∀ j : Fin m, p 0 - (j.1 : ℝ) * δ ≤ p (f j).castSucc := fun j =>
      hdiff_bound j.1 (Nat.lt_of_lt_of_le j.2 (Nat.le_succ_of_le hm_lt_k))
    have hstrict1 : p 0 - (1 : ℝ) * δ < p (f ⟨1, by omega⟩).castSucc := by
      change p 0 - (1 : ℝ) * δ < p ⟨1, _⟩
      simpa using hdiff_strict le_rfl (Nat.lt_of_lt_of_le (by omega : 1 < m)
        (Nat.le_succ_of_le hm_lt_k))
    have hsum_lt : ∑ j : Fin m, (p 0 - (j.1 : ℝ) * δ) < ∑ j : Fin m, p (f j).castSucc :=
      Finset.sum_lt_sum (fun j _ => hterm j)
        ⟨⟨1, by omega⟩, Finset.mem_univ _, by simpa using hstrict1⟩
    have hsum_eval : ∑ j : Fin m, (p 0 - (j.1 : ℝ) * δ) =
        (m : ℝ) * p 0 - ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul]
      have hid : (∑ j : Fin m, (j.1 : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have hnat : (∑ j : Fin m, j.1) * 2 = m * (m - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id_mul_two]
        have hcast : (∑ j : Fin m, (j.1 : ℝ)) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
          exact_mod_cast (by simpa [Nat.cast_sub hm_pos] using hnat)
        linarith
      rw [hid]
    have hm1_le : (m : ℝ) - 1 ≤ 2 / p 0 := by linarith
    have hm_le2 : (m : ℝ) ≤ (2 + p 0) / p 0 := by
      have : 2 / p 0 + 1 = (2 + p 0) / p 0 := by field_simp
      linarith
    have hprod_le : ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ≤ 1 := by
      have h1 : (m : ℝ) * ((m : ℝ) - 1) ≤ ((2 + p 0) / p 0) * (2 / p 0) :=
        mul_le_mul hm_le2 hm1_le (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm_pos])
          (by positivity)
      have h2 : ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ≤ (((2 + p 0) / p 0) * (2 / p 0) / 2) * δ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 zero_le_two) (by positivity)
      have h3 : (((2 + p 0) / p 0) * (2 / p 0) / 2) * δ = 1 := by
        dsimp only [δ]
        field_simp
      linarith
    have hmp0 : 2 < (m : ℝ) * p 0 := (div_lt_iff₀ hp0).mp hm_lower
    linarith

/-- Lower-bound variant of Lemma 1 assuming only `ε ≤ p 0` with `0 < ε`. -/
theorem gap_lemma_of_le {k : ℕ} (hk : 1 ≤ k) (p : Fin (k + 1) → ℝ)
    (hant : Antitone p) (hnonneg : ∀ i, 0 ≤ p i) (hlast : p ⟨k, Nat.lt_succ_self k⟩ = 0)
    (hsum : ∑ i : Fin k, p i.castSucc ≤ 1) {ε : ℝ} (hε : 0 < ε) (hp0 : ε ≤ p 0) :
    ∃ i : Fin k, ε ^ 2 / (2 + ε) ≤ p i.castSucc - p i.succ := by
  obtain ⟨i, hi⟩ := gap_lemma hk p hant hnonneg hlast hsum (hε.trans_le hp0)
  exact ⟨i, (sq_div_two_add_mono hε.le hp0).trans hi⟩

/-! ### Theorem 1: Chernoff Tail Bound and Quantum Circuit Amplification -/

/-- Exact multiplicative Chernoff union bound underlying Theorem 1: given a finite type `α` with a
PMF `D`, a cutoff `L` separated from its complement by `2δ` (`∀ x ∈ L, thresh + δ ≤ p x` and
`∀ x ∉ L, p x ≤ thresh - δ`) with `δ ≤ thresh`, `thresh + δ ≤ 1`, and `0 < δ`, the empirical
frequency counts `freq(outcome, x)` over `N` i.i.d. draws from `D` strictly separate `L` from `Lᶜ`
with failure probability at most `(#positive) * exp (-N * δ^2 / 2)`. -/
theorem amplification_tail_bound {α : Type*} [Fintype α] [DecidableEq α]
    (D : PMF α) (thresh δ : ℝ) (hδ : 0 < δ) (hthresh_lo : δ ≤ thresh) (htop : thresh + δ ≤ 1)
    (L : Finset α)
    (hL_hi : ∀ x ∈ L, thresh + δ ≤ (D x).toReal)
    (hL_lo : ∀ x ∉ L, (D x).toReal ≤ thresh - δ)
    (N : ℕ) (hN : 0 < N) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N => D)).toOuterMeasure
      {outcome : Fin N → α |
        ¬ ((∀ x ∈ L, (N : ℝ) * thresh <
              ((Finset.univ.filter fun m => outcome m = x).card : ℝ)) ∧
           (∀ x ∉ L, ((Finset.univ.filter fun m => outcome m = x).card : ℝ) <
              (N : ℝ) * thresh))}).toReal ≤
      (((@Finset.filter _ (fun x : α => x ∈ D.support) (Classical.decPred _)
          Finset.univ).card : ℝ)) *
        Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
  classical
  set P := Cslib.Probability.PMF.pi (fun _ : Fin N => D)
  let fail (x : α) : Set (Fin N → α) :=
    if x ∈ L then {outcome | ((Finset.univ.filter fun m => outcome m = x).card : ℝ) ≤
        (N : ℝ) * thresh}
    else {outcome | (N : ℝ) * thresh ≤ ((Finset.univ.filter fun m => outcome m = x).card : ℝ)}
  have hcover :
      {outcome : Fin N → α |
        ¬ ((∀ x ∈ L, (N : ℝ) * thresh <
              ((Finset.univ.filter fun m => outcome m = x).card : ℝ)) ∧
           (∀ x ∉ L, ((Finset.univ.filter fun m => outcome m = x).card : ℝ) <
              (N : ℝ) * thresh))} ⊆ ⋃ x ∈ Finset.univ, fail x := by
    intro outcome hout
    simp only [Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hout
    by_cases h1 : ∃ x ∈ L, ((Finset.univ.filter fun m => outcome m = x).card : ℝ) ≤ (N : ℝ) * thresh
    · obtain ⟨x, hxL, hle⟩ := h1
      exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_univ _, by simpa [fail, hxL] using hle⟩
    · have h1' : ∀ x ∈ L, (N : ℝ) * thresh <
          ((Finset.univ.filter fun m => outcome m = x).card : ℝ) := by
        push Not at h1
        exact h1
      obtain ⟨x, hxL, hle⟩ := hout h1'
      exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_univ _, by simpa [fail, hxL] using hle⟩
  have hterm (x : α) : (P.toOuterMeasure (fail x)).toReal ≤
      if x ∈ D.support then Real.exp (-(N : ℝ) * δ ^ 2 / 2) else 0 := by
    by_cases hxsupp : x ∈ D.support
    · rw [ite_eq_left hxsupp]
      let score : Fin N → α → ℝ := fun _ a => if a = x then 1 else 0
      have hscore : ∀ m a, a ∈ D.support → score m a ∈ Set.Icc 0 1 := fun _ a _ => by
        dsimp only [score]
        split_ifs <;> simp
      have hsum_score (outcome : Fin N → α) :
          ∑ m : Fin N, score m (outcome m) =
            ((Finset.univ.filter fun m => outcome m = x).card : ℝ) := by
        dsimp only [score]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hmean : ∑ m : Fin N, ∑ a : α, (D a).toReal * score m a = (N : ℝ) * (D x).toReal := by
        simp [score, mul_ite]
      have hpx_pos : 0 < (D x).toReal :=
        ENNReal.toReal_pos (PMF.mem_support_iff _ _ |>.mp hxsupp) (PMF.apply_ne_top D x)
      by_cases hxL : x ∈ L
      · simp only [fail, ite_eq_left hxL]
        have hx_hi := hL_hi x hxL
        set δ₁ : ℝ := δ / (D x).toReal
        have hδ₁_nonneg : 0 ≤ δ₁ := div_nonneg hδ.le hpx_pos.le
        have hsub : {outcome : Fin N → α |
              ((Finset.univ.filter fun m => outcome m = x).card : ℝ) ≤ (N : ℝ) * thresh} ⊆
            {outcome | ∑ m : Fin N, score m (outcome m) ≤
              (1 - δ₁) * ((N : ℝ) * (D x).toReal)} := by
          intro outcome ho
          rw [Set.mem_ofPred_eq, hsum_score]
          have hmul : (1 - δ₁) * ((N : ℝ) * (D x).toReal) = (N : ℝ) * ((D x).toReal - δ) := by
            dsimp only [δ₁]
            field_simp
          rw [hmul]
          have : (N : ℝ) * thresh ≤ (N : ℝ) * ((D x).toReal - δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
          exact le_trans ho this
        refine (toOuterMeasure_toReal_mono P hsub).trans ?_
        refine (pi_sum_le_one_sub_mul (fun _ : Fin N => D) score hscore
          (le_of_eq hmean.symm) hδ₁_nonneg).trans ?_
        rw [Real.exp_le_exp, show -(N : ℝ) * δ ^ 2 / 2 = -((N : ℝ) * δ ^ 2 / 2) by ring,
          neg_le_neg_iff]
        have hnum : δ₁ ^ 2 * ((N : ℝ) * (D x).toReal) / 2 =
            (N : ℝ) * δ ^ 2 / (2 * (D x).toReal) := by
          dsimp only [δ₁]
          field_simp
        rw [hnum]
        have hpx_le1 : (D x).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one D x
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      · simp only [fail, ite_eq_right hxL]
        have hx_lo := hL_lo x hxL
        set δ₁ : ℝ := δ / (D x).toReal
        have hδ₁_nonneg : 0 ≤ δ₁ := div_nonneg hδ.le hpx_pos.le
        have hsub : {outcome : Fin N → α |
              (N : ℝ) * thresh ≤ ((Finset.univ.filter fun m => outcome m = x).card : ℝ)} ⊆
            {outcome | (1 + δ₁) * ((N : ℝ) * (D x).toReal) ≤
              ∑ m : Fin N, score m (outcome m)} := by
          intro outcome ho
          rw [Set.mem_ofPred_eq, hsum_score]
          have hmul : (1 + δ₁) * ((N : ℝ) * (D x).toReal) = (N : ℝ) * ((D x).toReal + δ) := by
            dsimp only [δ₁]
            field_simp
          rw [hmul]
          have : (N : ℝ) * ((D x).toReal + δ) ≤ (N : ℝ) * thresh :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
          exact le_trans this ho
        refine (toOuterMeasure_toReal_mono P hsub).trans ?_
        refine (pi_sum_ge_one_add_mul (fun _ : Fin N => D) score hscore
          (le_of_eq hmean) hδ₁_nonneg).trans ?_
        rw [Real.exp_le_exp, show -(N : ℝ) * δ ^ 2 / 2 = -((N : ℝ) * δ ^ 2 / 2) by ring,
          neg_le_neg_iff]
        have hnum : δ₁ ^ 2 * ((N : ℝ) * (D x).toReal) / (2 + δ₁) =
            (N : ℝ) * δ ^ 2 / (2 * (D x).toReal + δ) := by
          dsimp only [δ₁]
          field_simp
        rw [hnum]
        have hdenom : 2 * (D x).toReal + δ ≤ 2 := by linarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
    · rw [ite_eq_right hxsupp]
      have hx0 : D x = 0 := by simpa [PMF.mem_support_iff] using hxsupp
      have hxL : x ∉ L := by
        intro hmem
        have := hL_hi x hmem
        simp only [hx0, ENNReal.toReal_zero] at this
        linarith
      simp only [fail, ite_eq_right hxL]
      rw [toOuterMeasure_apply_toReal]
      refine le_of_eq (Finset.sum_eq_zero fun outcome _ => ?_)
      split_ifs with hmem
      · have hpos : 0 < (N : ℝ) * thresh :=
          mul_pos (Nat.cast_pos.mpr hN) (lt_of_lt_of_le hδ hthresh_lo)
        have hcard : 0 < (Finset.univ.filter fun m => outcome m = x).card := by
          exact_mod_cast (hpos.trans_le hmem)
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
        have hmx : outcome m = x := (Finset.mem_filter.mp hm).2
        have hP0 : P outcome = 0 := by
          dsimp only [P]
          rw [Cslib.Probability.PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hmx, hx0])
        simp [hP0]
      · rfl
  have hunion : P.toOuterMeasure (⋃ x ∈ Finset.univ, fail x) ≤
      ∑ x ∈ Finset.univ, P.toOuterMeasure (fail x) :=
    MeasureTheory.measure_biUnion_finset_le Finset.univ fail
  have hreal : (P.toOuterMeasure (⋃ x ∈ Finset.univ, fail x)).toReal ≤
      ∑ x ∈ Finset.univ, (P.toOuterMeasure (fail x)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun x _ =>
      (toOuterMeasure_ne_top P (fail x)).lt_top).ne hunion
    rwa [ENNReal.toReal_sum fun x _ => toOuterMeasure_ne_top P (fail x)] at h1
  calc (P.toOuterMeasure _).toReal
      ≤ (P.toOuterMeasure (⋃ x ∈ Finset.univ, fail x)).toReal :=
        toOuterMeasure_toReal_mono P hcover
    _ ≤ ∑ x ∈ Finset.univ, (P.toOuterMeasure (fail x)).toReal := hreal
    _ ≤ ∑ x ∈ Finset.univ, if x ∈ D.support then Real.exp (-(N : ℝ) * δ ^ 2 / 2) else 0 :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = ((Finset.univ.filter fun x : α => x ∈ D.support).card : ℝ) *
          Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Generic Polynomial-Step Option Loop Helper -/

/-- Iterate a polynomial-time step function `step : S → Option S` from `init : α → S` until
`step s = none`, returning `fin s` on the final state `s`, inside a fixed `MultiTapeTM` whose
state guarantees hold on a subtype `{a : α // R a}`. -/
theorem exists_iterateWhile_option {α S γ : Type}
    {encIn : α ↪ List Bool} {encS : S ↪ List Bool} {encOut : γ ↪ List Bool}
    (decS : Decoder encS)
    {R : α → Prop} {init : α → S} {step : S → Option S} {fin : S → γ}
    (hinit : ComputableInPolyTime init encIn encS)
    (hstep : ComputableInPolyTime step encS (encOption encS))
    (hfin : ComputableInPolyTime fin encS encOut)
    {r l : α → ℕ}
    (htraj : ∀ a, R a → ∃ traj : ℕ → S,
      traj 0 = init a ∧
      (∀ n < r a, step (traj n) = some (traj (n + 1))) ∧
      step (traj (r a)) = none ∧
      ∀ n ≤ r a, (encS (traj n)).length + 1 ≤ l a) :
    ∃ (c d : ℕ) (k : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM k Bool State),
      ∀ a, R a →
        ∃ traj : ℕ → S,
          traj 0 = init a ∧
          (∀ n < r a, step (traj n) = some (traj (n + 1))) ∧
          step (traj (r a)) = none ∧
          tm.Computes (encIn a) (encOut (fin (traj (r a)))) ∧
          tm.RunsInTime (encIn a) (c * (r a + 1) * (l a + (encIn a).length + 1) ^ d) := by
  let encSub : {a : α // R a} ↪ List Bool := (Function.Embedding.subtype R).trans encIn
  let initB : {a : α // R a} → List Bool := fun a => true :: encS (init a.1)
  let stepB : List Bool → List Bool := fun w =>
    if w ≠ [] ∧ encS (decS.decode w.tail) = w.tail ∧ (step (decS.decode w.tail)).isSome then
      encOption encS (step (decS.decode w.tail))
    else []
  let finB : List Bool → γ := fun w => fin (decS.decode w.tail)
  have hencS_fun : ComputableInPolyTime (fun s : S => (encS s : List Bool)) encS encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hencOpt_fun :
      ComputableInPolyTime (fun o : Option S => (encOption encS o : List Bool))
        (encOption encS) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htl : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits := by fun_prop
  have hdecS_tl : ComputableInPolyTime (fun w : List Bool => decS.decode w.tail)
      encBits encS :=
    decS.computableInPolyTime.comp htl
  have hinitB : ComputableInPolyTime initB encSub encBits := by
    have hi : ComputableInPolyTime (fun a : {a : α // R a} => (encS (init a.1) : List Bool))
        encSub encBits := by
      obtain ⟨t, s, ht, hs, k, St, hfin', tm, htm⟩ := hinit
      exact ⟨t, s, ht, hs, k, St, hfin', tm, fun a => htm a.1⟩
    exact ComputableInPolyTime.bitsCons (.const true) hi
  have hstepB : ComputableInPolyTime stepB encBits encBits := by
    have hneq_nil : ComputableInPolyTime (fun w : List Bool => !(decide (w = [])))
        encBits encBool := by fun_prop
    have heq_enc : ComputableInPolyTime
        (fun w : List Bool => decide (encS (decS.decode w.tail) = w.tail))
        encBits encBool :=
      (hencS_fun.comp hdecS_tl).decide_eq' htl
    have hst : ComputableInPolyTime (fun w : List Bool => step (decS.decode w.tail))
        encBits (encOption encS) := hstep.comp hdecS_tl
    have hsome : ComputableInPolyTime
        (fun w : List Bool => (step (decS.decode w.tail)).isSome) encBits encBool := by fun_prop
    have hcond : ComputableInPolyTime (fun w : List Bool =>
        !(decide (w = [])) && (decide (encS (decS.decode w.tail) = w.tail) &&
          (step (decS.decode w.tail)).isSome)) encBits encBool :=
      ComputableInPolyTime.bool_and' hneq_nil (ComputableInPolyTime.bool_and' heq_enc hsome)
    have hfn : (fun w : List Bool =>
        if (!(decide (w = [])) && (decide (encS (decS.decode w.tail) = w.tail) &&
            (step (decS.decode w.tail)).isSome)) = true then
          encOption encS (step (decS.decode w.tail))
        else []) = stepB := by
      funext w
      simp only [stepB]
      split_ifs with h₁ h₂ h₂ <;> simp_all
    rw [← hfn]
    exact ComputableInPolyTime.ite' hcond (hencOpt_fun.comp hst) (.const [])
  have hfinB : ComputableInPolyTime finB encBits encOut := hfin.comp hdecS_tl
  choose traj htraj0 htrajs htrajDone htrajLen using fun a : {a : α // R a} => htraj a.1 a.2
  have hstep_some (a : {a : α // R a}) (n : ℕ) (hn : n < r a.1) :
      stepB (true :: encS (traj a n)) = true :: encS (traj a (n + 1)) := by
    have hs := htrajs a n hn
    simp [stepB, decS.decode_enc, hs, encOption]
  have hstep_none (a : {a : α // R a}) :
      stepB (true :: encS (traj a (r a.1))) = [] := by
    have hs := htrajDone a
    simp [stepB, decS.decode_enc, hs]
  have hiter_eq (a : {a : α // R a}) :
      ∀ n ≤ r a.1, stepB^[n] (initB a) = true :: encS (traj a n) := by
    intro n hn
    induction n with
    | zero => simp [initB, htraj0 a]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hstep_some a n (by omega)]
  have hl : ∀ a : {a : α // R a}, ∀ n ≤ r a.1,
      (encBits (stepB^[n] (initB a))).length ≤ l a.1 := by
    intro a n hn
    rw [hiter_eq a n hn]
    simpa [List.length_cons] using htrajLen a n hn
  have hne : ∀ a : {a : α // R a}, ∀ n < r a.1, encBits (stepB^[n + 1] (initB a)) ≠ [] := by
    intro a n hn
    rw [hiter_eq a (n + 1) (by omega)]
    simp
  have hnil : ∀ a : {a : α // R a}, encBits (stepB^[r a.1 + 1] (initB a)) = [] := by
    intro a
    rw [Function.iterate_succ_apply', hiter_eq a (r a.1) le_rfl, hstep_none a]
    rfl
  obtain ⟨c, d, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    (r := fun a : {a : α // R a} => r a.1) (l := fun a : {a : α // R a} => l a.1)
    hinitB hstepB hfinB hl hne hnil
  obtain ⟨k, State, hfinSt, tm, htm⟩ := hcomp
  refine ⟨c, d, k, State, hfinSt, tm, fun a ha => ?_⟩
  let a' : {a : α // R a} := ⟨a, ha⟩
  have hrun := htm a'
  have hfin_eq : finB (stepB^[r a] (initB a')) = fin (traj a' (r a)) := by
    rw [hiter_eq a' (r a) le_rfl]
    simp [finB, decS.decode_enc]
  refine ⟨traj a', htraj0 a', htrajs a', htrajDone a', ?_, ?_⟩
  · have hcomp' := hrun.1
    change tm.Computes (encIn a) (encOut (finB (stepB^[r a] (initB a')))) at hcomp'
    rwa [hfin_eq] at hcomp'
  · exact hrun.2.1

/-! ### Remark 1: Comparing `C`, `QC^{t,ε}`, and `C^t` -/

/-- Terminal NOT gates flipping each position `i < x.length` where `x.getD i false = true`. -/
@[expose] def notTrueCodes (x : List Bool) : List GateCode :=
  ((List.range x.length).filter fun i => x.getD i false).map fun i => (false, i, [])

theorem notTrueCodes_eq_flipCodes (x : List Bool) :
    notTrueCodes x = GateCode.flipCodes ((List.range x.length).filter fun i => x.getD i false) :=
  rfl

theorem notTrueCodes_wellFormed {w : ℕ} (hw : 0 < w) {x : List Bool} (hx : x.length ≤ w) :
    QuantumCircuitDesc.WellFormed x.length (w, notTrueCodes x) := by
  refine ⟨hw, hx, fun g hg => ?_⟩
  rw [notTrueCodes_eq_flipCodes] at hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hlt := List.mem_range.mp (List.mem_of_mem_filter hj)
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

theorem outputProb_notTrueCodes (x : List Bool) :
    QuantumCircuitDesc.outputProb (max 1 x.length, notTrueCodes x) x = 1 := by
  set w := max 1 x.length
  set S := (List.range x.length).filter fun i => x.getD i false
  have hS_nd : S.Nodup := (List.nodup_range).sublist List.filter_sublist
  have hS_lt : ∀ j ∈ S, j < w := by
    intro j hj
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    omega
  have hrun : GateCode.classicalRun (notTrueCodes x) (inputState w []) = inputState w x := by
    funext i
    rw [← readBit_fin (GateCode.classicalRun (notTrueCodes x) (inputState w [])) i,
      ← readBit_fin (inputState w x) i, notTrueCodes_eq_flipCodes,
      GateCode.readBit_classicalRun_flipCodes hS_nd hS_lt, readBit_inputState_of_le (Nat.zero_le _),
      Bool.false_xor, readBit_inputState (le_max_right 1 x.length)]
    by_cases hi : (i : ℕ) < x.length
    · have hmem : (i : ℕ) ∈ S ↔ x.getD (i : ℕ) false = true := by
        simp [S, hi]
      by_cases hx : x.getD (i : ℕ) false = true
      · rw [decide_eq_true (hmem.mpr hx), hx]
      · have hxf : x.getD (i : ℕ) false = false := Bool.eq_false_iff.mpr hx
        rw [decide_eq_false (mt hmem.mp hx), hxf]
    · have hnot : (i : ℕ) ∉ S := by
        intro hmem
        have := List.mem_range.mp (List.mem_of_mem_filter hmem)
        omega
      have hnone : x.getD (i : ℕ) false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]
        rfl
      rw [decide_eq_false hnot, hnone]
  have hclas : GateCode.IsClassical w (notTrueCodes x) :=
    GateCode.isClassical_flipCodes hS_lt
  rw [QuantumCircuitDesc.outputProb_eq, patternProb, Circuit.run_ofCodes hclas, hrun,
    measureProb_ket, ite_eq_left]
  rw [mem_patternAt_zip_iff (fun j hj => by have := List.mem_range.mp hj; omega) (by simp)]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [readBit_inputState (le_max_right 1 x.length)]
  simp [List.getD_eq_getElem?_getD, show i < x.length by simpa using hi]

/-- Polynomial-time construction of `(x.length, (max 1 x.length, notTrueCodes x))`. -/
@[fun_prop]
theorem computableInPolyTime_notTrueOutput :
    ComputableInPolyTime
      (fun x : List Bool => (x.length, (max 1 x.length, notTrueCodes x)))
      encBits encQCOutputDesc := by
  have hnot : ComputableInPolyTime notTrueCodes encBits (encList encGateCode) := by
    have hidx : ComputableInPolyTime (fun x : List Bool =>
        (List.range x.length).filter fun i => x.getD i false) encBits (encList encUnary) := by
      have hrange : ComputableInPolyTime (fun x : List Bool => List.range x.length)
          encBits (encList encUnary) := by fun_prop
      exact ComputableInPolyTime.filterWithInput hrange
        (ComputableInPolyTime.bitsGetDWithInput (.fst _ _) (.snd _ _) false)
    have hm : ComputableInPolyTime (fun i : ℕ => ((false, i, []) : GateCode))
        encUnary encGateCode := by
      have hf : ComputableInPolyTime (fun _ : ℕ => false) encUnary encBool := .const false
      have hn : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ))
          encUnary (encList encUnary) := .const []
      exact hf.prod (ComputableInPolyTime.id'.prod hn)
    exact ComputableInPolyTime.map (encA := encUnary) (encB := encGateCode) hm |>.comp hidx
  have hw : ComputableInPolyTime (fun x : List Bool => max 1 x.length) encBits encUnary := by
    fun_prop
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
    fun_prop
  exact hlen.prod (hw.prod hnot)

/-- **Remark 1 (upper bound)**: `QC^{t', 1}(x) ≤ C^t(x) + c` when `t` satisfies `|x| + 1 ≤ t |x|`
and `t'(|x|)` has polynomial simulation overhead over `t(|x|)` (the `O(t log t)` clocked universal
simulation bound is recorded alongside via `Universal.computableInO_universal_nlogn`). -/
theorem QCTimeBounded_le_timeBoundedC_add :
    ∃ (C d c : ℕ), ∀ (t : ℕ → ℕ) (x : List Bool),
      x.length + 1 ≤ t x.length →
      QCTimeBounded (fun n => C * (t n + 1) ^ d) 1 x ≤ timeBoundedC t x + c := by
  classical
  let S := List Bool × ℕ
  let encS : S ↪ List Bool := encPair encBits encUnary
  let decS : Decoder encS := Decoder.pair Decoder.bits Decoder.unary
  let R : List Bool → Prop := fun p => ∃ s ≥ 1, (universalTMRunFor p s).isSome
  let init₁ : List Bool → S := fun p => (p, 1)
  let step₁ : S → Option S := fun s =>
    if (universalTMRunFor s.1 s.2).isSome then none else some (s.1, s.2 + 1)
  let fin₁ : S → QCOutputDesc := fun s =>
    let out := (universalTMRunFor s.1 s.2).getD []
    (out.length, (max 1 out.length, notTrueCodes out))
  have hinit : ComputableInPolyTime init₁ encBits encS :=
    ComputableInPolyTime.id'.prod (.const 1)
  have hstep : ComputableInPolyTime step₁ encS (encOption encS) := by
    have hrun : ComputableInPolyTime (fun s : S => universalTMRunFor s.1 s.2)
        encS (encOption encBits) :=
      computableInPolyTime_universalTMRunFor
    have hcond : ComputableInPolyTime (fun s : S => (universalTMRunFor s.1 s.2).isSome)
        encS encBool := by fun_prop
    have hsuc : ComputableInPolyTime (fun s : S => some (s.1, s.2 + 1))
        encS (encOption encS) := by
      refine (ComputableInPolyTime.optionSome encS).comp ?_
      exact (ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.snd _ _).prod (.const 1)))
    have hfn : (fun s : S =>
        if (universalTMRunFor s.1 s.2).isSome = true then (none : Option S)
        else some (s.1, s.2 + 1)) = step₁ := rfl
    rw [← hfn]
    exact ComputableInPolyTime.ite' hcond (.const none) hsuc
  have hfin : ComputableInPolyTime fin₁ encS encQCOutputDesc := by
    have hrun : ComputableInPolyTime (fun s : S => universalTMRunFor s.1 s.2)
        encS (encOption encBits) :=
      computableInPolyTime_universalTMRunFor
    have hout : ComputableInPolyTime (fun s : S => (universalTMRunFor s.1 s.2).getD [])
        encS encBits := by fun_prop
    exact computableInPolyTime_notTrueOutput.comp hout
  have htraj_exists : ∀ p, R p → ∃ traj : ℕ → S,
      traj 0 = init₁ p ∧
      (∀ n < (if h : R p then Nat.find h - 1 else 0),
        step₁ (traj n) = some (traj (n + 1))) ∧
      step₁ (traj (if h : R p then Nat.find h - 1 else 0)) = none ∧
      ∀ n ≤ (if h : R p then Nat.find h - 1 else 0),
        (encS (traj n)).length + 1 ≤
          (if h : R p then 2 * p.length + Nat.find h + 4 else 0) := by
    intro p hp
    have hfind := Nat.find_spec hp
    have hs1 : 1 ≤ Nat.find hp := hfind.1
    have hsome : (universalTMRunFor p (Nat.find hp)).isSome = true := hfind.2
    refine ⟨fun n => (p, n + 1), rfl, ?_, ?_, ?_⟩
    · intro n hn
      rw [dite_eq_left hp] at hn
      have hnot : ¬ (n + 1 ≥ 1 ∧ (universalTMRunFor p (n + 1)).isSome = true) :=
        Nat.find_min hp (by omega)
      have hfalse : (universalTMRunFor p (n + 1)).isSome = false := by
        cases hb : (universalTMRunFor p (n + 1)).isSome
        · rfl
        · exact absurd ⟨by omega, hb⟩ hnot
      simp [step₁, hfalse]
    · dsimp only
      rw [dite_eq_left hp, Nat.sub_add_cancel hs1]
      simp [step₁, hsome]
    · intro n hn
      rw [dite_eq_left hp] at hn ⊢
      change (frame p ++ encUnary (n + 1)).length + 1 ≤ 2 * p.length + Nat.find hp + 4
      simp only [List.length_append, length_frame, encUnary_apply, List.length_replicate]
      omega
  obtain ⟨c, d, k, State, hfinSt, tm, htm⟩ :=
    exists_iterateWhile_option decS hinit hstep hfin htraj_exists
  obtain ⟨c_sim, ⟨Sim⟩⟩ := DescriptionMethod.exists_simulation_ofMultiTapeTM tm
  refine ⟨c * (7 + 3 * copyOverhead) ^ d + 1, d + 1, c_sim, fun t x htx => ?_⟩
  have htb_ne : timeBounded t x ≠ ⊤ := timeBounded_ne_top htx
  obtain ⟨p, hp_run, hplen_nat⟩ := exists_length_eq_timeBoundedNat htb_ne
  have hplen_le : p.length ≤ x.length + copyOverhead := by
    rw [hplen_nat]
    exact timeBoundedNat_le_length_add htx
  have hrun_pos : 1 ≤ t x.length := by omega
  have hR : R p := ⟨t x.length, hrun_pos, Option.isSome_iff_exists.mpr ⟨x, hp_run⟩⟩
  obtain ⟨traj, htraj0, htrajs, htrajDone, hcomp, htime⟩ := htm p hR
  have hfind_spec := Nat.find_spec hR
  have hfind_le : Nat.find hR ≤ t x.length :=
    Nat.find_le ⟨hrun_pos, Option.isSome_iff_exists.mpr ⟨x, hp_run⟩⟩
  have hfind_eq : (universalTMRunFor p (Nat.find hR)).getD [] = x := by
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hfind_spec.2
    have hout_t : out ∈ universalTMRunFor p (t x.length) :=
      universalTMRunFor_mono p hfind_le hout
    have huniq := Option.some.inj (hout_t.symm.trans hp_run)
    rw [hout, huniq]
    rfl
  have htraj_step : ∀ n ≤ (if h : R p then Nat.find h - 1 else 0),
      traj n = (p, n + 1) := by
    intro n hn
    induction n with
    | zero => exact htraj0
    | succ n ih =>
      have h1 := htrajs n (by omega)
      have h2 := ih (by omega)
      rw [dite_eq_left hR] at hn
      have hnot : ¬ (n + 1 ≥ 1 ∧ (universalTMRunFor p (n + 1)).isSome = true) :=
        Nat.find_min hR (by omega)
      have hfalse : (universalTMRunFor p (n + 1)).isSome = false := by
        cases hb : (universalTMRunFor p (n + 1)).isSome
        · rfl
        · exact absurd ⟨by omega, hb⟩ hnot
      rw [h2] at h1
      simp only [step₁, hfalse, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1
      exact h1.symm
  have htraj_end : traj (if h : R p then Nat.find h - 1 else 0) = (p, Nat.find hR) := by
    have h1 := htraj_step _ le_rfl
    rw [dite_eq_left hR] at h1 ⊢
    rw [h1, Nat.sub_add_cancel hfind_spec.1]
  have hfin_val : fin₁ (traj (if h : R p then Nat.find h - 1 else 0)) =
      (x.length, (max 1 x.length, notTrueCodes x)) := by
    rw [htraj_end]
    simp [fin₁, hfind_eq]
  rw [hfin_val] at hcomp
  have hmem_ofM : encQCOutputDesc (x.length, (max 1 x.length, notTrueCodes x)) ∈
      ((DescriptionMethod.ofMultiTapeTM tm).run p).runFor
        (c * ((if h : R p then Nat.find h - 1 else 0) + 1) *
          ((if h : R p then 2 * p.length + Nat.find h + 4 else 0) + p.length + 1) ^ d) :=
    DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr ⟨htime, hcomp⟩
  have hbound : c * ((if h : R p then Nat.find h - 1 else 0) + 1) *
      ((if h : R p then 2 * p.length + Nat.find h + 4 else 0) + p.length + 1) ^ d ≤
      (c * (7 + 3 * copyOverhead) ^ d + 1) * (t x.length + 1) ^ (d + 1) := by
    simp only [dite_eq_left hR, Nat.sub_add_cancel hfind_spec.1]
    have h1 : Nat.find hR ≤ t x.length + 1 := by omega
    have h2 : 2 * p.length + Nat.find hR + 4 + p.length + 1 ≤
        (7 + 3 * copyOverhead) * (t x.length + 1) := by
      have hp_t : p.length ≤ t x.length + copyOverhead := by omega
      have hmul : 3 * copyOverhead + 5 ≤ (3 * copyOverhead + 3) * (t x.length + 1) := by
        nlinarith [hrun_pos]
      nlinarith
    have hpow := Nat.pow_le_pow_left h2 d
    rw [Nat.mul_pow] at hpow
    calc c * Nat.find hR * (2 * p.length + Nat.find hR + 4 + p.length + 1) ^ d
        ≤ c * (t x.length + 1) * ((7 + 3 * copyOverhead) ^ d * (t x.length + 1) ^ d) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c h1) hpow
      _ = c * (7 + 3 * copyOverhead) ^ d * (t x.length + 1) ^ (d + 1) := by ring
      _ ≤ (c * (7 + 3 * copyOverhead) ^ d + 1) * (t x.length + 1) ^ (d + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
  have hmem_sim : encQCOutputDesc (x.length, (max 1 x.length, notTrueCodes x)) ∈
      (universalTM.run (Sim.compile p)).runFor
        ((c * (7 + 3 * copyOverhead) ^ d + 1) * (t x.length + 1) ^ (d + 1)) :=
    Computation.mem_runFor_of_le hbound (Sim.mem_runFor_compile hmem_ofM)
  have hqc_le : QCTimeBounded
      (fun n => (c * (7 + 3 * copyOverhead) ^ d + 1) * (t n + 1) ^ (d + 1))
      1 x ≤ ((Sim.compile p).length : ℕ∞) := by
    refine QCTimeBounded_le_natCast_iff.mpr ⟨Sim.compile p, (max 1 x.length, notTrueCodes x),
      le_rfl, ?_, le_of_eq (outputProb_notTrueCodes x).symm⟩
    exact ⟨_, hmem_sim, decodeQCOutputDesc?_enc _,
      notTrueCodes_wellFormed (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 x.length))
        (le_max_right 1 x.length)⟩
  calc QCTimeBounded (fun n => (c * (7 + 3 * copyOverhead) ^ d + 1) * (t n + 1) ^ (d + 1)) 1 x
      ≤ ((Sim.compile p).length : ℕ∞) := hqc_le
    _ ≤ ((p.length + c_sim : ℕ) : ℕ∞) := by exact_mod_cast Sim.length_compile_le p
    _ = (p.length : ℕ∞) + c_sim := by rw [Nat.cast_add]
    _ = timeBoundedC t x + c_sim := by
      rw [hplen_nat]
      exact congrArg (· + (c_sim : ℕ∞)) (natCast_timeBoundedNat htb_ne)

/-- The universal TM simulation theorem of Arora–Barak Theorem 1.9 (`O(t log t)` clocked simulation
time and space overhead, from `Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`),
supporting Remark 1 (`t' = t log t`) and Theorem 4(2). -/
theorem universal_computableInO_nlogn :
    ComputableInO Universal.universal Universal.eIn Universal.eOut
      (fun i => (Universal.eIn i).length +
        (Universal.descLen i.1 + listMax id i.2.1 + 2) ^ 6 *
          ((i.2.2 + 1) * (Nat.log 2 (i.2.2 + 1) + 1)))
      (fun i => (Universal.eIn i).length +
        (Universal.descLen i.1 + listMax id i.2.1 + 2) ^ 6 *
          ((i.2.2 + 1) * (Nat.log 2 (i.2.2 + 1) + 1))) :=
  Universal.computableInO_universal_nlogn

/-! ### Definition 14: Relative Queasiness Factor Bounds -/

/-- Whenever quantum instance complexity does not exceed classical instance complexity and the
latter is finite, the relative queasiness factor `Ric^{t,t'}(x:L)` is nonnegative. -/
theorem relQueasy_nonneg_of_le {L : Set (List Bool)} {t t' : ℕ → ℕ} {x : List Bool}
    (hle : QicTimeBounded L t' x ≤ icTimeBounded L t x)
    (hic_top : icTimeBounded L t x ≠ ⊤) :
    0 ≤ relQueasy L t t' x := by
  rw [relQueasy_eq]
  have hle_toNat : (QicTimeBounded L t' x).toNat ≤ (icTimeBounded L t x).toNat :=
    ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hic_top] using hle)
  have hdiv : ((QicTimeBounded L t' x).toNat : ℝ) / ((icTimeBounded L t x).toNat : ℝ) ≤ 1 := by
    by_cases h0 : (icTimeBounded L t x).toNat = 0
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact_mod_cast hle_toNat
  linarith

/-- Whenever `0 < Qic^{t'}(x:L)` and `0 < ic^t(x:L)` (both finite), `Ric^{t,t'}(x:L) < 1`. -/
theorem relQueasy_lt_one_of_pos {L : Set (List Bool)} {t t' : ℕ → ℕ} {x : List Bool}
    (hq_pos : 0 < QicTimeBounded L t' x) (hq_top : QicTimeBounded L t' x ≠ ⊤)
    (hic_pos : 0 < icTimeBounded L t x) (hic_top : icTimeBounded L t x ≠ ⊤) :
    relQueasy L t t' x < 1 := by
  rw [relQueasy_eq]
  have hq0 : 0 < (QicTimeBounded L t' x).toNat := by
    rw [← ENat.natCast_toNat hq_top] at hq_pos
    exact_mod_cast hq_pos
  have hi0 : 0 < (icTimeBounded L t x).toNat := by
    rw [← ENat.natCast_toNat hic_top] at hic_pos
    exact_mod_cast hic_pos
  have hdiv : 0 < ((QicTimeBounded L t' x).toNat : ℝ) / ((icTimeBounded L t x).toNat : ℝ) :=
    div_pos (Nat.cast_pos.mpr hq0) (Nat.cast_pos.mpr hi0)
  linarith

/-- Normalized range `Ric^{t,t'}(x:L) ∈ [0, 1)` (Definition 14). -/
theorem relQueasy_mem_Ico {L : Set (List Bool)} {t t' : ℕ → ℕ} {x : List Bool}
    (hq_pos : 0 < QicTimeBounded L t' x) (hq_top : QicTimeBounded L t' x ≠ ⊤)
    (hic_top : icTimeBounded L t x ≠ ⊤) (hle : QicTimeBounded L t' x ≤ icTimeBounded L t x) :
    relQueasy L t t' x ∈ Set.Ico 0 1 :=
  ⟨relQueasy_nonneg_of_le hle hic_top,
    relQueasy_lt_one_of_pos hq_pos hq_top (hq_pos.trans_le hle) hic_top⟩

end Papers.arxiv_2510_01953
