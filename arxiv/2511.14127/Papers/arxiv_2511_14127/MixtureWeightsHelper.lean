module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Binomial
import Papers.arxiv_2511_14127.Continuity
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.Prelim

/-!
# Mixture Weight Helpers and Boundary Cases (Lemma 3.12)

Hoeffding tail for `binPMF`, exact even/odd uniform weight formulas, convexity of total variation
distance under `PMF.bind`, boundary cases `γ ∈ {0, 1}` of Lemma 3.12, combined mixture continuity
from Proposition 3.8, and the unified 1-D block-averaging `L¹` bound.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section


/-- Two-sided Hoeffding tail for `Bin(n, γ)` (`binPMF`). -/
theorem binPMF_hoeffding_two_sided {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ((binPMF n γ h0 h1).toOuterMeasure {k : Fin (n + 1) | δ ≤ |(k : ℝ) / (n : ℝ) - γ|}).toReal ≤
      2 * Real.exp (-(2 * (n : ℝ) * δ ^ 2)) := by
  classical
  have hup := hoeffding_upper hn (fun _ : Fin n => biasedBit γ h0 h1)
    (fun _ b => if b then (1 : ℝ) else 0) (a := 0) (b := 1) (by norm_num) hδ
    (fun _ b => by cases b <;> simp)
  have hlo := hoeffding_lower hn (fun _ : Fin n => biasedBit γ h0 h1)
    (fun _ b => if b then (1 : ℝ) else 0) (a := 0) (b := 1) (by norm_num) hδ
    (fun _ b => by cases b <;> simp)
  have hmean : (∑ _i : Fin n, ∑ b : Bool,
      (biasedBit γ h0 h1 b).toReal * (if b then (1 : ℝ) else 0)) / (n : ℝ) = γ := by
    have hterm : ∑ b : Bool, (biasedBit γ h0 h1 b).toReal * (if b then (1 : ℝ) else 0) = γ := by
      rw [Fintype.sum_bool]
      simp [biasedBit_apply_toReal]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hX : ∀ ω : BitString n, (∑ i : Fin n, if ω i then (1 : ℝ) else 0) = (weight ω : ℝ) :=
    fun ω => by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by cases ω i <;> simp
  simp_rw [hX, hmean, show (1 - 0 : ℝ) ^ 2 = 1 by norm_num, div_one] at hup hlo
  rw [binPMF_toOuterMeasure]
  have hsub : weightFin ⁻¹' {k : Fin (n + 1) | δ ≤ |(k : ℝ) / (n : ℝ) - γ|} ⊆
      {ω : BitString n | δ ≤ (weight ω : ℝ) / (n : ℝ) - γ} ∪
      {ω : BitString n | (weight ω : ℝ) / (n : ℝ) - γ ≤ -δ} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, weightFin_val, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((biasedProduct n γ h0 h1).toOuterMeasure.mono hsub)
  have hunion : ((biasedProduct n γ h0 h1).toOuterMeasure
        ({ω : BitString n | δ ≤ (weight ω : ℝ) / (n : ℝ) - γ} ∪
          {ω : BitString n | (weight ω : ℝ) / (n : ℝ) - γ ≤ -δ})).toReal ≤
      ((biasedProduct n γ h0 h1).toOuterMeasure
        {ω : BitString n | δ ≤ (weight ω : ℝ) / (n : ℝ) - γ}).toReal +
      ((biasedProduct n γ h0 h1).toOuterMeasure
        {ω : BitString n | (weight ω : ℝ) / (n : ℝ) - γ ≤ -δ}).toReal := by
    have hle := MeasureTheory.measure_union_le
      (μ := (biasedProduct n γ h0 h1).toOuterMeasure)
      {ω : BitString n | δ ≤ (weight ω : ℝ) / (n : ℝ) - γ}
      {ω : BitString n | (weight ω : ℝ) / (n : ℝ) - γ ≤ -δ}
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hle
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at htr
  have hpi : biasedProduct n γ h0 h1 = pi (fun _ : Fin n => biasedBit γ h0 h1) := rfl
  rw [hpi] at hunion hmono ⊢
  exact hmono.trans (hunion.trans (by linarith [hup, hlo]))

/-- Exact formula for `weightDist (evenUniform n)` in terms of `binPMF n (1 / 2)`. -/
theorem weightDist_evenUniform_apply_toReal {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    (weightDist (evenUniform n) k).toReal =
      if Even (k : ℕ) then 2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) k).toReal else 0 := by
  classical
  rw [weightDist_apply,
    ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
  trans (∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ)),
      (evenUniform n x).toReal)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : k = weightFin x ↔ weight x = (k : ℕ) := by
      simp [weightFin_val, Fin.ext_iff, eq_comm]
    by_cases h : k = weightFin x
    · simp only [h, ↓reduceIte, hiff.mp h]
    · simp only [h, ↓reduceIte, hiff.not.mp h, ENNReal.toReal_zero]
  by_cases hev : Even (k : ℕ)
  · simp only [hev, ↓reduceIte]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ)),
        (evenUniform n x).toReal = (1 : ℝ) / (2 : ℝ) ^ (n - 1) := by
      intro x hx
      have hxk : weight x = (k : ℕ) := (Finset.mem_filter.mp hx).2
      have hmem : x ∈ evenStrings n := by simp [mem_evenStrings_iff, hxk, hev]
      simp [evenUniform_apply, hmem, card_evenStrings hn]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ))).card =
        n.choose (k : ℕ) := by
      simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) (k : ℕ)
    rw [hcard, binPMF_apply_toReal]
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt), one_div_pow]
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h2pow]
    field_simp [show (2 : ℝ) ^ (n - 1) ≠ 0 by positivity]
  · simp only [hev, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxk : weight x = (k : ℕ) := (Finset.mem_filter.mp hx).2
    have hnot : x ∉ evenStrings n := by simp [mem_evenStrings_iff, hxk, hev]
    simp [evenUniform_apply, hnot]

/-- Exact formula for `weightDist (oddUniform n hn)` in terms of `binPMF n (1 / 2)`. -/
theorem weightDist_oddUniform_apply_toReal {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    (weightDist (oddUniform n hn) k).toReal =
      if Odd (k : ℕ) then 2 * (binPMF n (1 / 2) (by norm_num) (by norm_num) k).toReal else 0 := by
  classical
  rw [weightDist_apply,
    ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
  trans (∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ)),
      (oddUniform n hn x).toReal)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : k = weightFin x ↔ weight x = (k : ℕ) := by
      simp [weightFin_val, Fin.ext_iff, eq_comm]
    by_cases h : k = weightFin x
    · simp only [h, ↓reduceIte, hiff.mp h]
    · simp only [h, ↓reduceIte, hiff.not.mp h, ENNReal.toReal_zero]
  by_cases hodd : Odd (k : ℕ)
  · simp only [hodd, ↓reduceIte]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ)),
        (oddUniform n hn x).toReal = (1 : ℝ) / (2 : ℝ) ^ (n - 1) := by
      intro x hx
      have hxk : weight x = (k : ℕ) := (Finset.mem_filter.mp hx).2
      have hmem : x ∈ oddStrings n := by simp [mem_oddStrings_iff, hxk, hodd]
      simp [oddUniform_apply, hmem, card_oddStrings hn]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ))).card =
        n.choose (k : ℕ) := by
      simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) (k : ℕ)
    rw [hcard, binPMF_apply_toReal]
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt), one_div_pow]
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h2pow]
    field_simp [show (2 : ℝ) ^ (n - 1) ≠ 0 by positivity]
  · simp only [hodd, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxk : weight x = (k : ℕ) := (Finset.mem_filter.mp hx).2
    have hnot : x ∉ oddStrings n := by simp [mem_oddStrings_iff, hxk, hodd]
    simp [oddUniform_apply, hnot]

/-- Convexity of total variation distance under `PMF.bind`. -/
theorem dist_bind_le {ι α : Type*} [Fintype ι] [Fintype α]
    (w : PMF ι) (P Q : ι → PMF α) :
    dist (w.bind P) (w.bind Q) ≤ ∑ i : ι, (w i).toReal * dist (P i) (Q i) := by
  rw [dist_eq]
  have hterm : ∀ x : α,
      |((w.bind P) x).toReal - ((w.bind Q) x).toReal| ≤
        ∑ i : ι, (w i).toReal * |(P i x).toReal - (Q i x).toReal| := fun x => by
    have h1 : ((w.bind P) x).toReal - ((w.bind Q) x).toReal =
        ∑ i : ι, (w i).toReal * ((P i x).toReal - (Q i x).toReal) := by
      simp only [_root_.PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
          (_root_.PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    (∑ x : α, |((w.bind P) x).toReal - ((w.bind Q) x).toReal|) / 2
        ≤ (∑ x : α, ∑ i : ι, (w i).toReal * |(P i x).toReal - (Q i x).toReal|) / 2 := by
          gcongr; exact hterm _
    _ = ∑ i : ι, (w i).toReal * dist (P i) (Q i) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, dist_eq, mul_div_assoc]

/-- Pointwise realization of `dist P Q` as `Pr_P[A] - Pr_Q[A]` on `A = {x | Q x < P x}`. -/
theorem dist_eq_toOuterMeasure_sub_lt {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      (P.toOuterMeasure {x | Q x < P x}).toReal - (Q.toOuterMeasure {x | Q x < P x}).toReal := by
  classical
  let A : Set α := {x | Q x < P x}
  have hsum0 : ∑ x : α, ((P x).toReal - (Q x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, pmf_sum_toReal_eq_one, pmf_sum_toReal_eq_one, sub_self]
  have hpos : ∀ x : α, x ∈ A ↔ (Q x).toReal < (P x).toReal := fun x =>
    (ENNReal.toReal_lt_toReal (_root_.PMF.apply_ne_top Q x) (_root_.PMF.apply_ne_top P x)).symm
  have hsplit : ∑ x : α, |(P x).toReal - (Q x).toReal| =
      2 * ((P.toOuterMeasure A).toReal - (Q.toOuterMeasure A).toReal) := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    have hadd : (∑ x : α, |(P x).toReal - (Q x).toReal|) +
        ∑ x : α, ((P x).toReal - (Q x).toReal) =
        ∑ x : α, 2 * ((@ite ℝ (x ∈ A) (Classical.propDecidable _) (P x).toReal 0) -
          (@ite ℝ (x ∈ A) (Classical.propDecidable _) (Q x).toReal 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · have hlt := (hpos x).mp hx
        simp only [hx, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
        ring
      · have hle : (P x).toReal ≤ (Q x).toReal := not_lt.mp fun h => hx ((hpos x).mpr h)
        simp only [hx, ↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
    rw [hsum0, add_zero] at hadd
    exact hadd
  rw [dist_eq, hsplit]
  ring

/-! ### Case 1: Boundary biases `γ = 0` and `γ = 1` -/

/-- Lemma 3.12 (`lem:close_to_bin_weights_mixture`), case `γ = 0`:
if every component `D i` of `F = w.bind D` is `k`-wise `0`-biased (`k ≥ 1`) outside `T i`
(`|T i| ≤ M_T`) and `dist F D₀ ≤ ε` for symmetric `D₀`, then
`dist (weightDist F) (binPMF n 0) ≤ (|ι| * M_T)^2 / n + 2 * ε`. -/
theorem lem_close_to_bin_weights_zero {ι : Type*} [Fintype ι] {n k M_T : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (w : PMF ι) (D : ι → PMF (BitString n)) (T : ι → Finset (Fin n))
    (hT : ∀ i, (T i).card ≤ M_T)
    (hD : ∀ i, IsKWiseBiased (D i) (T i) k 0 (by norm_num) (by norm_num))
    {D₀ : PMF (BitString n)} (hD₀ : IsSymmetric D₀) {ε : ℝ} (hε : dist (w.bind D) D₀ ≤ ε) :
    dist (weightDist (w.bind D)) (binPMF n 0 (by norm_num) (by norm_num)) ≤
      ((Fintype.card ι * M_T : ℕ) : ℝ) ^ 2 / (n : ℝ) + 2 * ε := by
  classical
  let F := w.bind D
  let Tall : Finset (Fin n) := Finset.univ.biUnion T
  have hTall_card : Tall.card ≤ Fintype.card ι * M_T := by
    calc
      Tall.card ≤ ∑ i : ι, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, M_T := Finset.sum_le_sum fun i _ => hT i
      _ = Fintype.card ι * M_T := by simp
  -- Every bit outside `Tall` is `false` on `F.support`.
  have hzero_out : ∀ (y : BitString n), y ∈ F.support → ∀ j : Fin n, j ∉ Tall → y j = false := by
    intro y hy j hj
    have hFy_ne : F y ≠ 0 := (_root_.PMF.mem_support_iff F y).mp hy
    have hex : ∃ i : ι, w i ≠ 0 ∧ D i y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hFy_ne
      simp only [F, _root_.PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hw : w i = 0
      · simp [hw]
      · simp [hall i hw]
    obtain ⟨i, _, hDiy⟩ := hex
    have hjTi : j ∉ T i := fun h => hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
    have hmarg := hD i {j} (Finset.disjoint_singleton_left.mpr hjTi) (by simp; omega)
    have htrue0 : marginal (D i) {j} (fun _ => true) = 0 := by
      rw [hmarg, pi_apply, Finset.prod_eq_single ⟨j, Finset.mem_singleton_self j⟩]
      · simp [biasedBit_apply]
      · intro ⟨a, ha⟩ _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp ha)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    by_contra hne
    have hyj : y j = true := by cases h : y j <;> simp_all
    have hsum0 : (∑ x : BitString n,
        @ite ℝ≥0∞ ((fun _ : ({j} : Finset (Fin n)) => true) = ({j} : Finset _).restrict x)
          (Classical.propDecidable _) (D i x) 0) = 0 := by
      simpa [marginal_apply] using htrue0
    have hterm0 := (Finset.sum_eq_zero_iff.mp hsum0) y (Finset.mem_univ y)
    have hrest : (fun _ : ({j} : Finset (Fin n)) => true) = ({j} : Finset _).restrict y := by
      ext ⟨a, ha⟩
      have ha' : a = j := Finset.mem_singleton.mp ha
      subst ha'; simp [Finset.restrict, hyj]
    simp only [hrest, ↓reduceIte] at hterm0
    exact hDiy hterm0
  -- Hence every `y ∈ F.support` has `weight y ≤ Tall.card`.
  have hwt_le : ∀ y ∈ F.support, weight y ≤ Tall.card := by
    intro y hy
    rw [weight_eq_subWeight_add_compl Tall y]
    have hcompl0 : subWeight Tallᶜ y = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hzero_out y hy j (Finset.mem_compl.mp hj)]; rfl
    rw [hcompl0, add_zero]
    exact subWeight_le_card Tall y
  -- `dist (weightDist F) (binPMF n 0) = Pr_F[∃ j ∈ Tall, y j = true]`.
  have hbin0 : ∀ k : Fin (n + 1),
      (binPMF n 0 (by norm_num) (by norm_num) k).toReal = if (k : ℕ) = 0 then 1 else 0 :=
        fun k => by
    rw [binPMF_apply_toReal]
    by_cases hk0 : (k : ℕ) = 0
    · simp [hk0]
    · simp [hk0, zero_pow hk0]
  have hdist_eq : dist (weightDist F) (binPMF n 0 (by norm_num) (by norm_num)) =
      (F.toOuterMeasure {y | ∃ j ∈ Tall, y j = true}).toReal := by
    rw [dist_eq]
    have hsum1 : ∑ k : Fin (n + 1), (weightDist F k).toReal = 1 := pmf_sum_toReal_eq_one _
    have h0 : (weightDist F ⟨0, Nat.succ_pos n⟩).toReal ≤ 1 := by
      have hle : (weightDist F ⟨0, Nat.succ_pos n⟩).toReal ≤
          ∑ k : Fin (n + 1), (weightDist F k).toReal :=
        Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _)
      linarith
    have hlhs : (∑ k : Fin (n + 1),
        |(weightDist F k).toReal - (binPMF n 0 (by norm_num) (by norm_num) k).toReal|) / 2 =
        1 - (weightDist F ⟨0, Nat.succ_pos n⟩).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))]
      have h0term : |(weightDist F ⟨0, Nat.succ_pos n⟩).toReal -
          (binPMF n 0 (by norm_num) (by norm_num) ⟨0, Nat.succ_pos n⟩).toReal| =
          1 - (weightDist F ⟨0, Nat.succ_pos n⟩).toReal := by
        rw [hbin0]; simp only [↓reduceIte]; rw [abs_of_nonpos (by linarith)]; ring
      have herase : ∑ k ∈ Finset.univ.erase (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)),
          |(weightDist F k).toReal - (binPMF n 0 (by norm_num) (by norm_num) k).toReal| =
          1 - (weightDist F ⟨0, Nat.succ_pos n⟩).toReal := by
        have hcongr : ∀ k ∈ Finset.univ.erase (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)),
            |(weightDist F k).toReal - (binPMF n 0 (by norm_num) (by norm_num) k).toReal| =
            (weightDist F k).toReal := by
          intro k hk
          have hkne : (k : ℕ) ≠ 0 := by
            intro h0'; exact (Finset.mem_erase.mp hk).1 (Fin.ext h0')
          rw [hbin0, ite_eq_right_iff.mpr (fun h => absurd h hkne), sub_zero,
            abs_of_nonneg ENNReal.toReal_nonneg]
        rw [Finset.sum_congr rfl hcongr]
        have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin (n +
          1) => (weightDist F k).toReal)
          (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))
        linarith
      rw [h0term, herase]; ring
    rw [hlhs]
    have hwt0 : (weightDist F ⟨0, Nat.succ_pos n⟩).toReal =
        (F.toOuterMeasure {y | ¬∃ j ∈ Tall, y j = true}).toReal := by
      rw [weightDist_apply,
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
        toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hFy : F y = 0
      · simp [hFy]
      · have hy : y ∈ F.support := (_root_.PMF.mem_support_iff F y).mpr hFy
        have hiff : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = weightFin y ↔
            ¬∃ j ∈ Tall, y j = true := by
          simp only [weightFin_val, Fin.ext_iff, eq_comm (a := 0)]
          constructor
          · intro hw ⟨j, _, hj⟩
            have hpos : 1 ≤ weight y := by
              rw [weight_eq_sum_toNat]
              have h1 := Finset.single_le_sum (f := fun i : Fin n => (y i).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              simpa [hj] using h1
            omega
          · intro hno
            rw [weight_eq_sum_toNat]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j ∈ Tall
            · have hf : y j = false := by
                cases h : y j
                · rfl
                · exact absurd ⟨j, hj, h⟩ hno
              simp [hf]
            · simp [hzero_out y hy j hj]
        simp only [Set.mem_ofPred_eq, hiff]
        split_ifs <;> simp
    rw [hwt0]
    have hcompl := toOuterMeasure_toReal_add_compl F {y : BitString n | ∃ j ∈ Tall, y j = true}
    have hset : ({y : BitString n | ∃ j ∈ Tall, y j = true} : Set _)ᶜ =
        {y : BitString n | ¬∃ j ∈ Tall, y j = true} := rfl
    rw [hset] at hcompl
    linarith
  -- Bound `Pr_{symmetrize F}[∃ j ∈ Tall, y j = true] ≤ |Tall|^2 / n`.
  have hsym_coord : ∀ j : Fin n,
      ((symmetrize F).toOuterMeasure {y | y j = true}).toReal ≤ (Tall.card : ℝ) / (n : ℝ) := by
    intro j
    have heq_coord : ∀ i : Fin n,
        ((symmetrize F).toOuterMeasure {y | y i = true}).toReal =
        ((symmetrize F).toOuterMeasure {y | y j = true}).toReal := fun i => by
      have hsym := isSymmetric_symmetrize F
      have hperm := hsym (Equiv.swap i j)
      have h1 : (((symmetrize F).map fun x => x ∘ Equiv.swap i j).toOuterMeasure
          {y | y i = true}).toReal = ((symmetrize F).toOuterMeasure {y | y i = true}).toReal := by
        rw [hperm]
      rw [← h1, _root_.PMF.toOuterMeasure_map_apply]
      congr 2; ext x; simp
    have hsum_coord : ∑ i : Fin n, ((symmetrize F).toOuterMeasure {y | y i = true}).toReal =
        ∑ y : BitString n, (symmetrize F y).toReal * (weight y : ℝ) := by
      simp_rw [toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Set.mem_ofPred_eq]
      by_cases h : y i = true <;> simp [h]
    have hwt_sym : ∑ y : BitString n, (symmetrize F y).toReal * (weight y : ℝ) =
        ∑ y : BitString n, (F y).toReal * (weight y : ℝ) := by
      have hw : ∀ P : PMF (BitString n),
          ∑ y : BitString n, (P y).toReal * (weight y : ℝ) =
          ∑ k : Fin (n + 1), (weightDist P k).toReal * (k : ℝ) := fun P => by
        rw [← Finset.sum_fiberwise_of_maps_to (g := weightFin) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hwk : (weightDist P k).toReal =
            ∑ y ∈ Finset.univ.filter (fun y : BitString n => weightFin y = k), (P y).toReal := by
          rw [weightDist_apply,
            ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : weightFin y = k
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hwk, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hwy : weight y = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hy).2
        rw [hwy]
      rw [hw (symmetrize F), hw F, weightDist_symmetrize]
    have hexp_le : ∑ y : BitString n, (F y).toReal * (weight y : ℝ) ≤ (Tall.card : ℝ) := by
      calc
        ∑ y : BitString n, (F y).toReal * (weight y : ℝ)
            ≤ ∑ y : BitString n, (F y).toReal * (Tall.card : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases hFy : F y = 0
              · simp [hFy]
              · exact mul_le_mul_of_nonneg_left
                  (by exact_mod_cast hwt_le y ((_root_.PMF.mem_support_iff F y).mpr hFy))
                  ENNReal.toReal_nonneg
        _ = (Tall.card : ℝ) := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    have hmul : (n : ℝ) * ((symmetrize F).toOuterMeasure {y | y j = true}).toReal ≤
        (Tall.card : ℝ) := by
      have hconst : (n : ℝ) * ((symmetrize F).toOuterMeasure {y | y j = true}).toReal =
          ∑ i : Fin n, ((symmetrize F).toOuterMeasure {y | y i = true}).toReal := by
        simp_rw [heq_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsym_union : ((symmetrize F).toOuterMeasure {y | ∃ j ∈ Tall, y j = true}).toReal ≤
      (Tall.card : ℝ) ^ 2 / (n : ℝ) := by
    rw [toOuterMeasure_apply_toReal]
    have hstep1 : (∑ y : BitString n,
          @ite ℝ (y ∈ ({y : BitString n | ∃ j ∈ Tall, y j = true} : Set _))
            (Classical.propDecidable _) (symmetrize F y).toReal 0) ≤
        ∑ y : BitString n, ∑ j ∈ Tall,
          @ite ℝ (y ∈ ({y : BitString n | y j = true} : Set _))
            (Classical.propDecidable _) (symmetrize F y).toReal 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : ∃ j ∈ Tall, y j = true
      · obtain ⟨j₀, hj₀, hyj₀⟩ := hy
        have hmem : y ∈ ({y : BitString n | ∃ j ∈ Tall, y j = true} : Set _) := ⟨j₀, hj₀, hyj₀⟩
        simp only [hmem, ↓reduceIte]
        have := Finset.single_le_sum
          (f := fun j => @ite ℝ (y ∈ ({y : BitString n | y j = true} : Set _))
            (Classical.propDecidable _) (symmetrize F y).toReal 0)
          (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hj₀
        simpa [hyj₀] using this
      · have hnot : y ∉ ({y : BitString n | ∃ j ∈ Tall, y j = true} : Set _) := hy
        simp only [hnot, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    refine hstep1.trans ?_
    calc
      ∑ y : BitString n, ∑ j ∈ Tall,
          @ite ℝ (y ∈ ({y : BitString n | y j = true} : Set _))
            (Classical.propDecidable _) (symmetrize F y).toReal 0
          = ∑ j ∈ Tall, ((symmetrize F).toOuterMeasure {y | y j = true}).toReal := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (toOuterMeasure_apply_toReal _ _).symm
      _ ≤ ∑ _j ∈ Tall, (Tall.card : ℝ) / (n : ℝ) := Finset.sum_le_sum fun j _ => hsym_coord j
      _ = (Tall.card : ℝ) ^ 2 / (n : ℝ) := by simp [sq, mul_div_assoc]
  have hdist_sym : dist F (symmetrize F) ≤ 2 * ε := by
    have htri := dist_triangle F D₀ (symmetrize F)
    have h1 := dist_symmetrize_le D₀ F
    rw [symmetrize_eq_self_of_isSymmetric hD₀, dist_comm D₀ F] at h1
    linarith
  have hdiff := (abs_le.mp (abs_toOuterMeasure_sub_le_dist F (symmetrize F)
    {y | ∃ j ∈ Tall, y j = true})).2
  have hcard_sq : (Tall.card : ℝ) ^ 2 / (n : ℝ) ≤
      ((Fintype.card ι * M_T : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
    gcongr
  rw [hdist_eq]
  linarith

/-- Lemma 3.12 (`lem:close_to_bin_weights_mixture`), case `γ = 1` (by bitwise negation). -/
theorem lem_close_to_bin_weights_one {ι : Type*} [Fintype ι] {n k M_T : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (w : PMF ι) (D : ι → PMF (BitString n)) (T : ι → Finset (Fin n))
    (hT : ∀ i, (T i).card ≤ M_T)
    (hD : ∀ i, IsKWiseBiased (D i) (T i) k 1 (by norm_num) (by norm_num))
    {D₀ : PMF (BitString n)} (hD₀ : IsSymmetric D₀) {ε : ℝ} (hε : dist (w.bind D) D₀ ≤ ε) :
    dist (weightDist (w.bind D)) (binPMF n 1 (by norm_num) (by norm_num)) ≤
      ((Fintype.card ι * M_T : ℕ) : ℝ) ^ 2 / (n : ℝ) + 2 * ε := by
  classical
  let flip : BitString n → BitString n := fun y i => !y i
  have hflip_inv : Function.Involutive flip := fun y => by ext i; simp [flip]
  let D' : ι → PMF (BitString n) := fun i => (D i).map flip
  let D₀' : PMF (BitString n) := D₀.map flip
  have hD₀'_sym : IsSymmetric D₀' := by
    intro σ
    simp only [D₀', _root_.PMF.map_comp]
    have hcomm : (fun x : BitString n => x ∘ σ) ∘ flip = flip ∘ (fun x => x ∘ σ) := rfl
    rw [hcomm, ← _root_.PMF.map_comp, hD₀ σ]
  have hbind : (w.bind D).map flip = w.bind D' := by
    simp [D', _root_.PMF.map_bind]
  have hε' : dist (w.bind D') D₀' ≤ ε := by
    rw [← hbind]
    exact (dist_map_le (w.bind D) D₀ flip).trans hε
  have hD' : ∀ i, IsKWiseBiased (D' i) (T i) k 0 (by norm_num) (by norm_num) := by
    intro i S hST hSk
    have hmarg := hD i S hST hSk
    let flipS : (S → Bool) → (S → Bool) := fun z s => !z s
    have hcomp : marginal (D' i) S = (marginal (D i) S).map flipS := by
      rw [marginal_map_eq (α := fun _ => Bool), marginal_map (α := fun _ => Bool)]; rfl
    rw [hcomp, hmarg]
    ext z
    rw [_root_.PMF.map_apply, tsum_fintype, pi_apply, Finset.sum_eq_single (flipS z)]
    · split_ifs with h
      · rw [pi_apply]
        refine Finset.prod_congr rfl fun s _ => ?_
        cases hzs : z s <;> simp [flipS, hzs, biasedBit_apply]
      · exact absurd (by ext s; simp [flipS]) h
    · intro y _ hy
      have hne : z ≠ flipS y := fun hEq => hy (by rw [hEq]; ext s; simp [flipS])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0bd := lem_close_to_bin_weights_zero hn hk w D' T hT hD' hD₀'_sym hε'
  -- Bitwise negation preserves `weightDist` distance and maps `binPMF n 1` to `binPMF n 0`.
  let revFin : Fin (n + 1) → Fin (n + 1) := fun k => ⟨n - k.1, by omega⟩
  have hwt_flip : ∀ x : BitString n, weightFin (flip x) = revFin (weightFin x) := fun x => by
    ext
    simp only [weightFin_val, revFin, weight_eq_sum_toNat, flip]
    have hsum : (∑ i : Fin n, (!x i).toNat) + (∑ i : Fin n, (x i).toNat) = n := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, (!x i).toNat + (x i).toNat = 1 := fun i => by cases x i <;> simp
      simp [h1]
    omega
  have hrev_inv : Function.Involutive revFin := fun k => by ext; simp [revFin]; omega
  have hmap_w : ∀ P : PMF (BitString n), weightDist (P.map flip) = (weightDist P).map revFin :=
    fun P => by
      rw [weightDist_map_eq, weightDist_map]
      congr 1; funext x; exact hwt_flip x
  have hbin10 : (binPMF n 1 (by norm_num) (by norm_num)).map revFin =
      binPMF n 0 (by norm_num) (by norm_num) := by
    rw [← weightDist_biasedProduct, ← hmap_w, ← weightDist_biasedProduct]
    congr 1
    ext x
    rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single (flip x)]
    · simp only [hflip_inv x, ↓reduceIte, biasedProduct_apply]
      have hw : weight (flip x) = n - weight x := congrArg Fin.val (hwt_flip x)
      rw [hw, Nat.sub_sub_self (weight_le_length x), mul_comm]; norm_num
    · intro y _ hy
      have hne : x ≠ flip y := fun h => hy (by rw [h, hflip_inv])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdist_eq : dist (weightDist (w.bind D)) (binPMF n 1 (by norm_num) (by norm_num)) =
      dist (weightDist (w.bind D')) (binPMF n 0 (by norm_num) (by norm_num)) := by
    rw [← hbind, hmap_w, ← hbin10]
    exact le_antisymm
      (by
        have h1 := dist_map_le ((weightDist (w.bind D)).map revFin)
          ((binPMF n 1 (by norm_num) (by norm_num)).map revFin) revFin
        simp only [_root_.PMF.map_comp] at h1
        have hid : revFin ∘ revFin = id := funext hrev_inv
        simpa [hid, _root_.PMF.map_id] using h1)
      (dist_map_le _ _ revFin)
  rw [hdist_eq]
  exact h0bd

/-! ### Combining `prop_continuity` across a finite mixture -/

/-- Combines Proposition 3.8 (`prop_continuity`) across a finite mixture
`F = w.bind (outputDist ∘ f)`: produces a smooth distribution `W` with `dist F W ≤ 4 * ε` whenever
`dist F D ≤ ε < 1 / 4` and `n` is sufficiently large in terms of `d, |ι|, ε`. -/
theorem combine_continuity_mixture (d : ℕ) (hd : 1 ≤ d) :
    ∃ (N₀ : ℕ) (c_exp C_cont : ℝ), 0 < c_exp ∧ 0 < C_cont ∧
    ∀ {ι : Type*} [Fintype ι] {m n : ℕ} (_ : N₀ ≤ n)
      (a : Fin (2 ^ d + 1)) (_ : 1 ≤ (a : ℕ)) (_ : (a : ℕ) < 2 ^ d)
      (w : PMF ι) (f : ι → BitString m → BitString n), (∀ i, IsLocal d (f i)) →
      ∀ {D : PMF (BitString n)}, IsSymmetric D →
        (∀ x : BitString n, x ∈ D.support →
          |(weight x : ℝ) - ((a : ℝ) / (2 : ℝ) ^ d) * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ)) →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
          Real.exp (-c_exp * (n : ℝ)) ≤ 1 / 2 →
          (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ)) ≤ ε →
          dist (w.bind fun i => outputDist (f i)) D ≤ ε →
          ∃ W : PMF (BitString n),
            dist (w.bind fun i => outputDist (f i)) W ≤ 4 * ε ∧
            ∀ (w₀ Δ : ℤ),
              ((a : ℝ) / (2 : ℝ) ^ d ≠ 1 / 2 ∨ Even Δ) →
              |(W.toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
                (W.toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal| ≤
                C_cont * (|(Δ : ℝ)| / (n : ℝ)) := by
  obtain ⟨N₀, c_exp, C_cont, hc_pos, hC_pos, hcont⟩ := prop_continuity d hd
  refine ⟨N₀, c_exp, C_cont, hc_pos, hC_pos, ?_⟩
  intro ι _ m n hnN₀ a ha1 ha2 w f hf D hDsym hDsupp ε hε0 hε4 hexp_half hcard_exp hdist_FD
  classical
  have hcomp : ∀ i : ι, ∃ (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (E W : PMF (BitString n)),
      outputDist (f i) = (biasedBit ν hν0 hν1).bind (fun b => if b then E else W) ∧
      (1 - Real.exp (-c_exp * (n : ℝ)) ≤ dist E D) ∧
      (∀ (w₀ Δ : ℤ), ((a : ℝ) / (2 : ℝ) ^ d ≠ 1 / 2 ∨ Even Δ) →
        |(W.toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
          (W.toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal| ≤
          C_cont * (|(Δ : ℝ)| / (n : ℝ))) := fun i => by
    obtain ⟨ν, hν0, hν1, E, W, hmix, hED, hW⟩ := hcont hnN₀ a ha1 ha2 (f i) (hf i)
    exact ⟨ν, hν0, hν1, E, W, hmix, hED D hDsym hDsupp, hW⟩
  choose ν hν0 hν1 E Wi hmix hED hWi using hcomp
  let F := w.bind fun i => outputDist (f i)
  let lamTot : ℝ := ∑ i : ι, (w i).toReal * ν i
  have hlam0 : 0 ≤ lamTot :=
    Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (hν0 i)
  -- Bound `lamTot ≤ 4 * ε` using `A := ⋃ i, {x | D x < E i x}`.
  let Ai : ι → Set (BitString n) := fun i => {x | D x < E i x}
  let A : Set (BitString n) := ⋃ i : ι, Ai i
  have hEA : ∀ i : ι, 1 - Real.exp (-c_exp * (n : ℝ)) ≤ ((E i).toOuterMeasure A).toReal :=
    fun i => by
    have hdist_eq := dist_eq_toOuterMeasure_sub_lt (E i) D
    have hE_ge : 1 - Real.exp (-c_exp * (n : ℝ)) ≤ ((E i).toOuterMeasure (Ai i)).toReal := by
      have hDnn : 0 ≤ (D.toOuterMeasure (Ai i)).toReal := ENNReal.toReal_nonneg
      linarith [hED i, hdist_eq]
    exact hE_ge.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((E i).toOuterMeasure.mono (Set.subset_iUnion Ai i)))
  have hDA : (D.toOuterMeasure A).toReal ≤ (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ)) := by
    have hDAi : ∀ i : ι, (D.toOuterMeasure (Ai i)).toReal ≤ Real.exp (-c_exp * (n : ℝ)) :=
      fun i => by
      have hdist_eq := dist_eq_toOuterMeasure_sub_lt (E i) D
      have hE_le1 : ((E i).toOuterMeasure (Ai i)).toReal ≤ 1 := by
        rw [toOuterMeasure_apply_toReal]
        exact (Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
          (le_of_eq (pmf_sum_toReal_eq_one _))
      linarith [hED i, hdist_eq]
    rw [toOuterMeasure_apply_toReal]
    have hstep1 : (∑ x : BitString n,
          @ite ℝ (x ∈ A) (Classical.propDecidable _) (D x).toReal 0) ≤
        ∑ x : BitString n, ∑ i : ι,
          @ite ℝ (x ∈ Ai i) (Classical.propDecidable _) (D x).toReal 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ A
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
        simp only [hx, ↓reduceIte]
        have := Finset.single_le_sum
          (f := fun i : ι => @ite ℝ (x ∈ Ai i) (Classical.propDecidable _) (D x).toReal 0)
          (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ i₀)
        simpa [hi₀] using this
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    refine hstep1.trans ?_
    calc
      ∑ x, ∑ i : ι, @ite ℝ (x ∈ Ai i) (Classical.propDecidable _) (D x).toReal 0
          = ∑ i : ι, (D.toOuterMeasure (Ai i)).toReal := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (toOuterMeasure_apply_toReal _ _).symm
      _ ≤ ∑ _i : ι, Real.exp (-c_exp * (n : ℝ)) := Finset.sum_le_sum fun i _ => hDAi i
      _ = (Fintype.card ι : ℝ) * Real.exp (-c_exp * (n : ℝ)) := by simp
  have hFA : lamTot * (1 - Real.exp (-c_exp * (n : ℝ))) ≤ (F.toOuterMeasure A).toReal := by
    rw [show F = w.bind (fun i => outputDist (f i)) from rfl, toOuterMeasure_bind_toReal,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hmix i, toOuterMeasure_bind_toReal, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, biasedBit_apply_toReal]
    have hWnn : 0 ≤ (1 - ν i) * ((Wi i).toOuterMeasure A).toReal :=
      mul_nonneg (sub_nonneg.mpr (hν1 i)) ENNReal.toReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left (hEA i) (hν0 i)
    have h2 : ν i * (1 - Real.exp (-c_exp * (n : ℝ))) ≤
        ν i * ((E i).toOuterMeasure A).toReal + (1 - ν i) * ((Wi i).toOuterMeasure A).toReal := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (ENNReal.toReal_nonneg : 0 ≤ (w i).toReal)
    linarith
  have hFD_A := (abs_le.mp (abs_toOuterMeasure_sub_le_dist F D A)).2
  have hlam_le : lamTot ≤ 4 * ε := by
    have h1 : lamTot * (1 / 2 : ℝ) ≤ lamTot * (1 - Real.exp (-c_exp * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0
    linarith [h1, hFA, hDA, hcard_exp, hFD_A, hdist_FD]
  have h1mlam_pos : 0 < 1 - lamTot := by linarith
  -- Construct the smooth normalized mixture `W`.
  let Wfun : BitString n → ℝ := fun x =>
    (∑ i : ι, (w i).toReal * (1 - ν i) * (Wi i x).toReal) / (1 - lamTot)
  have hWfun_nn : ∀ x, 0 ≤ Wfun x := fun x =>
    div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hν1 i))) ENNReal.toReal_nonneg)
      h1mlam_pos.le
  have hWfun_sum : ∑ x : BitString n, Wfun x = 1 := by
    simp only [Wfun, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hnum : ∑ i : ι, ∑ x : BitString n, (w i).toReal * (1 - ν i) * (Wi i x).toReal =
        1 - lamTot := by
      have hinner : ∀ i : ι,
          ∑ x : BitString n, (w i).toReal * (1 - ν i) * (Wi i x).toReal =
          (w i).toReal - (w i).toReal * ν i := fun i => by
        rw [← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]; ring
      simp_rw [hinner, Finset.sum_sub_distrib, pmf_sum_toReal_eq_one]
      rfl
    rw [hnum, div_self h1mlam_pos.ne']
  let W : PMF (BitString n) := _root_.PMF.ofFintype (fun x => ENNReal.ofReal (Wfun x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hWfun_nn x), hWfun_sum, ENNReal.ofReal_one])
  have hW_apply : ∀ x, (W x).toReal = Wfun x := fun x =>
    ENNReal.toReal_ofReal (hWfun_nn x)
  refine ⟨W, ?_, ?_⟩
  · -- `dist F W ≤ lamTot ≤ 4 * ε`.
    have hF_split : ∀ x : BitString n, (F x).toReal =
        (∑ i : ι, (w i).toReal * ν i * (E i x).toReal) + (1 - lamTot) * (W x).toReal := fun x => by
      rw [hW_apply]
      simp only [Wfun, mul_div_cancel₀ _ h1mlam_pos.ne']
      simp only [F, _root_.PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
          (_root_.PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmix i, _root_.PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
          (_root_.PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp only [↓reduceIte, Bool.false_eq_true, biasedBit_apply_toReal]
      ring
    rw [dist_eq]
    have hpt : ∀ x : BitString n, |(F x).toReal - (W x).toReal| ≤
        (∑ i : ι, (w i).toReal * ν i * (E i x).toReal) + lamTot * (W x).toReal := fun x => by
      rw [hF_split x]
      have hrew : (∑ i : ι, (w i).toReal * ν i * (E i x).toReal) +
          (1 - lamTot) * (W x).toReal - (W x).toReal =
          (∑ i : ι, (w i).toReal * ν i * (E i x).toReal) - lamTot * (W x).toReal := by ring
      rw [hrew]
      have h1 : 0 ≤ ∑ i : ι, (w i).toReal * ν i * (E i x).toReal :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hν0 i)) ENNReal.toReal_nonneg
      have h2 : 0 ≤ lamTot * (W x).toReal := mul_nonneg hlam0 ENNReal.toReal_nonneg
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
    calc
      (∑ x, |(F x).toReal - (W x).toReal|) / 2
          ≤ (∑ x, ((∑ i : ι, (w i).toReal * ν i * (E i x).toReal) +
              lamTot * (W x).toReal)) / 2 := by
            gcongr; exact hpt _
      _ = lamTot := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, pmf_sum_toReal_eq_one,
              mul_one]
            have hEsum : ∑ i : ι, ∑ x : BitString n, (w i).toReal * ν i * (E i x).toReal =
                lamTot := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]
            rw [hEsum]; ring
      _ ≤ 4 * ε := hlam_le
  · -- Continuity of `W` inherited from `Wi`.
    intro w₀ Δ hpar
    have hW_ev : ∀ u : ℤ, (W.toOuterMeasure {x | (weight x : ℤ) = u}).toReal =
        (∑ i : ι, (w i).toReal * (1 - ν i) *
          ((Wi i).toOuterMeasure {x | (weight x : ℤ) = u}).toReal) / (1 - lamTot) := fun u => by
      rw [toOuterMeasure_apply_toReal]
      trans (∑ x : BitString n,
          (∑ i : ι, (w i).toReal * (1 - ν i) *
            (@ite ℝ (x ∈ ({x : BitString n | (weight x : ℤ) = u} : Set _))
              (Classical.propDecidable _) (Wi i x).toReal 0)) / (1 - lamTot))
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ ({x : BitString n | (weight x : ℤ) = u} : Set _)
        · simp only [hx, ↓reduceIte, hW_apply, Wfun]
        · simp [hx]
      · rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← toOuterMeasure_apply_toReal]
    rw [hW_ev w₀, hW_ev (w₀ + Δ), ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos h1mlam_pos]
    have hnum_le : |∑ i : ι, ((w i).toReal * (1 - ν i) *
          ((Wi i).toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
        (w i).toReal * (1 - ν i) *
          ((Wi i).toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal)| ≤
        (1 - lamTot) * (C_cont * (|(Δ : ℝ)| / (n : ℝ))) := by
      calc
        |∑ i : ι, _| ≤ ∑ i : ι, |(w i).toReal * (1 - ν i) *
            (((Wi i).toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
              ((Wi i).toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun i _ => by ring_nf))
        _ = ∑ i : ι, (w i).toReal * (1 - ν i) *
            |((Wi i).toOuterMeasure {x | (weight x : ℤ) = w₀}).toReal -
              ((Wi i).toOuterMeasure {x | (weight x : ℤ) = w₀ + Δ}).toReal| := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [abs_mul,
                abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hν1 i)))]
        _ ≤ ∑ i : ι, (w i).toReal * (1 - ν i) * (C_cont * (|(Δ : ℝ)| / (n : ℝ))) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hWi i w₀ Δ hpar)
                (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hν1 i)))
        _ = (1 - lamTot) * (C_cont * (|(Δ : ℝ)| / (n : ℝ))) := by
              rw [← Finset.sum_mul]
              congr 1
              have h1 : ∑ i : ι, (w i).toReal * (1 - ν i) =
                  (∑ i : ι, (w i).toReal) - ∑ i : ι, (w i).toReal * ν i := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
              rw [h1, pmf_sum_toReal_eq_one]
    exact (div_le_iff₀ h1mlam_pos).mpr (by linarith)

/-! ### Unified 1-D block-averaging engine (stride `s = 1` and `s = 2`) -/

/-- Unified 1-D block-averaging `L¹` bound for two nonnegative weight functions `p, q` supported on
a residue class `w % s = r₀` (`s ≥ 1`, `r₀ < s`): decomposes `{0, ..., n}` into `M_blk` interior
blocks of stride-`s` cardinality `L ≥ 1` covering `[A, A + M_blk * (s * L))` plus the exterior. -/
theorem l1_sub_le_of_step_smooth_blocks {n s r₀ A L M_blk : ℕ} (hs : 1 ≤ s) (hr₀ : r₀ < s)
    (hL : 1 ≤ L) (hAmod : A % s = 0) (hB_le : A + M_blk * (s * L) ≤ n + 1)
    (p q e : Fin (n + 1) → ℝ)
    (hp_nn : ∀ w, 0 ≤ p w) (hq_nn : ∀ w, 0 ≤ q w) (he_nn : ∀ w, 0 ≤ e w)
    (hp_supp : ∀ w : Fin (n + 1), w.1 % s ≠ r₀ → p w = 0)
    (hq_supp : ∀ w : Fin (n + 1), w.1 % s ≠ r₀ → q w = 0)
    {C_sm K_int : ℝ} (hC_sm : 0 ≤ C_sm)
    (hp_sm : ∀ u v : Fin (n + 1), u.1 % s = r₀ → v.1 % s = r₀ →
      |p u - p v| ≤ C_sm * |(u : ℝ) - (v : ℝ)|)
    (hq_sm : ∀ u v : Fin (n + 1), u.1 % s = r₀ → v.1 % s = r₀ →
      |q u - q v| ≤ C_sm * |(u : ℝ) - (v : ℝ)|)
    (hblock_int : ∀ j : Fin M_blk,
      let lo : ℕ := A + j.1 * (s * L)
      let hi : ℕ := lo + s * L
      let J : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun w : Fin (n + 1) => lo ≤ w.1 ∧ w.1 < hi ∧ w.1 % s = r₀
      |(∑ w ∈ J, p w) - (∑ w ∈ J, q w)| ≤ K_int + ∑ w ∈ J, e w) :
    let B : ℕ := A + M_blk * (s * L)
    let Ext : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun w : Fin (n + 1) => w.1 < A ∨ B ≤ w.1
    ∑ w : Fin (n + 1), |p w - q w| ≤
      (∑ w ∈ Ext, p w) + (∑ w ∈ Ext, q w) +
      (M_blk : ℝ) * (2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int) +
      ∑ w : Fin (n + 1), e w := by
  classical
  intro B Ext
  let blk : Fin M_blk → Finset (Fin (n + 1)) := fun j =>
    Finset.univ.filter fun w : Fin (n + 1) =>
      A + j.1 * (s * L) ≤ w.1 ∧ w.1 < A + j.1 * (s * L) + s * L ∧ w.1 % s = r₀
  -- Each block `blk j` has exact cardinality `L`.
  have hblk_card : ∀ j : Fin M_blk, (blk j).card = L := fun j => by
    have hhi_le : A + j.1 * (s * L) + s * L ≤ n + 1 := by
      have hj : j.1 + 1 ≤ M_blk := j.2
      have h1 : (j.1 + 1) * (s * L) ≤ M_blk * (s * L) := Nat.mul_le_mul_right _ hj
      rw [add_mul, one_mul] at h1
      omega
    have hbij : (blk j).card = (Finset.univ : Finset (Fin L)).card := by
      refine Finset.card_bij
        (fun w hw => ⟨(w.1 - (A + j.1 * (s * L))) / s, by
          have hw' := (Finset.mem_filter.mp hw).2
          exact Nat.div_lt_of_lt_mul (by omega)⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ hEq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        have hdiv : (w₁.1 - (A + j.1 * (s * L))) / s = (w₂.1 - (A + j.1 * (s * L))) / s :=
          congrArg Fin.val hEq
        have hlo_mod : (A + j.1 * (s * L)) % s = 0 := by
          rw [Nat.add_mod, hAmod, show j.1 * (s * L) = s * (j.1 * L) by ring, Nat.mul_mod_right]
          simp
        have hm1 : (w₁.1 - (A + j.1 * (s * L))) % s = r₀ := by
          have hadd : (w₁.1 - (A + j.1 * (s * L))) + (A + j.1 * (s * L)) = w₁.1 :=
            Nat.sub_add_cancel h1.1
          have hmod := congrArg (· % s) hadd
          rw [Nat.add_mod, hlo_mod, add_zero, Nat.mod_mod] at hmod
          rw [hmod, h1.2.2]
        have hm2 : (w₂.1 - (A + j.1 * (s * L))) % s = r₀ := by
          have hadd : (w₂.1 - (A + j.1 * (s * L))) + (A + j.1 * (s * L)) = w₂.1 :=
            Nat.sub_add_cancel h2.1
          have hmod := congrArg (· % s) hadd
          rw [Nat.add_mod, hlo_mod, add_zero, Nat.mod_mod] at hmod
          rw [hmod, h2.2.2]
        have hsub_eq : w₁.1 - (A + j.1 * (s * L)) = w₂.1 - (A + j.1 * (s * L)) := by
          have d1 := (Nat.div_add_mod (w₁.1 - (A + j.1 * (s * L))) s).symm
          have d2 := (Nat.div_add_mod (w₂.1 - (A + j.1 * (s * L))) s).symm
          rw [d1, d2, hdiv, hm1, hm2]
        exact Fin.ext (by omega)
      · intro t _
        let val : ℕ := A + j.1 * (s * L) + s * t.1 + r₀
        have hval_lt : val < n + 1 := by
          have ht : t.1 + 1 ≤ L := t.2
          have h1 : s * t.1 + r₀ < s * L := by
            have : s * t.1 + s ≤ s * L := by rw [← mul_add_one]; exact Nat.mul_le_mul_left s ht
            omega
          omega
        refine ⟨⟨val, hval_lt⟩, ?_, ?_⟩
        · simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, val]
          refine ⟨by omega, ?_, ?_⟩
          · have ht : t.1 + 1 ≤ L := t.2
            have : s * t.1 + s ≤ s * L := by rw [← mul_add_one]; exact Nat.mul_le_mul_left s ht
            omega
          · have hlo_mod : (A + j.1 * (s * L)) % s = 0 := by
              rw [Nat.add_mod, hAmod, show j.1 * (s * L) = s * (j.1 * L) by ring, Nat.mul_mod_right]
              simp
            rw [Nat.add_mod (A + j.1 * (s * L) + s * t.1) r₀,
              Nat.add_mod (A + j.1 * (s * L)) (s * t.1), hlo_mod, Nat.mul_mod_right]
            simp [Nat.mod_eq_of_lt hr₀]
        · ext; dsimp [val]
          rw [show A + j.1 * (s * L) + s * t.1 + r₀ - (A + j.1 * (s * L)) =
              r₀ + s * t.1 by omega, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hr₀, zero_add]
    simpa using hbij
  -- Bound the L1 error inside each block `blk j`.
  have hblk_l1 : ∀ j : Fin M_blk,
      ∑ w ∈ blk j, |p w - q w| ≤
        2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int + ∑ w ∈ blk j, e w := fun j => by
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hcard_r : ((blk j).card : ℝ) = (L : ℝ) := by exact_mod_cast hblk_card j
    have hdev : ∀ (f : Fin (n + 1) → ℝ),
        (∀ u v : Fin (n + 1), u.1 % s = r₀ → v.1 % s = r₀ →
          |f u - f v| ≤ C_sm * |(u : ℝ) - (v : ℝ)|) →
        ∀ w ∈ blk j, |f w - (∑ y ∈ blk j, f y) / (L : ℝ)| ≤ C_sm * (s : ℝ) * (L : ℝ) := by
      intro f hf w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have hdiff : f w - (∑ y ∈ blk j, f y) / (L : ℝ) =
          (∑ y ∈ blk j, (f w - f y)) / (L : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_r, sub_div,
          mul_div_cancel_left₀ _ hLpos.ne']
      rw [hdiff, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
      calc
        |∑ y ∈ blk j, (f w - f y)| ≤ ∑ y ∈ blk j, |f w - f y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ blk j, (C_sm * ((s : ℝ) * (L : ℝ))) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hy' := (Finset.mem_filter.mp hy).2
              refine (hf w y hw'.2.2 hy'.2.2).trans ?_
              have habs : |(w : ℝ) - (y : ℝ)| ≤ (s : ℝ) * (L : ℝ) := by
                have h1 : (A + j.1 * (s * L) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw'.1
                have h2 : (w : ℝ) < (A + j.1 * (s * L) : ℝ) + (s : ℝ) * (L : ℝ) := by
                  exact_mod_cast hw'.2.1
                have h3 : (A + j.1 * (s * L) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy'.1
                have h4 : (y : ℝ) < (A + j.1 * (s * L) : ℝ) + (s : ℝ) * (L : ℝ) := by
                  exact_mod_cast hy'.2.1
                rw [abs_le]; constructor <;> linarith
              exact mul_le_mul_of_nonneg_left habs hC_sm
        _ = C_sm * (s : ℝ) * (L : ℝ) * (L : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_r]; ring
    calc
      ∑ w ∈ blk j, |p w - q w|
          ≤ ∑ w ∈ blk j, (|p w - (∑ y ∈ blk j, p y) / (L : ℝ)| +
              |(∑ y ∈ blk j, p y) / (L : ℝ) - (∑ y ∈ blk j, q y) / (L : ℝ)| +
              |(∑ y ∈ blk j, q y) / (L : ℝ) - q w|) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have h1 := abs_sub_le (p w) ((∑ y ∈ blk j, p y) / (L : ℝ)) (q w)
            have h2 := abs_sub_le ((∑ y ∈ blk j, p y) / (L : ℝ))
              ((∑ y ∈ blk j, q y) / (L : ℝ)) (q w)
            linarith
      _ ≤ ∑ _w ∈ blk j, (2 * C_sm * (s : ℝ) * (L : ℝ) +
            |(∑ y ∈ blk j, p y) - (∑ y ∈ blk j, q y)| / (L : ℝ)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hp1 := hdev p hp_sm w hw
            have hq1 := hdev q hq_sm w hw
            rw [abs_sub_comm ((∑ y ∈ blk j, q y) / (L : ℝ)) (q w), ← sub_div, abs_div,
              abs_of_pos hLpos]
            linarith
      _ = 2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + |(∑ y ∈ blk j, p y) - (∑ y ∈ blk j, q y)| := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_r, mul_add, mul_div_cancel₀ _ hLpos.ne']
            ring
      _ ≤ 2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int + ∑ w ∈ blk j, e w := by
            linarith [hblock_int j]
  -- Blocks `blk j` are pairwise disjoint and cover `{w ∈ [A, B) | w % s = r₀}`.
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M_blk)) blk := by
    intro j₁ _ j₂ _ hne
    change Disjoint (blk j₁) (blk j₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have : (j₁.1 + 1) * (s * L) ≤ j₂.1 * (s * L) := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this; omega
    · have : (j₂.1 + 1) * (s * L) ≤ j₁.1 * (s * L) := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this; omega
  let IntSet : Finset (Fin (n + 1)) := Finset.univ.biUnion blk
  have hInt_eq : IntSet = Finset.univ.filter fun w : Fin (n + 1) =>
      A ≤ w.1 ∧ w.1 < B ∧ w.1 % s = r₀ := by
    ext w
    simp only [IntSet, Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_filter]
    constructor
    · rintro ⟨j, hlo, hhi, hmod⟩
      have hj : j.1 + 1 ≤ M_blk := j.2
      have h1 : (j.1 + 1) * (s * L) ≤ M_blk * (s * L) := Nat.mul_le_mul_right _ hj
      rw [add_mul, one_mul] at h1
      exact ⟨by omega, by omega, hmod⟩
    · rintro ⟨hA, hB, hmod⟩
      have hsL_pos : 0 < s * L := Nat.mul_pos (by omega) (by omega)
      let jv : ℕ := (w.1 - A) / (s * L)
      have hjlt : jv < M_blk := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      refine ⟨⟨jv, hjlt⟩, ?_, ?_, hmod⟩
      · have h1 := Nat.mul_div_le (w.1 - A) (s * L)
        rw [mul_comm] at h1; dsimp [jv]; omega
      · have h1 := Nat.lt_mul_div_succ (w.1 - A) hsL_pos
        rw [mul_comm, add_mul, one_mul] at h1; dsimp [jv]; omega
  have hInt_disj_Ext : Disjoint IntSet Ext := by
    rw [hInt_eq, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (Finset.mem_filter.mp hw1).2
    have h2 := (Finset.mem_filter.mp hw2).2
    omega
  have hsum_all : ∑ w : Fin (n + 1), |p w - q w| =
      (∑ w ∈ Ext, |p w - q w|) + ∑ w ∈ IntSet, |p w - q w| := by
    have hother : ∀ w : Fin (n + 1), w ∉ Ext ∪ IntSet → |p w - q w| = 0 := by
      intro w hw
      rw [Finset.mem_union, hInt_eq] at hw
      push Not at hw
      simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt, not_le] at hw
      have hmod : w.1 % s ≠ r₀ := fun h => hw.2 ⟨hw.1.1, hw.1.2, h⟩
      rw [hp_supp w hmod, hq_supp w hmod, sub_self, abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Ext ∪ IntSet)) (fun w _ hw => hother w hw),
      Finset.sum_union hInt_disj_Ext.symm]
  have hext_le : ∑ w ∈ Ext, |p w - q w| ≤ (∑ w ∈ Ext, p w) + (∑ w ∈ Ext, q w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp_nn w), abs_of_nonneg (hq_nn w)])
  have hint_le : ∑ w ∈ IntSet, |p w - q w| ≤
      (M_blk : ℝ) * (2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int) + ∑ w : Fin (n + 1), e w := by
    rw [show IntSet = Finset.univ.biUnion blk from rfl, Finset.sum_biUnion hdisj]
    calc
      ∑ j : Fin M_blk, ∑ w ∈ blk j, |p w - q w|
          ≤ ∑ j : Fin M_blk, (2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int + ∑ w ∈ blk j, e w) :=
            Finset.sum_le_sum fun j _ => hblk_l1 j
      _ = (M_blk : ℝ) * (2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int) +
            ∑ w ∈ IntSet, e w := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_biUnion hdisj]
      _ ≤ (M_blk : ℝ) * (2 * C_sm * (s : ℝ) * (L : ℝ) ^ 2 + K_int) +
            ∑ w : Fin (n + 1), e w :=
            add_le_add le_rfl (Finset.sum_le_univ_sum_of_nonneg he_nn)
  linarith

/-! ### Elementary real analytic helpers for polylog / power comparison -/

theorem log_pow_div_rpow_le {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) (P : ℕ) :
    (Real.log x) ^ P ≤ ((P : ℝ) / α) ^ P * x ^ α := by
  by_cases hP : P = 0
  · subst hP
    simp only [pow_zero, CharP.cast_eq_zero, zero_div, one_mul]
    exact Real.one_le_rpow hx hα.le
  · have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
    have hβ : 0 < α / (P : ℝ) := div_pos hα hPpos
    have hlog_le : Real.log x ≤ x ^ (α / (P : ℝ)) / (α / (P : ℝ)) := by
      have h1 : Real.log (x ^ (α / (P : ℝ))) ≤ x ^ (α / (P : ℝ)) := by
        have hle := Real.log_le_sub_one_of_pos
          (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) (α / (P : ℝ)))
        linarith
      rw [Real.log_rpow (by linarith)] at h1
      exact (le_div_iff₀' hβ).mpr h1
    have hpow := pow_le_pow_left₀ (Real.log_nonneg hx) hlog_le P
    refine hpow.trans (le_of_eq ?_)
    rw [div_pow, ← Real.rpow_natCast (x ^ (α / (P : ℝ))) P, ← Real.rpow_mul (by linarith),
      div_mul_cancel₀ _ hPpos.ne', div_eq_mul_inv, ← inv_pow, inv_div, mul_comm]


end

end Papers.arxiv_2511_14127
