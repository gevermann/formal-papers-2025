module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Chernoff
public import Papers.arxiv_2512_01276.Defs

import Cslib.Computability.Circuit.Finite
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Concentration, and Circuit Counting (`arXiv:2512.01276`)

This module formalizes foundational facts from *"Samplability makes learning easier"*
(`arXiv:2512.01276`):

- `rem_miss_vs_tv_lower` & `rem_miss_vs_tv_converse` (`Intro.tex:225-234`): comparison between
  missing/hitting and total variation distance.
- `cantelli_mul_le` & `cantelli_pos_ge` (`SPAC-v-SPAC.tex:93-110`):
  Cantelli's one-sided variance inequality and its positive-mean corollary.
- `chernoff_upper_sharp`, `chernoff_upper`, `chernoff_upper_le_one`, `chernoff_lower`
  (`Prelims.tex:89-97`): multiplicative Chernoff bounds via
  `CslibFrontier.Probability.Chernoff`.
- `card_sizeSDistributions_le` & `card_sizeSOracleDistributions_le` (`Prelims.tex:64-67`, and
  wire-weighted oracle circuit counting for `Hardness.tex:163`).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators NNReal ENNReal Cslib.Probability.PMF

/-! ### Remark `rem:miss vs TV` (`Intro.tex:225-234`) -/

/-- Total variation distance upper-bounds the difference in probability mass of any finite set. -/
theorem abs_probOfSet_sub_le_dist {α : Type*} [Fintype α]
    (p q : PMF α) (H : Finset α) :
    |probOfSet p H - probOfSet q H| ≤ dist p q := by
  classical
  have hcompl :
      (probOfSet p H - probOfSet q H) + (probOfSet p Hᶜ - probOfSet q Hᶜ) = 0 := by
    have hp : probOfSet p H + probOfSet p Hᶜ = 1 := by
      rw [← probOfSet_union_disjoint p disjoint_compl_right,
        Finset.union_compl, probOfSet_univ]
    have hq : probOfSet q H + probOfSet q Hᶜ = 1 := by
      rw [← probOfSet_union_disjoint q disjoint_compl_right,
        Finset.union_compl, probOfSet_univ]
    linarith
  have h1 : |probOfSet p H - probOfSet q H| ≤
      ∑ x ∈ H, |(p x).toReal - (q x).toReal| := by
    rw [probOfSet_eq_sum, probOfSet_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |probOfSet p H - probOfSet q H| ≤
      ∑ x ∈ Hᶜ, |(p x).toReal - (q x).toReal| := by
    have heq : probOfSet p H - probOfSet q H = -(probOfSet p Hᶜ - probOfSet q Hᶜ) := by
      linarith
    rw [heq, abs_neg, probOfSet_eq_sum, probOfSet_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot :
      (∑ x ∈ H, |(p x).toReal - (q x).toReal|) +
        (∑ x ∈ Hᶜ, |(p x).toReal - (q x).toReal|) =
      ∑ x : α, |(p x).toReal - (q x).toReal| := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [Cslib.Probability.PMF.dist_eq]
  linarith

/-- Uniform probability of `H ⊆ {0, 1}^n` equals `density n H`. -/
theorem probOfSet_uniform_eq_density (n : ℕ) (H : Finset (BitString n)) :
    probOfSet (PMF.uniformOfFintype (BitString n)) H = density n H := by
  rw [probOfSet_eq_sum, density_eq_div]
  have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
  simp only [PMF.uniformOfFintype_apply, hcard, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- First half of Remark `rem:miss vs TV` (`Intro.tex:225-228`): if `H ⊆ {0, 1}^n` is `δ`-dense
and `D` `ε`-misses `H`, then `dist D U > δ - ε`. -/
theorem rem_miss_vs_tv_lower {n : ℕ} {H : Finset (BitString n)} {D : PMF (BitString n)}
    {δ ε : ℝ} (hdense : IsDeltaDense n δ H) (hmiss : EpsMiss D H ε) :
    δ - ε < dist D (PMF.uniformOfFintype (BitString n)) := by
  have h1 := abs_probOfSet_sub_le_dist D (PMF.uniformOfFintype (BitString n)) H
  rw [probOfSet_uniform_eq_density] at h1
  have h2 : density n H - probOfSet D H ≤ |probOfSet D H - density n H| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h3 : probOfSet D H < ε := hmiss
  have h4 : δ ≤ density n H := hdense
  linarith

/-- Second half of Remark `rem:miss vs TV` (`Intro.tex:228-234`): for any `n, k, C ≥ 1` with
`C * k ≤ 2^n`, the uniform distribution `D` over a set `H` of size `C * k` has TV distance
`1 - C*k / 2^n` from uniform, yet `(1 - 1/C, k)`-hits `H`. -/
theorem rem_miss_vs_tv_converse {n k C : ℕ} (hk : 1 ≤ k) (hC : 1 ≤ C)
    (hle : C * k ≤ 2 ^ n) :
    ∃ (H : Finset (BitString n)) (D : PMF (BitString n)),
      H.card = C * k ∧
      dist D (PMF.uniformOfFintype (BitString n)) = 1 - ((C * k : ℕ) : ℝ) / (2 : ℝ) ^ n ∧
      EpsKHit D H (1 - 1 / (C : ℝ)) k := by
  have hcardU : C * k ≤ (Finset.univ : Finset (BitString n)).card := by
    simpa [BitString] using hle
  obtain ⟨H, _, hHcard⟩ := Finset.exists_subset_card_eq hcardU
  have hHne : H.Nonempty := Finset.card_pos.mp (by rw [hHcard]; exact Nat.mul_pos hC hk)
  let D : PMF (BitString n) := PMF.uniformOfFinset H hHne
  refine ⟨H, D, hHcard, ?_, ?_⟩
  · have hUcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
    have hD_apply (x : BitString n) :
        (D x).toReal = if x ∈ H then ((C * k : ℕ) : ℝ)⁻¹ else 0 := by
      simp only [D, PMF.uniformOfFinset_apply, hHcard]
      by_cases hx : x ∈ H <;> simp [hx]
    have hU_apply (x : BitString n) :
        ((PMF.uniformOfFintype (BitString n)) x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
      simp [PMF.uniformOfFintype_apply, hUcard]
    have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ ((C * k : ℕ) : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < ((C * k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hC hk
      rw [inv_le_inv₀ (by positivity) hpos]
      exact_mod_cast hle
    rw [Cslib.Probability.PMF.dist_eq]
    have hsplit' :
        ∑ x : BitString n, |(D x).toReal - ((PMF.uniformOfFintype (BitString n)) x).toReal| =
        2 * (1 - ((C * k : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      rw [← Finset.union_compl H, Finset.sum_union disjoint_compl_right]
      have hA : ∑ x ∈ H, |(D x).toReal - ((PMF.uniformOfFintype (BitString n)) x).toReal| =
          1 - ((C * k : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        have hcongr :
            ∑ x ∈ H, |(D x).toReal - ((PMF.uniformOfFintype (BitString n)) x).toReal| =
            ∑ _x ∈ H, (((C * k : ℕ) : ℝ)⁻¹ - ((2 : ℝ) ^ n)⁻¹) :=
          Finset.sum_congr rfl fun x hx => by
            rw [hD_apply, hU_apply, ite_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hinv_le)]
        rw [hcongr, Finset.sum_const, hHcard, nsmul_eq_mul, mul_sub]
        have hne : ((C * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hC hk).ne'
        rw [mul_inv_cancel₀ hne, div_eq_mul_inv]
      have hB : ∑ x ∈ Hᶜ, |(D x).toReal - ((PMF.uniformOfFintype (BitString n)) x).toReal| =
          1 - ((C * k : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        have hcongr :
            ∑ x ∈ Hᶜ, |(D x).toReal - ((PMF.uniformOfFintype (BitString n)) x).toReal| =
            ∑ _x ∈ Hᶜ, ((2 : ℝ) ^ n)⁻¹ :=
          Finset.sum_congr rfl fun x hx => by
            have hx' : x ∉ H := Finset.mem_compl.mp hx
            rw [hD_apply, hU_apply, ite_eq_right hx', zero_sub, abs_neg,
              abs_of_nonneg (by positivity)]
        rw [hcongr, Finset.sum_const, Finset.card_compl, hUcard, hHcard, nsmul_eq_mul,
          Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, sub_mul]
        have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [mul_inv_cancel₀ h2ne, div_eq_mul_inv]
      linarith
    rw [hsplit']
    ring
  · intro Hstar hHstar
    have hcard_sdiff : C * k - k ≤ (H \ Hstar).card := by
      have := Finset.le_card_sdiff Hstar H
      omega
    have hprob : probOfSet D (H \ Hstar) = ((H \ Hstar).card : ℝ) / ((C * k : ℕ) : ℝ) := by
      rw [probOfSet_eq_sum]
      have hcongr : ∑ x ∈ H \ Hstar, (D x).toReal = ∑ _x ∈ H \ Hstar, ((C * k : ℕ) : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by
          simp [D, PMF.uniformOfFinset_apply, (Finset.mem_sdiff.mp hx).1, hHcard]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hprob]
    have hpos : (0 : ℝ) < ((C * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hC hk
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hcast : ((C : ℝ) - 1) * (k : ℝ) ≤ ((H \ Hstar).card : ℝ) := by
      have hle' : (C - 1) * k ≤ (H \ Hstar).card := by
        rwa [Nat.sub_mul, one_mul]
      have h1 : (((C - 1) * k : ℕ) : ℝ) ≤ ((H \ Hstar).card : ℝ) := by exact_mod_cast hle'
      rwa [Nat.cast_mul, Nat.cast_sub hC, Nat.cast_one] at h1
    rw [le_div_iff₀ hpos]
    calc (1 - 1 / (C : ℝ)) * ((C * k : ℕ) : ℝ)
        = ((C : ℝ) - 1) * (k : ℝ) := by
          rw [Nat.cast_mul]
          field_simp [hCpos.ne']
      _ ≤ ((H \ Hstar).card : ℝ) := hcast

/-! ### Cantelli's Inequality (`SPAC-v-SPAC.tex:93-110`) -/

/-- **Cantelli's inequality** (`SPAC-v-SPAC.tex:93-102`): for any real random variable `X` on a
finite probability space with mean `m` and variance `v`, and any `t ≥ 0`,
`(v + t^2) * Pr[X - m ≥ t] ≤ v`. -/
theorem cantelli_mul_le {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let m := ∑ ω, (μ ω).toReal * X ω
    let v := ∑ ω, (μ ω).toReal * (X ω - m) ^ 2
    (v + t ^ 2) * (μ.toOuterMeasure {ω | t ≤ X ω - m}).toReal ≤ v := by
  intro m v
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hmean_zero : ∑ ω, (μ ω).toReal * (X ω - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul, m]
    ring
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, add_zero]
    exact mul_le_of_le_one_right hv_nonneg (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _)
  · let c : ℝ := v / t
    have hc_nonneg : 0 ≤ c := div_nonneg hv_nonneg ht_pos.le
    have hstep :
        (t + c) ^ 2 * (μ.toOuterMeasure {ω | t ≤ X ω - m}).toReal ≤
        ∑ ω, (μ ω).toReal * (X ω - m + c) ^ 2 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with hω
      · change t ≤ X ω - m at hω
        have hle : (t + c) ^ 2 ≤ (X ω - m + c) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith [ENNReal.toReal_nonneg (a := μ ω)]
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hexp : ∑ ω, (μ ω).toReal * (X ω - m + c) ^ 2 = v + c ^ 2 := by
      have hcongr :
          ∑ ω, (μ ω).toReal * (X ω - m + c) ^ 2 =
          ∑ ω, ((μ ω).toReal * (X ω - m) ^ 2 +
            2 * c * ((μ ω).toReal * (X ω - m)) + c ^ 2 * (μ ω).toReal) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hmean_zero, Cslib.Probability.PMF.sum_toReal]
      ring
    rw [hexp] at hstep
    have htc_pos : 0 < t + c := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg t)
    have hident1 : t ^ 2 * (t + c) ^ 2 = (v + t ^ 2) ^ 2 := by
      dsimp only [c]
      field_simp [ht_pos.ne']
      ring
    have hident2 : t ^ 2 * (v + c ^ 2) = v * (v + t ^ 2) := by
      dsimp only [c]
      field_simp [ht_pos.ne']
      ring
    have hvt_pos : 0 < v + t ^ 2 := by positivity
    rw [← mul_assoc, hident1, hident2] at hmul
    nlinarith

/-- Corollary `cor:cantelli` (`SPAC-v-SPAC.tex:104-109`): if `E[X] > 0`, then
`Pr[X > 0] ≥ E[X]^2 / E[X^2]`. -/
theorem cantelli_pos_ge {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℝ)
    (hm : 0 < ∑ ω, (μ ω).toReal * X ω) :
    (∑ ω, (μ ω).toReal * X ω) ^ 2 ≤
      (∑ ω, (μ ω).toReal * (X ω) ^ 2) * (μ.toOuterMeasure {ω | 0 < X ω}).toReal := by
  classical
  have hle_pos : ∑ ω, (μ ω).toReal * X ω ≤
      ∑ ω, (μ ω).toReal * (if 0 < X ω then X ω else 0) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · exact le_rfl
    · have hX : X ω ≤ 0 := not_lt.mp hω
      rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hX
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω : α => Real.sqrt (μ ω).toReal * (if 0 < X ω then X ω else 0))
    (fun ω : α => Real.sqrt (μ ω).toReal * (if 0 < X ω then 1 else 0))
  have hlhs :
      ∑ ω : α, (Real.sqrt (μ ω).toReal * (if 0 < X ω then X ω else 0)) *
        (Real.sqrt (μ ω).toReal * (if 0 < X ω then 1 else 0)) =
      ∑ ω : α, (μ ω).toReal * (if 0 < X ω then X ω else 0) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : 0 < X ω
    · simp only [h, ↓reduceIte, mul_one]
      calc (Real.sqrt (μ ω).toReal * X ω) * Real.sqrt (μ ω).toReal
          = (Real.sqrt (μ ω).toReal * Real.sqrt (μ ω).toReal) * X ω := by ring
        _ = (μ ω).toReal * X ω := by rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
    · simp [h]
  have hrhs1 :
      ∑ ω : α, (Real.sqrt (μ ω).toReal * (if 0 < X ω then X ω else 0)) ^ 2 ≤
      ∑ ω : α, (μ ω).toReal * (X ω) ^ 2 := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hrhs2 :
      ∑ ω : α, (Real.sqrt (μ ω).toReal * (if 0 < X ω then 1 else 0)) ^ 2 =
      (μ.toOuterMeasure {ω | 0 < X ω}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    by_cases h : 0 < X ω <;> simp [h]
  rw [hlhs, hrhs2] at hcs
  calc (∑ ω, (μ ω).toReal * X ω) ^ 2
      ≤ (∑ ω, (μ ω).toReal * (if 0 < X ω then X ω else 0)) ^ 2 :=
        pow_le_pow_left₀ hm.le hle_pos 2
    _ ≤ (∑ ω : α, (Real.sqrt (μ ω).toReal * (if 0 < X ω then X ω else 0)) ^ 2) *
          (μ.toOuterMeasure {ω | 0 < X ω}).toReal := hcs
    _ ≤ (∑ ω, (μ ω).toReal * (X ω) ^ 2) * (μ.toOuterMeasure {ω | 0 < X ω}).toReal :=
        mul_le_mul_of_nonneg_right hrhs1 ENNReal.toReal_nonneg

/-! ### Fact `fact:chernoff` (`Prelims.tex:89-97`) -/

/-- Sharp multiplicative Chernoff upper tail (`Prelims.tex:89-97`). -/
theorem chernoff_upper_sharp {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ γ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | (1 + γ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (μ * (γ - (1 + γ) * Real.log (1 + γ))) :=
  Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore hμ hγ

/-- Multiplicative Chernoff upper tail `exp(-γ^2 μ / (2 + γ))` (`Prelims.tex:89-97`). -/
theorem chernoff_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ γ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | (1 + γ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / (2 + γ))) :=
  Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore hμ hγ

/-- Multiplicative Chernoff upper tail `exp(-γ^2 μ / 3)` for `0 ≤ γ ≤ 1` (`Prelims.tex:93`). -/
theorem chernoff_upper_le_one {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ γ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | (1 + γ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 3)) :=
  Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p score hscore hμ hγ hγ1

/-- Multiplicative Chernoff lower tail `exp(-γ^2 μ / 2)` (`Prelims.tex:96`). -/
theorem chernoff_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ γ : ℝ}
    (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | ∑ i, score i (outcome i) ≤ (1 - γ) * μ}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 2)) :=
  Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore hμ hγ

/-! ### Fact `fact:circuits` (`Prelims.tex:64-67`) and Oracle Circuit Counting -/

private def wireDirectInput {ℓ g : ℕ} : Wire ℓ g → Finset (Fin ℓ)
  | .input i => {i}
  | .gate _ => ∅

private def lineDirectInputs {σ : Signature} {ℓ g : ℕ} (l : Line σ ℓ g) : Finset (Fin ℓ) :=
  Finset.univ.biUnion fun arg => wireDirectInput (l.wires arg)

private def programDirectInputs {σ : Signature} {ℓ : ℕ} :
    ∀ {g : ℕ}, Program σ ℓ g → Finset (Fin ℓ)
  | 0, .empty => ∅
  | _ + 1, .gate p l => programDirectInputs p ∪ lineDirectInputs l

private theorem card_wireDirectInput_le_one {ℓ g : ℕ} (w : Wire ℓ g) :
    (wireDirectInput w).card ≤ 1 := by
  cases w <;> simp [wireDirectInput]

private theorem card_lineDirectInputs_le_arity {σ : Signature} {ℓ g : ℕ} (l : Line σ ℓ g) :
    (lineDirectInputs l).card ≤ σ.Arity l.op := by
  unfold lineDirectInputs
  calc (Finset.univ.biUnion fun arg => wireDirectInput (l.wires arg)).card
      ≤ ∑ arg : Fin (σ.Arity l.op), (wireDirectInput (l.wires arg)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _arg : Fin (σ.Arity l.op), 1 :=
        Finset.sum_le_sum fun arg _ => card_wireDirectInput_le_one _
    _ = σ.Arity l.op := by simp

private theorem wireSupport_subset_directInputs {σ : Signature} {ℓ g : ℕ}
    (p : Program σ ℓ g) (w : Wire ℓ g) :
    p.wireSupport w ⊆ programDirectInputs p ∪ wireDirectInput w := by
  induction p with
  | empty =>
    cases w with
    | input i => simp [programDirectInputs, wireDirectInput]
    | gate j => exact Fin.elim0 j
  | gate q l ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last]
      intro i hi
      obtain ⟨arg, harg⟩ := Line.mem_inputSupport.mp hi
      have hsub := ih (l.wires arg) harg
      simp only [programDirectInputs, lineDirectInputs, Finset.mem_union] at hsub ⊢
      rcases hsub with hq | hw
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨arg, Finset.mem_univ _, hw⟩))
    | castSucc w =>
      rw [Program.wireSupport_gate_castSucc]
      have hsub := ih w
      have hcast : wireDirectInput w.castSucc = wireDirectInput w := by
        cases w <;> rfl
      rw [hcast]
      intro i hi
      have := hsub hi
      simp only [programDirectInputs, Finset.mem_union] at this ⊢
      tauto

private theorem card_inputSupport_le_directInputs {σ : Signature} {ℓ n : ℕ}
    (c : Circuit σ ℓ n) :
    c.inputSupport.card ≤ (programDirectInputs c.program).card + n := by
  have hsub : c.inputSupport ⊆
      programDirectInputs c.program ∪
        Finset.univ.biUnion (fun j : Fin n => wireDirectInput (c.outputs j)) := by
    intro i hi
    obtain ⟨j, hj⟩ := Circuit.mem_inputSupport.mp hi
    have := wireSupport_subset_directInputs c.program (c.outputs j) hj
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at this ⊢
    rcases this with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨j, h2⟩
  calc c.inputSupport.card
      ≤ (programDirectInputs c.program ∪
          Finset.univ.biUnion (fun j : Fin n => wireDirectInput (c.outputs j))).card :=
        Finset.card_le_card hsub
    _ ≤ (programDirectInputs c.program).card +
          (Finset.univ.biUnion (fun j : Fin n => wireDirectInput (c.outputs j))).card :=
        Finset.card_union_le _ _
    _ ≤ (programDirectInputs c.program).card +
          ∑ j : Fin n, (wireDirectInput (c.outputs j)).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (programDirectInputs c.program).card + ∑ _j : Fin n, 1 :=
        Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => card_wireDirectInput_le_one _) _
    _ = (programDirectInputs c.program).card + n := by simp

private theorem card_programDirectInputs_le_two_mul_size {ℓ g : ℕ}
    (p : Program Boolean.signature ℓ g) :
    (programDirectInputs p).card ≤ 2 * g := by
  induction p with
  | empty => simp [programDirectInputs]
  | gate q l ih =>
    have hl : (lineDirectInputs l).card ≤ 2 :=
      (card_lineDirectInputs_le_arity l).trans (by cases l.op <;> simp)
    calc (programDirectInputs (q.gate l)).card
        ≤ (programDirectInputs q).card + (lineDirectInputs l).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * _ + 2 := Nat.add_le_add ih hl
      _ = 2 * (_ + 1) := by ring

/-- A Boolean circuit of size `s` with `n` outputs depends on at most `2 * s + n` inputs. -/
theorem card_inputSupport_le_boolean {ℓ n : ℕ} (c : Circuit Boolean.signature ℓ n) :
    c.inputSupport.card ≤ 2 * c.size + n :=
  (card_inputSupport_le_directInputs c).trans
    (Nat.add_le_add_right (card_programDirectInputs_le_two_mul_size c.program) n)

private def oracleOpCost (w : ℕ) : OracleOp w → ℕ
  | .bool _ => 1
  | .oracle => max 1 w

private theorem oracleWireSize_eq_oracleOpCost {w ℓ n : ℕ}
    (c : Circuit (oracleSignature w) ℓ n) :
    oracleWireSize c = c.program.cost (oracleOpCost w) := by
  rw [oracleWireSize_eq_cost]
  rfl

private theorem cost_mapInputs {σ : Signature} {ℓ L g : ℕ}
    (p : Program σ ℓ g) (r : Fin ℓ → Fin L) (cost : σ.Op → ℕ) :
    (p.mapInputs r).cost cost = p.cost cost := by
  induction p with
  | empty => rfl
  | gate q l ih => simp [Program.cost_gate, ih]

private theorem card_programDirectInputs_le_two_mul_oracleCost {w ℓ g : ℕ}
    (p : Program (oracleSignature w) ℓ g) :
    (programDirectInputs p).card ≤ 2 * p.cost (oracleOpCost w) := by
  induction p with
  | empty => simp [programDirectInputs, Program.cost_empty]
  | gate q l ih =>
    have hl : (lineDirectInputs l).card ≤ 2 * oracleOpCost w l.op := by
      refine (card_lineDirectInputs_le_arity l).trans ?_
      cases l.op with
      | bool op => cases op <;> simp [oracleOpCost]
      | oracle => have : w ≤ max 1 w := le_max_right _ _; simp [oracleOpCost]; omega
    calc (programDirectInputs (q.gate l)).card
        ≤ (programDirectInputs q).card + (lineDirectInputs l).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * q.cost (oracleOpCost w) + 2 * oracleOpCost w l.op :=
          Nat.add_le_add ih hl
      _ = 2 * (q.gate l).cost (oracleOpCost w) := by rw [Program.cost_gate, mul_add]

/-- An oracle circuit with wire size `s` and `n` outputs depends on at most `2 * s + n` inputs. -/
theorem card_inputSupport_le_oracle {w ℓ n : ℕ} (c : Circuit (oracleSignature w) ℓ n) :
    c.inputSupport.card ≤ 2 * oracleWireSize c + n := by
  rw [oracleWireSize_eq_oracleOpCost]
  exact (card_inputSupport_le_directInputs c).trans
    (Nat.add_le_add_right (card_programDirectInputs_le_two_mul_oracleCost c.program) n)

/-- Rewiring a circuit's inputs along a map `r : Fin ℓ → Fin L` that is injective on
`c.inputSupport` preserves its pushforward distribution under uniform Boolean inputs. -/
private theorem circuit_mapInputs_dist_eq {σ : Signature} {ℓ L n : ℕ}
    (I : Interpretation σ Bool) (c : Circuit σ ℓ n) (r : Fin ℓ → Fin L)
    (hinj : Set.InjOn r (c.inputSupport : Set (Fin ℓ))) :
    (PMF.uniformOfFintype (BitString L)).map ((c.mapInputs r).eval I) =
      (PMF.uniformOfFintype (BitString ℓ)).map (c.eval I) := by
  classical
  let S := c.inputSupport
  -- Factor `c.eval I` through restriction to `S`.
  let ext : (S → Bool) → BitString ℓ := fun v i => if h : i ∈ S then v ⟨i, h⟩ else false
  let g : (S → Bool) → BitString n := fun v => c.eval I (ext v)
  have hfactor : ∀ x : BitString ℓ, c.eval I x = g (fun i : S => x i.1) := fun x =>
    c.dependsOn_eval I fun i hi => by
      have hi' : i ∈ S := Finset.mem_coe.mp hi
      simp [ext, hi']
  -- Restriction to `S` under uniform inputs is uniform on `S → Bool`.
  have hproj_unif : ∀ {M : ℕ} (f : S ↪ Fin M),
      (PMF.uniformOfFintype (BitString M)).map (fun y (i : S) => y (f i)) =
        PMF.uniformOfFintype (S → Bool) := by
    intro M f
    -- Build an equivalence `BitString M ≃ (S → Bool) × ({j : Fin M // j ∉ Set.range f} → Bool)`.
    let T : Finset (Fin M) := Finset.univ.image f
    let e : BitString M ≃ (S → Bool) × ({j : Fin M // j ∉ T} → Bool) :=
      { toFun := fun y => (fun i => y (f i), fun j => y j.1)
        invFun := fun p j =>
          if h : j ∈ T then
            p.1 (Classical.choose (Finset.mem_image.mp h))
          else
            p.2 ⟨j, h⟩
        left_inv := fun y => by
          funext j
          by_cases h : j ∈ T
          · simp only [h, ↓reduceDIte]
            have hspec := Classical.choose_spec (Finset.mem_image.mp h)
            rw [hspec.2]
          · simp [h]
        right_inv := fun p => by
          ext i
          · have hi : f i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            simp only [hi, ↓reduceDIte]
            have hspec := Classical.choose_spec (Finset.mem_image.mp hi)
            have heq : Classical.choose (Finset.mem_image.mp hi) = i := f.injective hspec.2
            rw [heq]
          · simp [i.2] }
    have hcomp : (fun y : BitString M => fun i : S => y (f i)) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e,
      ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    have hconst : (fun a : S → Bool =>
        ((PMF.uniformOfFintype ({j : Fin M // j ∉ T} → Bool)).map (a, ·)).map Prod.fst) =
        fun a => PMF.pure a := by
      funext a
      rw [PMF.map_comp]
      change (PMF.uniformOfFintype _).map (Function.const _ a) = PMF.pure a
      exact PMF.map_const _ _
    rw [hconst, PMF.bind_pure]
  let f₁ : S ↪ Fin ℓ := ⟨Subtype.val, Subtype.val_injective⟩
  let f₂ : S ↪ Fin L := ⟨fun i => r i.1, fun a b h => Subtype.ext (hinj a.2 b.2 h)⟩
  have h1 : (PMF.uniformOfFintype (BitString ℓ)).map (c.eval I) =
      (PMF.uniformOfFintype (S → Bool)).map g := by
    rw [← hproj_unif f₁, PMF.map_comp]
    congr 1
    funext x
    exact hfactor x
  have h2 : (PMF.uniformOfFintype (BitString L)).map ((c.mapInputs r).eval I) =
      (PMF.uniformOfFintype (S → Bool)).map g := by
    rw [← hproj_unif f₂, PMF.map_comp]
    congr 1
    funext y
    rw [Circuit.eval_mapInputs]
    exact hfactor (y ∘ r)
  rw [h2, h1]

/-- Any size-`s` distribution over `{0, 1}^n` (with `1 ≤ 2 * s + n`) is generated by a circuit with
at most `2 * s + n` inputs and at most `s` gates. -/
theorem exists_circuit_fixedInput_of_isSizeSDistribution {n s : ℕ} {D : PMF (BitString n)}
    (hpos : 1 ≤ 2 * s + n) (hD : IsSizeSDistribution n s D) :
    ∃ G : Circuit Boolean.signature (2 * s + n) n, G.size ≤ s ∧ circuitDistribution G = D := by
  classical
  obtain ⟨ℓ, G, hGsize, rfl⟩ := hD
  have hcard : G.inputSupport.card ≤ 2 * s + n :=
    (card_inputSupport_le_boolean G).trans (by omega)
  let eqv := G.inputSupport.equivFin
  let r : Fin ℓ → Fin (2 * s + n) := fun i =>
    if h : i ∈ G.inputSupport then Fin.castLE hcard (eqv ⟨i, h⟩) else ⟨0, hpos⟩
  have hinj : Set.InjOn r (G.inputSupport : Set (Fin ℓ)) := by
    intro a ha b hb hab
    have ha' : a ∈ G.inputSupport := Finset.mem_coe.mp ha
    have hb' : b ∈ G.inputSupport := Finset.mem_coe.mp hb
    simp only [r, ha', hb', ↓reduceDIte] at hab
    have h1 := eqv.injective (Fin.castLE_injective hcard hab)
    exact congrArg Subtype.val h1
  refine ⟨G.mapInputs r, by simpa using hGsize, ?_⟩
  rw [circuitDistribution_eq_map, circuitDistribution_eq_map]
  exact circuit_mapInputs_dist_eq Boolean.interpretation G r hinj

/-- Any size-`s` oracle distribution over `{0, 1}^n` (with `1 ≤ 2 * s + n`) is generated by an
oracle circuit with `2 * s + n` inputs and wire size at most `s`. -/
theorem exists_oracleCircuit_fixedInput {w n s : ℕ} {O : BitString w → Bool}
    {D : PMF (BitString n)} (hpos : 1 ≤ 2 * s + n)
    (hD : IsSizeSOracleDistribution w n s O D) :
    ∃ G : Circuit (oracleSignature w) (2 * s + n) n,
      oracleWireSize G ≤ s ∧ oracleCircuitDistribution O G = D := by
  classical
  obtain ⟨ℓ, G, hGsize, rfl⟩ := hD
  have hcard : G.inputSupport.card ≤ 2 * s + n :=
    (card_inputSupport_le_oracle G).trans (by omega)
  let eqv := G.inputSupport.equivFin
  let r : Fin ℓ → Fin (2 * s + n) := fun i =>
    if h : i ∈ G.inputSupport then Fin.castLE hcard (eqv ⟨i, h⟩) else ⟨0, hpos⟩
  have hinj : Set.InjOn r (G.inputSupport : Set (Fin ℓ)) := by
    intro a ha b hb hab
    have ha' : a ∈ G.inputSupport := Finset.mem_coe.mp ha
    have hb' : b ∈ G.inputSupport := Finset.mem_coe.mp hb
    simp only [r, ha', hb', ↓reduceDIte] at hab
    have h1 := eqv.injective (Fin.castLE_injective hcard hab)
    exact congrArg Subtype.val h1
  have hcost : oracleWireSize (G.mapInputs r) = oracleWireSize G := by
    rw [oracleWireSize_eq_cost, oracleWireSize_eq_cost, Circuit.mapInputs_program]
    exact cost_mapInputs G.program r _
  refine ⟨G.mapInputs r, hcost.trans_le hGsize, ?_⟩
  rw [oracleCircuitDistribution_eq_map, oracleCircuitDistribution_eq_map]
  exact circuit_mapInputs_dist_eq (oracleInterpretation O) G r hinj

/-- **Fact `fact:circuits`** (`Prelims.tex:64-67`): finiteness and explicit counting bound for
size-`s` distributions over `{0, 1}^n`. -/
theorem card_sizeSDistributions_le (n s : ℕ) :
    {D : PMF (BitString n) | IsSizeSDistribution n s D}.Finite ∧
    {D : PMF (BitString n) | IsSizeSDistribution n s D}.ncard ≤
      (s + 1) * (5 * (3 * s + n + 1) ^ 2) ^ s * (3 * s + n + 1) ^ n := by
  classical
  by_cases h0 : 2 * s + n = 0
  · obtain rfl : s = 0 := by omega
    obtain rfl : n = 0 := by omega
    have hsub : {D : PMF (BitString 0) | IsSizeSDistribution 0 0 D} ⊆
        {PMF.uniformOfFintype (BitString 0)} := by
      intro D _
      rw [Set.mem_singleton_iff]
      ext x
      have hx : ∀ y : BitString 0, y = x := fun y => Subsingleton.elim y x
      have hsumD : D x = 1 := by
        have := D.tsum_coe
        rw [tsum_fintype, Fintype.sum_eq_single x (fun y hy => (hy (hx y)).elim)] at this
        exact this
      have hsumU : (PMF.uniformOfFintype (BitString 0)) x = 1 := by
        simp [PMF.uniformOfFintype_apply, BitString]
      rw [hsumD, hsumU]
    refine ⟨(Set.finite_singleton _).subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  · have hpos : 1 ≤ 2 * s + n := by omega
    let L := 2 * s + n
    let evalPair : (Σ g : Fin (s + 1), Program Boolean.signature L g.1 ×
        (Fin n → Wire L g.1)) → PMF (BitString n) :=
      fun p => circuitDistribution ⟨p.2.1, p.2.2⟩
    have hcover : {D : PMF (BitString n) | IsSizeSDistribution n s D} ⊆ Set.range evalPair := by
      intro D hD
      obtain ⟨G, hGs, rfl⟩ := exists_circuit_fixedInput_of_isSizeSDistribution hpos hD
      exact ⟨⟨⟨G.size, Nat.lt_succ_of_le hGs⟩, (G.program, G.outputs)⟩, rfl⟩
    have hfin : (Set.range evalPair).Finite := Set.finite_range evalPair
    refine ⟨hfin.subset hcover, ?_⟩
    have hncard : {D : PMF (BitString n) | IsSizeSDistribution n s D}.ncard ≤
        Nat.card (Σ g : Fin (s + 1), Program Boolean.signature L g.1 × (Fin n → Wire L g.1)) := by
      calc {D : PMF (BitString n) | IsSizeSDistribution n s D}.ncard
          ≤ (Set.range evalPair).ncard := Set.ncard_le_ncard hcover hfin
        _ ≤ Nat.card (Σ g : Fin (s + 1),
              Program Boolean.signature L g.1 × (Fin n → Wire L g.1)) := by
            rw [← Set.image_univ]
            exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
    refine hncard.trans ?_
    rw [Nat.card_sigma]
    calc ∑ g : Fin (s + 1), Nat.card (Program Boolean.signature L g.1 × (Fin n → Wire L g.1))
        ≤ ∑ _g : Fin (s + 1), (5 * (3 * s + n + 1) ^ 2) ^ s * (3 * s + n + 1) ^ n := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Wire L g.1), Wire.card,
            Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
          have hprog : Nat.card (Program Boolean.signature L g.1) ≤
              (5 * (3 * s + n + 1) ^ 2) ^ s := by
            have hg_le : g.1 ≤ s := Nat.le_of_lt_succ g.2
            have hrec : ∀ k ≤ s, Nat.card (Program Boolean.signature L k) ≤
                (5 * (3 * s + n + 1) ^ 2) ^ k := by
              intro k hk
              induction k with
              | zero => simp
              | succ k ih =>
                rw [Program.card_succ, pow_succ]
                refine Nat.mul_le_mul (ih (by omega)) ?_
                have hl := Line.card_le (σ := Boolean.signature) L k 2
                  (fun op => by cases op <;> simp)
                simp only [Nat.card_eq_fintype_card, Boolean.Op.card] at hl
                exact hl.trans (Nat.mul_le_mul_left 5
                  (Nat.pow_le_pow_left (by dsimp only [L]; omega) 2))
            exact (hrec g.1 hg_le).trans (Nat.pow_le_pow_right (by positivity) hg_le)
          have hout : (L + g.1) ^ n ≤ (3 * s + n + 1) ^ n :=
            Nat.pow_le_pow_left (by dsimp only [L]; omega) n
          exact Nat.mul_le_mul hprog hout
      _ = (s + 1) * (5 * (3 * s + n + 1) ^ 2) ^ s * (3 * s + n + 1) ^ n := by
          simp [mul_assoc]

private theorem oracleOpCost_pos (w : ℕ) (op : OracleOp w) : 1 ≤ oracleOpCost w op := by
  cases op with
  | bool _ => exact le_rfl
  | oracle => exact le_max_left _ _

private theorem arity_le_two_mul_oracleOpCost (w : ℕ) (op : OracleOp w) :
    (oracleSignature w).Arity op ≤ 2 * oracleOpCost w op := by
  cases op with
  | bool b => cases b <;> simp [oracleOpCost]
  | oracle => simp only [oracleOpCost]; have := le_max_right 1 w; omega

private theorem gateCount_le_oracleCost {w ℓ g : ℕ}
    (p : Program (oracleSignature w) ℓ g) :
    g ≤ p.cost (oracleOpCost w) := by
  induction p with
  | empty => simp [Program.cost_empty]
  | gate q l ih =>
    rw [Program.cost_gate]
    have := oracleOpCost_pos w l.op
    omega

/-- Counting bound on oracle programs of wire-weighted cost at most `b` and gate count `g`. -/
private theorem card_oraclePrograms_le (w L s : ℕ) :
    ∀ g b : ℕ, b ≤ s →
      Nat.card {p : Program (oracleSignature w) L g // p.cost (oracleOpCost w) ≤ b} ≤
        6 ^ g * (L + s + 1) ^ (2 * b) := by
  intro g
  induction g with
  | zero =>
    intro b _
    have hsub : Subsingleton {p : Program (oracleSignature w) L 0 //
        p.cost (oracleOpCost w) ≤ b} := by
      constructor
      rintro ⟨p₁, _⟩ ⟨p₂, _⟩
      apply Subtype.ext
      cases p₁; cases p₂; rfl
    have hle1 : Nat.card {p : Program (oracleSignature w) L 0 //
        p.cost (oracleOpCost w) ≤ b} ≤ 1 := by
      rcases isEmpty_or_nonempty {p : Program (oracleSignature w) L 0 //
          p.cost (oracleOpCost w) ≤ b} with hne | hne
      · simp
      · obtain ⟨x⟩ := hne
        have : Unique {p : Program (oracleSignature w) L 0 //
            p.cost (oracleOpCost w) ≤ b} := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
        simp
    exact hle1.trans (Nat.one_le_iff_ne_zero.mpr (by positivity))
  | succ g ih =>
    intro b hb
    by_cases hgb : g + 1 ≤ b
    · let decomp :
          {p : Program (oracleSignature w) L (g + 1) // p.cost (oracleOpCost w) ≤ b} →
          Σ op : {op : OracleOp w // oracleOpCost w op ≤ b},
            {q : Program (oracleSignature w) L g //
              q.cost (oracleOpCost w) ≤ b - oracleOpCost w op.1} ×
            (Fin ((oracleSignature w).Arity op.1) → Wire L g) := fun ⟨p, hp⟩ =>
        match p, hp with
        | .gate q l, hp =>
          have hcost : oracleOpCost w l.op ≤ b := by rw [Program.cost_gate] at hp; omega
          have hqcost : q.cost (oracleOpCost w) ≤ b - oracleOpCost w l.op := by
            rw [Program.cost_gate] at hp; omega
          ⟨⟨l.op, hcost⟩, ⟨q, hqcost⟩, l.wires⟩
      have hinj : Function.Injective decomp := by
        rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
        cases p₁ with
        | gate q₁ l₁ =>
          cases p₂ with
          | gate q₂ l₂ =>
            dsimp only [decomp] at h
            have hop : l₁.op = l₂.op := congrArg (fun x => x.1.1) h
            cases l₁ with | mk op₁ w₁ =>
            cases l₂ with | mk op₂ w₂ =>
            dsimp only at hop
            subst hop
            have hpair := eq_of_heq (Sigma.mk.inj h).2
            have hq : q₁ = q₂ := congrArg Subtype.val (Prod.mk.inj hpair).1
            have hw : w₁ = w₂ := (Prod.mk.inj hpair).2
            subst hq; subst hw; rfl
      have hcard_le := Nat.card_le_card_of_injective decomp hinj
      refine hcard_le.trans ?_
      rw [Nat.card_sigma]
      have hOpCard : Fintype.card (OracleOp w) = 6 := by
        let e : OracleOp w ≃ Option Boolean.Op :=
          { toFun := fun | .bool op => some op | .oracle => none
            invFun := fun | some op => .bool op | none => .oracle
            left_inv := fun x => by cases x <;> rfl
            right_inv := fun x => by cases x <;> rfl }
        rw [Fintype.card_congr e, Fintype.card_option, Boolean.Op.card]
      have hSubCard : Fintype.card {op : OracleOp w // oracleOpCost w op ≤ b} ≤ 6 := by
        calc Fintype.card {op : OracleOp w // oracleOpCost w op ≤ b}
            ≤ Fintype.card (OracleOp w) := Fintype.card_subtype_le _
          _ = 6 := hOpCard
      calc ∑ op : {op : OracleOp w // oracleOpCost w op ≤ b},
            Nat.card ({q : Program (oracleSignature w) L g //
              q.cost (oracleOpCost w) ≤ b - oracleOpCost w op.1} ×
              (Fin ((oracleSignature w).Arity op.1) → Wire L g))
          ≤ ∑ _op : {op : OracleOp w // oracleOpCost w op ≤ b},
              6 ^ g * (L + s + 1) ^ (2 * b) := by
            refine Finset.sum_le_sum fun op _ => ?_
            rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Wire L g), Wire.card,
              Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
            have hq := ih (b - oracleOpCost w op.1) (by omega)
            have hbase : (L + g) ^ (oracleSignature w).Arity op.1 ≤
                (L + s + 1) ^ (2 * oracleOpCost w op.1) := by
              calc (L + g) ^ (oracleSignature w).Arity op.1
                  ≤ (L + s + 1) ^ (oracleSignature w).Arity op.1 :=
                    Nat.pow_le_pow_left (by omega) _
                _ ≤ (L + s + 1) ^ (2 * oracleOpCost w op.1) :=
                    Nat.pow_le_pow_right (by omega) (arity_le_two_mul_oracleOpCost w op.1)
            calc Nat.card {q : Program (oracleSignature w) L g //
                    q.cost (oracleOpCost w) ≤ b - oracleOpCost w op.1} *
                    (L + g) ^ (oracleSignature w).Arity op.1
                ≤ (6 ^ g * (L + s + 1) ^ (2 * (b - oracleOpCost w op.1))) *
                    (L + s + 1) ^ (2 * oracleOpCost w op.1) :=
                  Nat.mul_le_mul hq hbase
              _ = 6 ^ g *
                    (L + s + 1) ^ (2 * (b - oracleOpCost w op.1) + 2 * oracleOpCost w op.1) := by
                  rw [mul_assoc, ← pow_add]
              _ = 6 ^ g * (L + s + 1) ^ (2 * b) := by
                  have hle := op.2
                  rw [show 2 * (b - oracleOpCost w op.1) + 2 * oracleOpCost w op.1 = 2 * b by omega]
        _ = Fintype.card {op : OracleOp w // oracleOpCost w op ≤ b} *
              (6 ^ g * (L + s + 1) ^ (2 * b)) := by
            simp
        _ ≤ 6 * (6 ^ g * (L + s + 1) ^ (2 * b)) := Nat.mul_le_mul_right _ hSubCard
        _ = 6 ^ (g + 1) * (L + s + 1) ^ (2 * b) := by rw [pow_succ', mul_assoc]
    · have hempty : IsEmpty {p : Program (oracleSignature w) L (g + 1) //
          p.cost (oracleOpCost w) ≤ b} :=
        ⟨fun ⟨p, hp⟩ => by have := gateCount_le_oracleCost p; omega⟩
      simp

/-- The finite family of oracle circuits of wire size `≤ s` on fixed input width `2 * s + n`
covers all size-`s` oracle distributions (for `1 ≤ 2 * s + n`) and has cardinality at most
`(s + 1) * 6 ^ s * (3 * s + n + 1) ^ (2 * s + n)`. -/
theorem exists_finset_oracleCircuits_le (w n s : ℕ) (hpos : 1 ≤ 2 * s + n) :
    ∃ F : Finset (Circuit (oracleSignature w) (2 * s + n) n),
      F.card ≤ (s + 1) * 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) ∧
      (∀ G ∈ F, oracleWireSize G ≤ s) ∧
      ∀ (O : BitString w → Bool) (D : PMF (BitString n)),
        IsSizeSOracleDistribution w n s O D →
        ∃ G ∈ F, oracleCircuitDistribution O G = D := by
  classical
  let L := 2 * s + n
  let T := Σ g : Fin (s + 1),
    {p : Program (oracleSignature w) L g.1 // p.cost (oracleOpCost w) ≤ s} ×
    (Fin n → Wire L g.1)
  have : Fintype T := Fintype.ofFinite T
  let toCirc : T → Circuit (oracleSignature w) L n := fun t => ⟨t.2.1.1, t.2.2⟩
  let F : Finset (Circuit (oracleSignature w) L n) := Finset.univ.image toCirc
  refine ⟨F, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    dsimp only [T]
    rw [Nat.card_sigma]
    calc ∑ g : Fin (s + 1),
          Nat.card ({p : Program (oracleSignature w) L g.1 // p.cost (oracleOpCost w) ≤ s} ×
            (Fin n → Wire L g.1))
        ≤ ∑ _g : Fin (s + 1), 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Wire L g.1), Wire.card,
            Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
          have hg_le : g.1 ≤ s := Nat.le_of_lt_succ g.2
          have hprog := (card_oraclePrograms_le w L s g.1 s le_rfl).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hg_le))
          have hout : (L + g.1) ^ n ≤ (3 * s + n + 1) ^ n :=
            Nat.pow_le_pow_left (by dsimp only [L]; omega) n
          have hL : L + s + 1 = 3 * s + n + 1 := by dsimp only [L]; omega
          rw [hL] at hprog
          calc Nat.card {p : Program (oracleSignature w) L g.1 //
                  p.cost (oracleOpCost w) ≤ s} * (L + g.1) ^ n
              ≤ (6 ^ s * (3 * s + n + 1) ^ (2 * s)) * (3 * s + n + 1) ^ n :=
                Nat.mul_le_mul hprog hout
            _ = 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by rw [mul_assoc, ← pow_add]
      _ = (s + 1) * 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by simp [mul_assoc]
  · intro G hG
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hG
    rw [oracleWireSize_eq_oracleOpCost]
    exact t.2.1.2
  · intro O D hD
    obtain ⟨G, hGs, rfl⟩ := exists_oracleCircuit_fixedInput hpos hD
    rw [oracleWireSize_eq_oracleOpCost] at hGs
    have hglen : G.size ≤ s := (gateCount_le_oracleCost G.program).trans hGs
    exact ⟨G, Finset.mem_image.mpr
      ⟨⟨⟨G.size, Nat.lt_succ_of_le hglen⟩, (⟨G.program, hGs⟩, G.outputs)⟩, Finset.mem_univ _, rfl⟩,
      rfl⟩

/-- Wire-weighted counting bound for size-`s` oracle circuit distributions, independent of the
oracle width `w` (`Hardness.tex:163`). -/
theorem card_sizeSOracleDistributions_le (w n s : ℕ) (O : BitString w → Bool) :
    {D : PMF (BitString n) | IsSizeSOracleDistribution w n s O D}.Finite ∧
    {D : PMF (BitString n) | IsSizeSOracleDistribution w n s O D}.ncard ≤
      (s + 1) * 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by
  classical
  by_cases h0 : 2 * s + n = 0
  · obtain rfl : s = 0 := by omega
    obtain rfl : n = 0 := by omega
    have hsub : {D : PMF (BitString 0) | IsSizeSOracleDistribution w 0 0 O D} ⊆
        {PMF.uniformOfFintype (BitString 0)} := by
      intro D _
      rw [Set.mem_singleton_iff]
      ext x
      have hx : ∀ y : BitString 0, y = x := fun y => Subsingleton.elim y x
      have hsumD : D x = 1 := by
        have := D.tsum_coe
        rw [tsum_fintype, Fintype.sum_eq_single x (fun y hy => (hy (hx y)).elim)] at this
        exact this
      have hsumU : (PMF.uniformOfFintype (BitString 0)) x = 1 := by
        simp [PMF.uniformOfFintype_apply, BitString]
      rw [hsumD, hsumU]
    refine ⟨(Set.finite_singleton _).subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  · have hpos : 1 ≤ 2 * s + n := by omega
    let L := 2 * s + n
    let T := Σ g : Fin (s + 1),
      {p : Program (oracleSignature w) L g.1 // p.cost (oracleOpCost w) ≤ s} ×
      (Fin n → Wire L g.1)
    let evalT : T → PMF (BitString n) := fun p => oracleCircuitDistribution O ⟨p.2.1.1, p.2.2⟩
    have hcover : {D : PMF (BitString n) | IsSizeSOracleDistribution w n s O D} ⊆
        Set.range evalT := by
      intro D hD
      obtain ⟨G, hGs, rfl⟩ := exists_oracleCircuit_fixedInput hpos hD
      rw [oracleWireSize_eq_oracleOpCost] at hGs
      have hglen : G.size ≤ s := (gateCount_le_oracleCost G.program).trans hGs
      exact ⟨⟨⟨G.size, Nat.lt_succ_of_le hglen⟩, (⟨G.program, hGs⟩, G.outputs)⟩, rfl⟩
    have hfin : (Set.range evalT).Finite := Set.finite_range evalT
    refine ⟨hfin.subset hcover, ?_⟩
    have hncard : {D : PMF (BitString n) | IsSizeSOracleDistribution w n s O D}.ncard ≤
        Nat.card T := by
      refine (Set.ncard_le_ncard hcover hfin).trans ?_
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
    refine hncard.trans ?_
    dsimp only [T]
    rw [Nat.card_sigma]
    calc ∑ g : Fin (s + 1),
          Nat.card ({p : Program (oracleSignature w) L g.1 // p.cost (oracleOpCost w) ≤ s} ×
            (Fin n → Wire L g.1))
        ≤ ∑ _g : Fin (s + 1), 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Wire L g.1), Wire.card,
            Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
          have hg_le : g.1 ≤ s := Nat.le_of_lt_succ g.2
          have hprog := (card_oraclePrograms_le w L s g.1 s le_rfl).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hg_le))
          have hout : (L + g.1) ^ n ≤ (3 * s + n + 1) ^ n :=
            Nat.pow_le_pow_left (by dsimp only [L]; omega) n
          have hL : L + s + 1 = 3 * s + n + 1 := by dsimp only [L]; omega
          rw [hL] at hprog
          calc Nat.card {p : Program (oracleSignature w) L g.1 //
                  p.cost (oracleOpCost w) ≤ s} * (L + g.1) ^ n
              ≤ (6 ^ s * (3 * s + n + 1) ^ (2 * s)) * (3 * s + n + 1) ^ n :=
                Nat.mul_le_mul hprog hout
            _ = 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by rw [mul_assoc, ← pow_add]
      _ = (s + 1) * 6 ^ s * (3 * s + n + 1) ^ (2 * s + n) := by simp [mul_assoc]

/-- Finite cover and cardinality bound for all `OracleCircuitAdversary w n` of wire-weighted
size `≤ s`, independent of oracle width `w` (`online.tex:380`). -/
theorem exists_finset_oracleCircuitAdversary_le (w n s : ℕ) :
    ∃ F : Finset (OracleCircuitAdversary w n),
      F.card ≤ (s + 1) ^ 2 * 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) ∧
      (∀ adv ∈ F, adv.size ≤ s) ∧
      ∀ adv : OracleCircuitAdversary w n, adv.size ≤ s → adv ∈ F := by
  classical
  let T := Σ (st : Fin (s + 1)) (g : Fin (s + 1)),
    {p : Program (oracleSignature w) (st.1 + 1) g.1 // p.cost (oracleOpCost w) ≤ s - st.1} ×
      (Fin (st.1 + 1 + n) → Wire (st.1 + 1) g.1)
  have : Fintype T := Fintype.ofFinite T
  let mkAdv : T → OracleCircuitAdversary w n := fun ⟨st, _, ⟨prog, _⟩, outs⟩ =>
    { stateBits := st.1, circuit := ⟨prog, outs⟩ }
  let F : Finset (OracleCircuitAdversary w n) := Finset.univ.image mkAdv
  refine ⟨F, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    dsimp only [T]
    rw [Nat.card_sigma]
    calc ∑ st : Fin (s + 1),
          Nat.card (Σ g : Fin (s + 1),
            {p : Program (oracleSignature w) (st.1 + 1) g.1 // p.cost (oracleOpCost w) ≤ s - st.1} ×
              (Fin (st.1 + 1 + n) → Wire (st.1 + 1) g.1))
        ≤ ∑ _st : Fin (s + 1), (s + 1) * 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) := by
          refine Finset.sum_le_sum fun st _ => ?_
          rw [Nat.card_sigma]
          calc ∑ g : Fin (s + 1),
                Nat.card ({p : Program (oracleSignature w) (st.1 + 1) g.1 //
                  p.cost (oracleOpCost w) ≤ s - st.1} ×
                  (Fin (st.1 + 1 + n) → Wire (st.1 + 1) g.1))
              ≤ ∑ _g : Fin (s + 1), 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) := by
                refine Finset.sum_le_sum fun g _ => ?_
                rw [Nat.card_prod, Nat.card_fun,
                  Nat.card_eq_fintype_card (α := Wire (st.1 + 1) g.1), Wire.card,
                  Nat.card_eq_fintype_card (α := Fin (st.1 + 1 + n)), Fintype.card_fin]
                have hst_le : st.1 ≤ s := Nat.le_of_lt_succ st.2
                have hg_le : g.1 ≤ s := Nat.le_of_lt_succ g.2
                have hprog := (card_oraclePrograms_le w (st.1 +
                  1) s g.1 (s - st.1) (by omega)).trans
                  (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hg_le)
                    (Nat.pow_le_pow_left (by omega : st.1 + 1 + s + 1 ≤
                      2 * s + 2) (2 * (s - st.1))))
                have hprog2 : Nat.card {p : Program (oracleSignature w) (st.1 + 1) g.1 //
                    p.cost (oracleOpCost w) ≤ s - st.1} ≤ 6 ^ s * (2 * s + 2) ^ (2 * s) :=
                  hprog.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
                have hout : (st.1 + 1 + g.1) ^ (st.1 + 1 + n) ≤ (2 * s + 2) ^ (s + 1 + n) :=
                  (Nat.pow_le_pow_left (by omega) _).trans
                    (Nat.pow_le_pow_right (by omega) (by omega))
                calc Nat.card {p : Program (oracleSignature w) (st.1 + 1) g.1 //
                        p.cost (oracleOpCost w) ≤ s - st.1} *
                      (st.1 + 1 + g.1) ^ (st.1 + 1 + n)
                    ≤ (6 ^ s * (2 * s + 2) ^ (2 * s)) * (2 * s + 2) ^ (s + 1 + n) :=
                      Nat.mul_le_mul hprog2 hout
                  _ = 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) := by
                      rw [mul_assoc, ← pow_add]; congr 2; omega
            _ = (s + 1) * 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) := by simp [mul_assoc]
      _ = (s + 1) ^ 2 * 6 ^ s * (2 * s + 2) ^ (3 * s + n + 1) := by simp [sq, mul_assoc]
  · intro adv hadv
    obtain ⟨⟨st, g, ⟨prog, hcost⟩, outs⟩, _, rfl⟩ := Finset.mem_image.mp hadv
    rw [OracleCircuitAdversary.size_eq, oracleWireSize_eq_oracleOpCost]
    dsimp only [mkAdv]
    have hst : st.1 ≤ s := Nat.le_of_lt_succ st.2
    omega
  · intro adv hadv
    have hst : adv.stateBits < s + 1 := by rw [OracleCircuitAdversary.size_eq] at hadv; omega
    have hcost : adv.circuit.program.cost (oracleOpCost w) ≤ s - adv.stateBits := by
      rw [OracleCircuitAdversary.size_eq, oracleWireSize_eq_oracleOpCost] at hadv
      omega
    have hg : adv.circuit.size < s + 1 := by
      have := gateCount_le_oracleCost adv.circuit.program
      omega
    exact Finset.mem_image.mpr
      ⟨⟨⟨adv.stateBits, hst⟩, ⟨adv.circuit.size, hg⟩, (⟨adv.circuit.program, hcost⟩,
        adv.circuit.outputs)⟩,
        Finset.mem_univ _, rfl⟩

end Papers.arxiv_2512_01276
