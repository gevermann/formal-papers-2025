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

public import Papers.arxiv_2511_14127.Defs
public import Papers.arxiv_2511_14127.Hypergraph

import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Binomial
import Papers.arxiv_2511_14127.Prelim

/-!
# Removing Large Influences: Locality, Dyadic Weights, and Variance (Section 3.1)

This module formalizes Lemmas 3.3 and 3.4 (`lem:locality_single_non-dyadic` and
`lem:dyadic_weight_eps`) together with the high-degree input set and Chebyshev variance estimates
used in Lemma 3.5 (`lem:dyadic_weight_after_cond`), unconditionally under standard Lean axioms.

## Main definitions

- `highDegInputs`: input coordinates of a Boolean map affecting at least `n / A` output bits.
- `dyadicWeightEpsConst`: explicit universal constant in Lemma 3.4.

## Main results

- `locality_single_non_dyadic`: Lemma 3.3 (`lem:locality_single_non-dyadic`,
  `[kane2024locality, Thm. 5.7]`), plus `locality_single_non_dyadic_d0_false` witnessing that the
  literal statement requires `d ≥ 1`.
- `dyadic_weight_eps`: Lemma 3.4 (`lem:dyadic_weight_eps`).
- `card_highDegInputs_le`, `weight_variance_le`, `weight_mean_dev_le_quarter`: high-degree input
  count and Chebyshev concentration for the Hamming weight after conditioning.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Lemma 3.3 (`lem:locality_single_non-dyadic`, `[kane2024locality, Thm. 5.7]`) -/

private theorem factorial_le_two_pow_sq (d : ℕ) : (d.factorial : ℝ) ≤ (2 : ℝ) ^ (d * d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hd1 : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d + 1)).le
    calc
      ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ)
          ≤ (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (d * d) := by gcongr
      _ = (2 : ℝ) ^ ((d + 1) + d * d) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ ((d + 1) * (d + 1)) :=
            pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem dist_bool_eq_abs_true (P Q : PMF Bool) :
    dist P Q = |(P true).toReal - (Q true).toReal| := by
  rw [dist_eq, Fintype.sum_bool]
  have hP : (P true).toReal + (P false).toReal = 1 := by
    have h := _root_.PMF.tsum_coe P
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at h'
    exact h'
  have hQ : (Q true).toReal + (Q false).toReal = 1 := by
    have h := _root_.PMF.tsum_coe Q
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at h'
    exact h'
  have hsub : (P false).toReal - (Q false).toReal = -((P true).toReal - (Q true).toReal) := by
    linarith
  rw [hsub, abs_neg]
  ring

theorem marginal_biasedProduct_isProduct (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (I : Finset (Fin n)) :
    IsProductDist (marginal (biasedProduct n γ h0 h1) I) := by
  classical
  have hmarg : marginal (biasedProduct n γ h0 h1) I = pi (fun _ : I => biasedBit γ h0 h1) := by
    ext y
    rw [marginal_apply, pi_apply]
    let e : BitString n ≃ (I → Bool) × ({j : Fin n // j ∉ I} → Bool) :=
      { toFun := fun x => (I.restrict x, fun j => x j.1)
        invFun := fun p j => if hj : j ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
        left_inv := fun x => by ext j; by_cases hj : j ∈ I <;> simp [Finset.restrict, hj]
        right_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ ?_
          · funext j; simp [Finset.restrict, j.2]
          · funext j; simp [j.2] }
    have hsum : (∑ x : BitString n,
          @ite ℝ≥0∞ (y = I.restrict x) (Classical.propDecidable _)
            (biasedProduct n γ h0 h1 x) 0) =
        ∑ p : (I → Bool) × ({j : Fin n // j ∉ I} → Bool),
          if y = p.1 then biasedProduct n γ h0 h1 (e.symm p) else 0 := by
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      have hleft : e.symm (e x) = x := e.symm_apply_apply x
      have hfst : (e x).1 = I.restrict x := rfl
      rw [hleft, hfst]
      split_ifs <;> rfl
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      have hsplit : ∀ b : {j : Fin n // j ∉ I} → Bool,
          biasedProduct n γ h0 h1 (e.symm (y, b)) =
          (∏ i : I, biasedBit γ h0 h1 (y i)) *
            (∏ j : {j : Fin n // j ∉ I}, biasedBit γ h0 h1 (b j)) := by
        intro b
        rw [biasedProduct_apply_prod,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ I)]
        congr 1
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
          · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
          · intro j hj; simp [e, (Finset.mem_filter.mp hj).2]
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
          · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
          · intro j hj; simp [e, (Finset.mem_filter.mp hj).2]
      simp_rw [hsplit, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (_ : {j : Fin n // j ∉ I}) (b : Bool) => biasedBit γ h0 h1 b)]
      have hone : ∀ j : {j : Fin n // j ∉ I}, ∑ b : Bool, biasedBit γ h0 h1 b = 1 := fun _ => by
        simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
      rw [Finset.prod_eq_one (fun j _ => hone j), mul_one]
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoord : ∀ i : I, coordMarginal (marginal (biasedProduct n γ h0 h1) I) i =
      biasedBit γ h0 h1 := by
    intro i
    rw [hmarg]
    ext b
    rw [coordMarginal_apply]
    let e : (I → Bool) ≃ Bool × ({j : I // j ≠ i} → Bool) :=
      { toFun := fun x => (x i, fun j => x j.1)
        invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun x => by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun ⟨a, c⟩ => by
          refine Prod.ext ?_ ?_
          · simp
          · funext j; simp [j.2] }
    have hsum : (∑ x : I → Bool,
          @ite ℝ≥0∞ (b = x i) (Classical.propDecidable _)
            (pi (fun _ : I => biasedBit γ h0 h1) x) 0) =
        ∑ p : Bool × ({j : I // j ≠ i} → Bool),
          if b = p.1 then pi (fun _ : I => biasedBit γ h0 h1) (e.symm p) else 0 := by
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      have hleft : e.symm (e x) = x := e.symm_apply_apply x
      have hfst : (e x).1 = x i := rfl
      rw [hleft, hfst]
      split_ifs <;> rfl
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      have hsplit : ∀ c : {j : I // j ≠ i} → Bool,
          pi (fun _ : I => biasedBit γ h0 h1) (e.symm (b, c)) =
          biasedBit γ h0 h1 b * ∏ j : {j : I // j ≠ i}, biasedBit γ h0 h1 (c j) := by
        intro c
        rw [pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [e]
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
          · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
          · intro j hj; simp [e, (Finset.mem_erase.mp hj).1]
      simp_rw [hsplit, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (_ : {j : I // j ≠ i}) (a : Bool) => biasedBit γ h0 h1 a)]
      have hone : ∀ j : {j : I // j ≠ i}, ∑ a : Bool, biasedBit γ h0 h1 a = 1 := fun _ => by
        simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
      rw [Finset.prod_eq_one (fun j _ => hone j), mul_one]
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmarg] at hcoord
  rw [isProductDist_iff, hmarg]
  congr 1; funext i; exact (hcoord i).symm

theorem coordMarginal_biasedProduct (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : Fin n) :
    coordMarginal (biasedProduct n γ h0 h1) i = biasedBit γ h0 h1 := by
  ext b
  rw [coordMarginal_apply]
  let e : BitString n ≃ Bool × ({j : Fin n // j ≠ i} → Bool) :=
    { toFun := fun x => (x i, fun j => x j.1)
      invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun x => by ext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun ⟨a, c⟩ => by
        refine Prod.ext ?_ ?_
        · simp
        · funext j; simp [j.2] }
  have hsum : (∑ x : BitString n,
        @ite ℝ≥0∞ (b = x i) (Classical.propDecidable _) (biasedProduct n γ h0 h1 x) 0) =
      ∑ p : Bool × ({j : Fin n // j ≠ i} → Bool),
        if b = p.1 then biasedProduct n γ h0 h1 (e.symm p) else 0 := by
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have hleft : e.symm (e x) = x := e.symm_apply_apply x
    have hfst : (e x).1 = x i := rfl
    rw [hleft, hfst]
    split_ifs <;> rfl
  rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    have hsplit : ∀ c : {j : Fin n // j ≠ i} → Bool,
        biasedProduct n γ h0 h1 (e.symm (b, c)) =
        biasedBit γ h0 h1 b * ∏ j : {j : Fin n // j ≠ i}, biasedBit γ h0 h1 (c j) := by
      intro c
      rw [biasedProduct_apply_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
        · intro j hj; simp [e, (Finset.mem_erase.mp hj).1]
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (_ : {j : Fin n // j ≠ i}) (a : Bool) => biasedBit γ h0 h1 a)]
    have hone : ∀ j : {j : Fin n // j ≠ i}, ∑ a : Bool, biasedBit γ h0 h1 a = 1 := fun _ => by
      simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
    rw [Finset.prod_eq_one (fun j _ => hone j), mul_one]
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lemma 3.3 (`lem:locality_single_non-dyadic`, `[kane2024locality, Thm. 5.7]`):
for `d ≥ 1`, `1 ≤ k ≤ n - 1`, and a `d`-local function `f`, if `binRepErr (k / n) d ≥ δ > 0`,
then `dist (outputDist f) (sliceUniform n k _) ≥ 1 - 4 * √(2n) * exp (-n * δ^(40 * d))`. -/
theorem locality_single_non_dyadic {m n d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {f : BitString m → BitString n} (hf : IsLocal d f) {δ : ℝ} (hδ : 0 < δ)
    (herr : δ ≤ binRepErr ((k : ℝ) / (n : ℝ)) d) :
    1 - 4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ (40 * d)) ≤
      dist (outputDist f) (sliceUniform n k (by omega)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hγ0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hγ1 : (k : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (by exact_mod_cast (show k ≤ n by omega))
  -- Step 1: `δ ≤ 2^(-(d+1)) ≤ 1/4`, so `C = 4 / δ^2 ≥ 1` and `4 * α_d(C) ≤ (1/δ)^(40d - 2)`.
  have hδ_le : δ ≤ 1 / (2 : ℝ) ^ (d + 1) := le_trans herr (binRepErr_le_half_pow hγ0 hγ1 d)
  have hinv_ge : (2 : ℝ) ^ (d + 1) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d + 1))).mp hδ_le
    linarith
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    refine le_trans hδ_le ?_
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) this
  let C : ℝ := 4 / δ ^ 2
  have hC_ge1 : 1 ≤ C := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hα_ub : 4 * indepSetFactor d C ≤ (1 / δ) ^ (40 * d - 2) := by
    have h1 := indepSetFactor_le d hC_ge1
    have hfac := factorial_le_two_pow_sq d
    have h96 : (96 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
    have hCpow : C ^ d = (4 : ℝ) ^ d * (1 / δ) ^ (2 * d) := by
      simp only [C, div_pow, one_div, inv_pow, ← pow_mul, mul_comm 2 d]
      ring
    have hpre : 4 * indepSetFactor d C ≤
        (2 : ℝ) ^ (12 * (d * d)) * (1 / δ) ^ (2 * d) := by
      have hstep1 : 4 * indepSetFactor d C ≤
          4 * ((24 : ℝ) ^ d * ((d.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (d * (d - 1) / 2) *
            ((4 : ℝ) ^ d * (1 / δ) ^ (2 * d))) := by
        rw [← hCpow]; gcongr
      refine le_trans hstep1 ?_
      have hcomb : 4 * ((24 : ℝ) ^ d * ((d.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (d * (d - 1) / 2) *
            ((4 : ℝ) ^ d * (1 / δ) ^ (2 * d))) =
          (4 * (96 : ℝ) ^ d * ((d.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (d * (d - 1) / 2)) *
            (1 / δ) ^ (2 * d) := by
        rw [show (96 : ℝ) = 24 * 4 by norm_num, mul_pow]; ring
      rw [hcomb]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hfac2 : (d.factorial : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (d * d)) := by
        calc
          (d.factorial : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hfac 2
          _ = (2 : ℝ) ^ (2 * (d * d)) := by rw [← pow_mul, mul_comm]
      have hhalf : d * (d - 1) / 2 ≤ d * d := by
        have : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
        exact le_trans (Nat.div_le_self _ 2) this
      calc
        4 * (96 : ℝ) ^ d * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (d * (d - 1) / 2)
            ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 7) ^ d * (2 : ℝ) ^ (2 * (d * d)) * (2 : ℝ) ^ (d * d) := by
              gcongr <;> norm_num
        _ = (2 : ℝ) ^ (2 + 7 * d + 2 * (d * d) + d * d) := by
              rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (12 * (d * d)) :=
              pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hbig : (2 : ℝ) ^ (12 * (d * d)) ≤ (1 / δ) ^ (38 * d - 2) := by
      calc
        (2 : ℝ) ^ (12 * (d * d))
            ≤ (2 : ℝ) ^ ((d + 1) * (38 * d - 2)) :=
              pow_le_pow_right₀ (by norm_num) (by
                have h38 : 38 * d - 2 + 2 = 38 * d := by omega
                nlinarith)
        _ = ((2 : ℝ) ^ (d + 1)) ^ (38 * d - 2) := by rw [pow_mul]
        _ ≤ (1 / δ) ^ (38 * d - 2) := pow_le_pow_left₀ (by positivity) hinv_ge _
    calc
      4 * indepSetFactor d C ≤ (2 : ℝ) ^ (12 * (d * d)) * (1 / δ) ^ (2 * d) := hpre
      _ ≤ (1 / δ) ^ (38 * d - 2) * (1 / δ) ^ (2 * d) := by gcongr
      _ = (1 / δ) ^ (40 * d - 2) := by
            rw [← pow_add]; congr 1; omega
  -- Step 2: Apply hypergraph independent-set peeling to `depHypergraph f`.
  obtain ⟨S, I, hIind, hS_le, hI_ge⟩ :=
    hypergraph_exists_indepSet (depHypergraph f) (depHypergraph_maxDegreeLe hf) hC_ge1
  have hI_ge' : (n : ℝ) / indepSetFactor d C ≤ (I.card : ℝ) := by
    simpa [Fintype.card_fin] using hI_ge
  have hI_nonempty : I.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (I.card : ℝ) :=
      lt_of_lt_of_le (div_pos hn_pos (indepSetFactor_pos d hC_ge1)) hI_ge'
    exact_mod_cast hpos
  -- Step 3: Compare `W = biasedProduct n (k/n)` with `sliceUniform n k`.
  let W : PMF (BitString n) := biasedProduct n ((k : ℝ) / (n : ℝ)) hγ0 hγ1
  let ν : ℝ := 1 / Real.sqrt (2 * (n : ℝ))
  have hν_pos : 0 < ν := by positivity
  have hdom : ∀ x : BitString n, ν * (sliceUniform n k (by omega) x).toReal ≤ (W x).toReal := by
    intro x
    rw [sliceUniform_apply]
    by_cases hwx : weight x = k
    · simp only [hwx, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hWx : (W x).toReal =
          ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
        simp only [W, biasedProduct_apply, hwx, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hγ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1)]
      rw [hWx]
      have hch := choose_ge_two_pow_binEntropy_div_sqrt hk1 hkn
      have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; field_simp
      have hden_pos : (0 : ℝ) < ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
        rw [h1sub]; positivity
      have hent : (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((k : ℝ) / (n : ℝ))) =
          1 / (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) := by
        -- `2^(n * H(k/n)) = n^n / (k^k * (n - k)^(n - k))`.
        have h1 : (n : ℝ) * binEntropy2 ((k : ℝ) / (n : ℝ)) =
            Real.logb 2 (1 / (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k))) := by
          have hlhs : (n : ℝ) * binEntropy2 ((k : ℝ) / (n : ℝ)) =
              (k : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 (k : ℝ)) +
              ((n - k : ℕ) : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 ((n - k : ℕ) : ℝ)) := by
            simp only [binEntropy2_eq, h1sub, one_div, Real.logb_inv]
            rw [Real.logb_div hk_pos.ne' hn_pos.ne', Real.logb_div hnk_pos.ne' hn_pos.ne']
            have hkn_cast : (n : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) = ((n - k : ℕ) : ℝ) := by
              field_simp
            have hk_cast : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) := by field_simp
            rw [mul_add, ← mul_assoc, ← mul_assoc, hk_cast, hkn_cast]
            ring
          have hrhs : Real.logb 2
              (1 / (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k))) =
              (k : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 (k : ℝ)) +
              ((n - k : ℕ) : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 ((n - k : ℕ) : ℝ)) := by
            rw [h1sub, one_div, Real.logb_inv,
              Real.logb_mul (pow_ne_zero _ (div_ne_zero hk_pos.ne' hn_pos.ne'))
                (pow_ne_zero _ (div_ne_zero hnk_pos.ne' hn_pos.ne')),
              Real.logb_pow, Real.logb_pow,
              Real.logb_div hk_pos.ne' hn_pos.ne', Real.logb_div hnk_pos.ne' hn_pos.ne']
            ring
          rw [hlhs, hrhs]
        rw [h1, Real.rpow_logb (by norm_num) (by norm_num) (div_pos zero_lt_one hden_pos)]
      rw [hent] at hch
      have hsqrt_le : Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) ≤
        Real.sqrt (2 * (n : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [h1sub]
        have hquad : 4 * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
            rw [Nat.cast_sub (by omega)]; ring
          nlinarith [sq_nonneg ((k : ℝ) - ((n - k : ℕ) : ℝ))]
        have hrew : 8 * (k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) =
            2 * (4 * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (n : ℝ) := by ring
        rw [hrew, div_le_iff₀ hn_pos]
        nlinarith
      have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hch' : 1 / (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) /
          Real.sqrt (2 * (n : ℝ)) ≤ (n.choose k : ℝ) := by
        refine le_trans ?_ hch
        exact div_le_div_of_nonneg_left (by positivity)
          (Real.sqrt_pos.mpr (by rw [h1sub]; positivity)) hsqrt_le
      have hch'' : ν ≤ (n.choose k : ℝ) *
          (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) := by
        simp only [ν]
        have := (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hch'
        have h1' := (div_le_iff₀ hden_pos).mp (show 1 / (((k : ℝ) / (n : ℝ)) ^ k *
            (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) ≤ (n.choose k : ℝ) * Real.sqrt (2 * (n : ℝ)) by
          linarith)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        linarith
      rw [mul_inv_le_iff₀ hch_pos]
      linarith
    · simp only [hwx, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
      exact ENNReal.toReal_nonneg
  -- Step 4: For each restriction `ρ : S → Bool`, apply `dist_ge_of_product_marginals`.
  have hρ_dist : ∀ ρ : S → Bool,
      1 - 2 * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2) / ν ≤
        dist (outputDist (restrictFuncSub f S ρ)) (sliceUniform n k (by omega)) := by
    intro ρ
    refine dist_ge_of_product_marginals (outputDist (restrictFuncSub f S ρ))
      (sliceUniform n k (by omega)) W I hI_nonempty
      (marginal_outputDist_restrictFuncSub_isProduct f S ρ I hIind)
      (marginal_biasedProduct_isProduct n hγ0 hγ1 I) hδ.le hν_pos ?_ hdom
    intro i _
    rw [dist_bool_eq_abs_true, coordMarginal_biasedProduct, biasedBit_apply_toReal]
    simp only [↓reduceIte]
    obtain ⟨a, ha⟩ := exists_coordMarginal_outputDist_eq_dyadic (isLocal_restrictFuncSub hf S ρ) i
    rw [ha, abs_sub_comm]
    exact le_trans herr (binRepErr_le ((k : ℝ) / (n : ℝ)) d a)
  -- Step 5: Average over `ρ : S → Bool` via `dist_uniform_mixture_ge`.
  rw [outputDist_eq_uniform_bind_restrictFuncSub f S]
  have hmix := dist_uniform_mixture_ge (fun ρ : S → Bool => outputDist (restrictFuncSub f S ρ))
    (sliceUniform n k (by omega)) hρ_dist
  refine le_trans ?_ hmix
  have hcardS : (Fintype.card (S → Bool) : ℝ) = (2 : ℝ) ^ S.card := by simp
  rw [hcardS]
  -- Simplify `2^|S| * (2 * exp (-δ^2 |I| / 2) / ν) ≤ 4 √(2n) * exp (-n δ^(40d))`.
  have h2S : (2 : ℝ) ^ S.card ≤ Real.exp (S.card : ℝ) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ S.card ≤ (Real.exp 1) ^ S.card := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (S.card : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hS_ub : (S.card : ℝ) ≤ δ ^ 2 * (I.card : ℝ) / 4 := by
    have h1 : (I.card : ℝ) / C = δ ^ 2 * (I.card : ℝ) / 4 := by simp only [C]; field_simp
    linarith
  have hI_exp : (n : ℝ) * δ ^ (40 * d) ≤ δ ^ 2 * (I.card : ℝ) / 4 := by
    have h1 : (n : ℝ) / (4 * indepSetFactor d C) ≤ (I.card : ℝ) / 4 := by
      rw [mul_comm 4, ← div_div]; linarith
    have h2 : (n : ℝ) * δ ^ (40 * d - 2) ≤ (I.card : ℝ) / 4 := by
      have hinv : δ ^ (40 * d - 2) = 1 / (1 / δ) ^ (40 * d - 2) := by
        simp only [one_div, inv_pow, inv_inv]
      rw [hinv, mul_one_div]
      exact le_trans (div_le_div_of_nonneg_left hn_pos.le
        (mul_pos (by norm_num) (indepSetFactor_pos d hC_ge1)) hα_ub) h1
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)
    have hpow : δ ^ 2 * ((n : ℝ) * δ ^ (40 * d - 2)) = (n : ℝ) * δ ^ (40 * d) := by
      rw [mul_left_comm, ← pow_add, show 2 + (40 * d - 2) = 40 * d by omega]
    linarith
  have hexp_le : (2 : ℝ) ^ S.card * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2) ≤
      Real.exp (-(n : ℝ) * δ ^ (40 * d)) := by
    calc
      (2 : ℝ) ^ S.card * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2)
          ≤ Real.exp (S.card : ℝ) * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2) := by gcongr
      _ = Real.exp ((S.card : ℝ) - δ ^ 2 * (I.card : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(n : ℝ) * δ ^ (40 * d)) := Real.exp_le_exp.mpr (by linarith)
  have hν_inv : 1 / ν = Real.sqrt (2 * (n : ℝ)) := by simp [ν]
  have hrw : (2 : ℝ) ^ S.card * (2 * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2) / ν) =
      2 * Real.sqrt (2 * (n : ℝ)) *
        ((2 : ℝ) ^ S.card * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2)) := by
    rw [div_eq_mul_one_div, hν_inv]; ring
  rw [hrw]
  have hle : 2 * Real.sqrt (2 * (n : ℝ)) *
        ((2 : ℝ) ^ S.card * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2)) ≤
      4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ (40 * d)) := by
    calc
      2 * Real.sqrt (2 * (n : ℝ)) *
          ((2 : ℝ) ^ S.card * Real.exp (-(δ ^ 2 * (I.card : ℝ)) / 2))
          ≤ 2 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ (40 * d)) := by gcongr
      _ ≤ 4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ (40 * d)) := by
            have : 0 ≤ Real.sqrt (2 * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ (40 * d)) := by
              positivity
            linarith
  linarith

/-- Witness for `## Formalization Notes`: at `d = 0`, the literal inequality of Lemma 3.3
(`lem:locality_single_non-dyadic`) fails because `δ^(40 * 0) = 1` does not decay with `δ` while a
constant `0`-local function outputs a fixed weight-`1` string at distance `1 - 1 / n` from `D_1`. -/
theorem locality_single_non_dyadic_d0_false :
    ∃ (m n k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (f : BitString m → BitString n) (δ : ℝ),
      IsLocal 0 f ∧ 0 < δ ∧ δ ≤ binRepErr ((k : ℝ) / (n : ℝ)) 0 ∧
      dist (outputDist f) (sliceUniform n k (by omega)) <
        1 - 4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ (40 * 0)) := by
  let x₀ : BitString 100 := Function.update (fun _ => false) ⟨0, by norm_num⟩ true
  let f : BitString 0 → BitString 100 := fun _ => x₀
  refine ⟨0, 100, 1, by norm_num, by norm_num, f, 1 / 100, ?_, by norm_num, ?_, ?_⟩
  · intro i
    have hempty : depInputs f i = ∅ := by
      ext j; exact Fin.elim0 j
    simp [hempty]
  · obtain ⟨a, ha⟩ := exists_binRepErr_eq (((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) 0
    rw [ha]
    fin_cases a <;> norm_num
  · have hwx₀ : weight x₀ = 1 := by
      have h0 : (fun _ : Fin 100 => false) ⟨0, by norm_num⟩ = false := rfl
      have h1 := weight_update_true (x := fun _ : Fin 100 => false) (i := ⟨0, by norm_num⟩) h0
      have hw0 : weight (fun _ : Fin 100 => false) = 0 := by simp [weight_eq_sum_toNat]
      simpa [x₀, hw0] using h1
    have hdist : dist (outputDist f) (sliceUniform 100 1 (by norm_num)) = 1 - 1 / 100 := by
      have hdirac : outputDist f = _root_.PMF.pure x₀ :=
        _root_.PMF.map_const (uniformOfFintype (BitString 0)) x₀
      rw [hdirac, dist_eq_sum_filter_lt]
      have hfilt : Finset.univ.filter (fun x : BitString 100 =>
          (sliceUniform 100 1 (by norm_num) x).toReal < (_root_.PMF.pure x₀ x).toReal) = {x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hx : x = x₀
        · subst hx
          simp only [_root_.PMF.pure_apply_self, ENNReal.toReal_one, sliceUniform_apply,
            hwx₀, ↓reduceIte, Nat.choose_one_right, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          norm_num
        · simp only [hx, iff_false, _root_.PMF.pure_apply_of_ne _ _ hx, ENNReal.toReal_zero, not_lt]
          exact ENNReal.toReal_nonneg
      rw [hfilt, Finset.sum_singleton, _root_.PMF.pure_apply_self, ENNReal.toReal_one,
        sliceUniform_apply, ite_eq_left_iff.mpr (fun h => absurd hwx₀ h),
        Nat.choose_one_right, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      norm_num
    rw [hdist]
    have hsqrt : Real.sqrt (2 * (100 : ℝ)) ≤ 15 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hexp : Real.exp (-(100 : ℝ) * (1 / 100 : ℝ) ^ (40 * 0)) < 1 / 100000 := by
      simp only [Nat.mul_zero, pow_zero, mul_one, Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (x := (100 : ℝ)) (by norm_num) 4
      have hval : (100000 : ℝ) < ∑ i ∈ Finset.range 4, (100 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    push_cast
    simp only [Nat.mul_zero, pow_zero, mul_one] at hexp ⊢
    have h4 : 4 * Real.sqrt (2 * (100 : ℝ)) * Real.exp (-(100 : ℝ)) < 1 / 100 := by
      calc
        4 * Real.sqrt (2 * (100 : ℝ)) * Real.exp (-(100 : ℝ))
            ≤ 4 * 15 * Real.exp (-(100 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith : 4 * Real.sqrt (2 * (100 : ℝ)) ≤ 4 * 15)
                (Real.exp_pos _).le
        _ < 4 * 15 * (1 / 100000) := by linarith
        _ < 1 / 100 := by norm_num
    linarith

/-! ### Lemma 3.4 (`lem:dyadic_weight_eps`) -/

private theorem exp_decay_threshold {n : ℕ} (hn : 2 ^ 40 ≤ n) :
    4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) ≤
      Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ∧
    4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (2 : ℝ) ^ 40 ≤ (n : ℝ) := by exact_mod_cast hn
  have h120 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have hbase : (4 : ℝ) = ((2 : ℝ) ^ 40) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hbase]
    exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
  have h310 : (16 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
    have hbase : (4096 : ℝ) = ((2 : ℝ) ^ 40) ^ (3 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hle : (4096 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
      rw [hbase]; exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
    linarith
  have hdiff : (n : ℝ) ^ (9 / 10 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) - (n : ℝ) ^ (9 / 10 : ℝ) := by
    have hprod : (n : ℝ) ^ (19 / 20 : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hprod]
    nlinarith [Real.rpow_nonneg hn_pos.le (9 / 10 : ℝ)]
  have hexp_lb : 4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) ≤ Real.exp ((n : ℝ) ^ (9 / 10 : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (Real.rpow_nonneg hn_pos.le (9 / 10 : ℝ)) 3
    have hquad : ((n : ℝ) ^ (9 / 10 : ℝ)) ^ 2 / 2 ≤ Real.exp ((n : ℝ) ^ (9 / 10 : ℝ)) := by
      have hterm : ((n : ℝ) ^ (9 / 10 : ℝ)) ^ 2 / 2 ≤
          ∑ j ∈ Finset.range 3, ((n : ℝ) ^ (9 / 10 : ℝ)) ^ j / (j.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add]
        linarith [Real.rpow_nonneg hn_pos.le (9 / 10 : ℝ)]
      exact le_trans hterm hsum
    have h95 : ((n : ℝ) ^ (9 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (9 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h32 : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsplit : (n : ℝ) ^ (9 / 5 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [Real.sqrt_mul (by norm_num)]
    calc
      4 * (n : ℝ) * (Real.sqrt 2 * Real.sqrt (n : ℝ))
          = 4 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ 4 * 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
            rw [h32]; gcongr
      _ = 16 * (n : ℝ) ^ (3 / 2 : ℝ) / 2 := by ring
      _ ≤ (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) / 2 := by gcongr
      _ = ((n : ℝ) ^ (9 / 10 : ℝ)) ^ 2 / 2 := by rw [h95, hsplit, mul_comm]
      _ ≤ Real.exp ((n : ℝ) ^ (9 / 10 : ℝ)) := hquad
  have hfirst : 4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) ≤
      Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := by
    calc
      4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ)))
          ≤ Real.exp ((n : ℝ) ^ (9 / 10 : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) := by gcongr
      _ = Real.exp ((n : ℝ) ^ (9 / 10 : ℝ) - (n : ℝ) ^ (19 / 20 : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hfirst, ?_⟩
  have h1 : 4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) ≤
      Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have h2 : Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) / (n : ℝ) ≤ 1 / 2 := by
    have hexp1 : Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hn_pos.le (9 / 10 : ℝ)])
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
    calc
      Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) / (n : ℝ) ≤ 1 / (n : ℝ) := by gcongr
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  exact le_trans h1 h2

/-- Absolute constant for Lemma 3.4 (`lem:dyadic_weight_eps`). -/
noncomputable def dyadicWeightEpsConst : ℝ :=
  max 101 (Real.exp (((2 ^ 40 : ℕ) : ℝ) ^ (9 / 10 : ℝ)))

theorem dyadicWeightEpsConst_ge : 101 ≤ dyadicWeightEpsConst := le_max_left _ _

/-- Lemma 3.4 (`lem:dyadic_weight_eps`): if `f` is `d`-local (`d ≥ 1`) and `outputDist f` is
`ε`-close to a symmetric distribution `D`, then
`Pr[binRepErr (|f(x)| / n) d ≥ n^(-1/(800 d))] ≤ dyadicWeightEpsConst * (ε + exp (-n^0.9))`. -/
theorem dyadic_weight_eps {m n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {f : BitString m → BitString n} (hf : IsLocal d f)
    {D : PMF (BitString n)} (hD : IsSymmetric D) {ε : ℝ} (hε : dist (outputDist f) D ≤ ε) :
    ((outputDist f).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d}).toReal ≤
      dyadicWeightEpsConst * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by
  classical
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  by_cases hn_big : 2 ^ 40 ≤ n
  · have ⟨hdec1, hdec2⟩ := exp_decay_threshold hn_big
    let thresh : ℝ := ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹
    let E_bad : Set (BitString n) := {y | thresh ≤ binRepErr ((weight y : ℝ) / (n : ℝ)) d}
    by_cases hDsmall : (D.toOuterMeasure E_bad).toReal ≤
        100 * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))))
    · have hdiff := toOuterMeasure_sub_le_dist (outputDist f) D E_bad
      have hC : 101 ≤ dyadicWeightEpsConst := dyadicWeightEpsConst_ge
      have hpos : 0 ≤ ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := by positivity
      nlinarith [Real.exp_pos (-((n : ℝ) ^ (9 / 10 : ℝ)))]
    · -- Contradiction: build a distinguishing event `E = ⋃_{bad k} E_k` between `D` and `f(U^m)`.
      push Not at hDsmall
      exfalso
      let badK : Finset (Fin (n + 1)) :=
        Finset.univ.filter (fun k : Fin (n + 1) => thresh ≤ binRepErr ((k : ℝ) / (n : ℝ)) d)
      have hthresh_pos : 0 < thresh := by
        simp only [thresh]; positivity
      have hbad_interior : ∀ k ∈ badK, 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ n := by
        intro k hk
        have herr : thresh ≤ binRepErr ((k : ℝ) / (n : ℝ)) d := (Finset.mem_filter.mp hk).2
        have hk0 : (k : ℕ) ≠ 0 := by
          intro h0
          have hzero : binRepErr ((k : ℝ) / (n : ℝ)) d ≤ 0 := by
            have := binRepErr_le ((k : ℝ) / (n : ℝ)) d ⟨0, Nat.succ_pos _⟩
            simpa [h0] using this
          linarith
        have hkn : (k : ℕ) ≠ n := by
          intro hEq
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          have hone : binRepErr ((k : ℝ) / (n : ℝ)) d ≤ 0 := by
            have := binRepErr_le ((k : ℝ) / (n : ℝ)) d ⟨2 ^ d, Nat.lt_succ_self _⟩
            have hdiv : ((2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ d = 1 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
            simpa [hEq, div_self hn_ne, hdiv] using this
          linarith
        have hle : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
        omega
      -- For each `k ∈ badK`, `locality_single_non_dyadic` gives a separating event `E_k`.
      have hsep : ∀ k ∈ badK, ∃ Ek : Set (BitString n),
          ((outputDist f).toOuterMeasure Ek).toReal ≤
            4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) ∧
          1 - 4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) ≤
            ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure Ek).toReal := by
        intro k hk
        obtain ⟨hk1, hkn⟩ := hbad_interior k hk
        have herr : thresh ≤ binRepErr ((k : ℝ) / (n : ℝ)) d := (Finset.mem_filter.mp hk).2
        have hloc := locality_single_non_dyadic hd hk1 hkn hf hthresh_pos herr
        have hpow : (n : ℝ) * thresh ^ (40 * d) = (n : ℝ) ^ (19 / 20 : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          simp only [thresh, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          have hexp : 1 / (800 * (d : ℝ)) * ((40 * d : ℕ) : ℝ) = 1 / 20 := by
            push_cast
            have hd_ne : (d : ℝ) ≠ 0 := by positivity
            field_simp
            ring
          rw [hexp, ← Real.rpow_neg hn_pos.le,
            show (n : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) by rw [Real.rpow_one],
            ← Real.rpow_add hn_pos]
          norm_num
        rw [neg_mul, hpow] at hloc
        obtain ⟨_, Ek, hEk⟩ := tvdist_eq_max_event
          (sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)) (outputDist f)
        rw [dist_comm] at hloc
        have h1 : ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure Ek).toReal ≤
          1 := by
          rw [toOuterMeasure_apply_toReal]
          have hsum1 : ∑ y : BitString n,
              (sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt) y).toReal = 1 := by
            have h := _root_.PMF.tsum_coe (sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt))
            rw [tsum_fintype] at h
            have h' := congrArg ENNReal.toReal h
            rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _),
              ENNReal.toReal_one] at h'
          calc
            _ ≤ ∑ y : BitString n, (sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt) y).toReal :=
              Finset.sum_le_sum (fun _ _ => by
                split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
            _ = 1 := hsum1
        have h0 : 0 ≤ ((outputDist f).toOuterMeasure Ek).toReal := ENNReal.toReal_nonneg
        exact ⟨Ek, by linarith, by linarith⟩
      choose Ek hEk_f hEk_D using hsep
      let E : Set (BitString n) := ⋃ (k : Fin (n + 1)) (hk : k ∈ badK), Ek k hk
      -- Upper bound under `outputDist f`: union bound over `≤ n` bad weights.
      have hE_f : ((outputDist f).toOuterMeasure E).toReal ≤
          Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := by
        have hsub : (outputDist f).toOuterMeasure E ≤
            ∑ k ∈ badK.attach, (outputDist f).toOuterMeasure (Ek k.1 k.2) := by
          have h1 : E = ⋃ k ∈ badK.attach, Ek k.1 k.2 := by
            ext x; simp [E]
          rw [h1]
          exact MeasureTheory.measure_biUnion_finset_le _ _
        have hreal := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr (fun k _ => toOuterMeasure_ne_top _ _)) hsub
        rw [ENNReal.toReal_sum (fun k _ => toOuterMeasure_ne_top _ _)] at hreal
        have hcard_bad : (badK.card : ℝ) ≤ (n : ℝ) := by
          have hnot0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ badK := fun h => by
            have := (hbad_interior _ h).1; simp at this
          have hsub' : badK ⊆ Finset.univ.erase ⟨0, Nat.succ_pos n⟩ :=
            fun k hk => Finset.mem_erase.mpr ⟨fun hEq => hnot0 (hEq ▸ hk), Finset.mem_univ _⟩
          have hle := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at hle
          exact_mod_cast (show badK.card ≤ n by omega)
        calc
          ((outputDist f).toOuterMeasure E).toReal
              ≤ ∑ k ∈ badK.attach, ((outputDist f).toOuterMeasure (Ek k.1 k.2)).toReal := hreal
          _ ≤ ∑ _k ∈ badK.attach,
                4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) :=
                Finset.sum_le_sum (fun k _ => hEk_f k.1 k.2)
          _ = (badK.card : ℝ) *
                (4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ)))) := by
                rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (4 * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ)))) := by
                gcongr
          _ = 4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ (19 / 20 : ℝ))) := by
                ring
          _ ≤ Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := hdec1
      -- Lower bound under `D`: decompose `D` into slices `sliceUniform n k`.
      have hbad_mass : (D.toOuterMeasure E_bad).toReal =
          ∑ k ∈ badK, (weightDist D k).toReal := by
        rw [toOuterMeasure_apply_toReal, ← Finset.sum_fiberwise_of_maps_to (g := weightFin)
          (fun _ _ => Finset.mem_univ _), Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hwd : (weightDist D k).toReal =
            ∑ y ∈ Finset.univ.filter (fun y : BitString n => weightFin y = k), (D y).toReal := by
          rw [weightDist_apply,
            ENNReal.toReal_sum (fun y _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
            Finset.sum_filter]
          congr 1; ext y
          by_cases h : weightFin y = k <;> simp [h, Ne.symm]
        by_cases hk : thresh ≤ binRepErr ((k : ℝ) / (n : ℝ)) d
        · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), hwd]
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hwy : weight y = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hy).2
          simp [E_bad, hwy, hk]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
          refine Finset.sum_eq_zero (fun y hy => ?_)
          have hwy : weight y = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hy).2
          simp [E_bad, hwy, hk]
      have hE_D : 50 * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤
          (D.toOuterMeasure E).toReal := by
        have hD_decomp : (D.toOuterMeasure E).toReal =
            ∑ k : Fin (n + 1), (weightDist D k).toReal *
              ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure E).toReal := by
          conv_lhs => rw [eq_weightDist_bind_sliceUniform_of_isSymmetric hD]
          rw [toOuterMeasure_apply_toReal]
          have h1 : ∀ y : BitString n,
              (if y ∈ E then
                (((weightDist D).bind (fun k =>
                  sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt))) y).toReal
               else 0) =
              ∑ k : Fin (n + 1), (weightDist D k).toReal *
                (if y ∈ E then
                  (sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt) y).toReal else 0) := by
            intro y
            by_cases hy : y ∈ E
            · simp only [hy, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype]
              rw [ENNReal.toReal_sum (fun k _ =>
                ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _))]
              congr 1; ext k; exact ENNReal.toReal_mul
            · simp [hy]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.mul_sum, ← toOuterMeasure_apply_toReal]
        rw [hD_decomp]
        calc
          50 * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))))
              ≤ (1 / 2 : ℝ) * ∑ k ∈ badK, (weightDist D k).toReal := by linarith
          _ = ∑ k ∈ badK, (weightDist D k).toReal * (1 / 2 : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          _ ≤ ∑ k ∈ badK, (weightDist D k).toReal *
                ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure E).toReal := by
                refine Finset.sum_le_sum (fun k hk => ?_)
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hmono : Ek k hk ⊆ E := fun x hx =>
                  Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩
                have hle := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                  ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure.mono hmono)
                change ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure
                  (Ek k hk)).toReal ≤ _ at hle
                linarith [hEk_D k hk]
          _ ≤ ∑ k : Fin (n + 1), (weightDist D k).toReal *
                ((sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)).toOuterMeasure E).toReal :=
                Finset.sum_le_univ_sum_of_nonneg (fun k =>
                  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have hdiff := toOuterMeasure_sub_le_dist D (outputDist f) E
      rw [dist_comm] at hdiff
      linarith [Real.exp_pos (-((n : ℝ) ^ (9 / 10 : ℝ)))]
  · -- Small `n < 2^40`: `exp (-n^0.9) ≥ exp (-(2^40)^0.9)`, so `dyadicWeightEpsConst * RHS ≥ 1`.
    push Not at hn_big
    have hle1 : ((outputDist f).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d}).toReal ≤ 1 := by
      rw [toOuterMeasure_apply_toReal]
      have hsum1 : ∑ y : BitString n, (outputDist f y).toReal = 1 := by
        have h := _root_.PMF.tsum_coe (outputDist f)
        rw [tsum_fintype] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
      calc
        _ ≤ ∑ y : BitString n, (outputDist f y).toReal :=
          Finset.sum_le_sum (fun _ _ => by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
        _ = 1 := hsum1
    have hpow_le : (n : ℝ) ^ (9 / 10 : ℝ) ≤ ((2 ^ 40 : ℕ) : ℝ) ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_big.le) (by norm_num)
    have hC0 : 0 ≤ dyadicWeightEpsConst := by linarith [dyadicWeightEpsConst_ge]
    have h1 : 1 ≤ dyadicWeightEpsConst * Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := by
      have hC : Real.exp (((2 ^ 40 : ℕ) : ℝ) ^ (9 / 10 : ℝ)) ≤ dyadicWeightEpsConst :=
        le_max_right _ _
      calc
        1 = Real.exp (((2 ^ 40 : ℕ) : ℝ) ^ (9 / 10 : ℝ)) *
              Real.exp (-(((2 ^ 40 : ℕ) : ℝ) ^ (9 / 10 : ℝ))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ dyadicWeightEpsConst * Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) := by
              gcongr
    nlinarith

/-! ### High-degree inputs, variance bound, and Lemma 3.5 (`lem:dyadic_weight_after_cond`) -/

/-- The set of input coordinates affecting at least `n / A` output bits. -/
noncomputable def highDegInputs {m n : ℕ} (f : BitString m → BitString n) (A : ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => (n : ℝ) / A ≤ ((depOutputs f j).card : ℝ))

theorem mem_highDegInputs_iff {m n : ℕ} (f : BitString m → BitString n) (A : ℝ) (j : Fin m) :
    j ∈ highDegInputs f A ↔ (n : ℝ) / A ≤ ((depOutputs f j).card : ℝ) := by
  simp [highDegInputs]

theorem card_highDegInputs_le {m n d : ℕ} (hn : 1 ≤ n) {f : BitString m → BitString n}
    (hf : IsLocal d f) {A : ℝ} (hA : 0 < A) :
    ((highDegInputs f A).card : ℝ) ≤ (d : ℝ) * A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : ((highDegInputs f A).card : ℝ) * ((n : ℝ) / A) ≤ (d : ℝ) * (n : ℝ) := by
    calc
      ((highDegInputs f A).card : ℝ) * ((n : ℝ) / A)
          = ∑ _j ∈ highDegInputs f A, ((n : ℝ) / A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ highDegInputs f A, ((depOutputs f j).card : ℝ) :=
            Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j : Fin m, ((depOutputs f j).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      _ ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast sum_card_depOutputs_le hf
  have h2 : ((highDegInputs f A).card : ℝ) * (n : ℝ) ≤ (d : ℝ) * A * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1 hA.le
    have hlhs : ((highDegInputs f A).card : ℝ) * ((n : ℝ) / A) * A =
        ((highDegInputs f A).card : ℝ) * (n : ℝ) := by field_simp
    linarith
  exact le_of_mul_le_mul_right h2 hn_pos

/-- Variance bound for the Hamming weight of a `d`-local function whose input degrees are at most
`n / A`: `E[(|g(x)| - E[|g|])^2] ≤ d * n^2 / A`. -/
theorem weight_variance_le {m n d : ℕ} {g : BitString m → BitString n} (hg : IsLocal d g)
    {A : ℝ} (hA : 0 < A) (hdeg : ∀ j : Fin m, ((depOutputs g j).card : ℝ) ≤ (n : ℝ) / A) :
    𝔼 x : BitString m,
        ((weight (g x) : ℝ) - 𝔼 y : BitString m, (weight (g y) : ℝ)) ^ 2 ≤
      (d : ℝ) * (n : ℝ) ^ 2 / A := by
  classical
  let ind : Fin n → BitString m → ℝ := fun i x => if g x i then 1 else 0
  let μ : Fin n → ℝ := fun i => 𝔼 x : BitString m, ind i x
  let c : Fin n → BitString m → ℝ := fun i x => ind i x - μ i
  have hweight_eq : ∀ x : BitString m, (weight (g x) : ℝ) = ∑ i : Fin n, ind i x := by
    intro x
    rw [weight_eq_sum_toNat]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => by cases h : g x i <;> simp [ind, h])
  have hmean_eq : (𝔼 y : BitString m, (weight (g y) : ℝ)) = ∑ i : Fin n, μ i := by
    simp_rw [hweight_eq]
    rw [Finset.expect_sum_comm]
  have hdiff_eq : ∀ x : BitString m,
      ((weight (g x) : ℝ) - 𝔼 y : BitString m, (weight (g y) : ℝ)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, c i x * c j x := by
    intro x
    have h1 : (weight (g x) : ℝ) - 𝔼 y : BitString m, (weight (g y) : ℝ) = ∑ i : Fin n, c i x := by
      rw [hweight_eq, hmean_eq, ← Finset.sum_sub_distrib]
    rw [h1, sq, Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]
  simp_rw [hdiff_eq]
  rw [Finset.expect_sum_comm]
  have hcov_zero : ∀ i j : Fin n, Disjoint (depInputs g i) (depInputs g j) →
      (𝔼 x : BitString m, c i x * c j x) = 0 := by
    intro i j hdisj
    -- Express `𝔼 (c i * c j)` via `marginal (outputDist g) {i, j}` which is a product distribution.
    by_cases hij : i = j
    · subst hij
      have hempty : depInputs g i = ∅ := disjoint_self.mp hdisj
      have hconst : ∀ x : BitString m, g x i = g (fun _ => false) i := fun x =>
        eq_of_eq_on_depInputs g (fun k hk => by
          rw [hempty] at hk; exact absurd hk (Finset.notMem_empty _))
      have hμ : μ i = ind i (fun _ => false) := by
        simp [μ, ind, hconst]
      have hc0 : ∀ x, c i x = 0 := fun x => by simp [c, ind, hconst, hμ]
      simp [hc0]
    · have hprod : IsProductDist (marginal (outputDist g) {i, j}) := by
        refine marginal_outputDist_isProduct_of_pairwise_disjoint g {i, j} ?_
        intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl huv
      let b_i : Bool → ℝ := fun b => (if b then 1 else 0) - μ i
      let b_j : Bool → ℝ := fun b => (if b then 1 else 0) - μ j
      have hpush : ∀ (F : ({i, j} : Finset (Fin n)) → Bool → ℝ),
          ∀ (G : (({i, j} : Finset (Fin n)) → Bool) → ℝ),
          𝔼 x : BitString m, G (({i, j} : Finset (Fin n)).restrict (g x)) =
          ∑ y : ({i, j} : Finset (Fin n)) → Bool,
            (marginal (outputDist g) {i, j} y).toReal * G y := by
        intro _ G
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun x : BitString m => ({i, j} : Finset (Fin n)).restrict (g x))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hm : (marginal (outputDist g) {i, j} y).toReal =
            ∑ x ∈ Finset.univ.filter (fun x : BitString m =>
              ({i, j} : Finset (Fin n)).restrict (g x) = y),
              (Fintype.card (BitString m) : ℝ)⁻¹ := by
          rw [marginal_outputDist, _root_.PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp), Finset.sum_filter]
          congr 1; ext x
          by_cases h : ({i, j} : Finset (Fin n)).restrict (g x) = y
          · simp [h, uniformOfFintype_apply, ENNReal.toReal_inv]
          · simp [h, Ne.symm h]
        rw [hm, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [(Finset.mem_filter.mp hx).2]
      have h1 : (𝔼 x : BitString m, c i x * c j x) =
          ∑ y : ({i, j} : Finset (Fin n)) → Bool,
            (marginal (outputDist g) {i, j} y).toReal *
              (b_i (y ⟨i, Finset.mem_insert_self _ _⟩) *
               b_j (y ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)) :=
        hpush (fun _ _ => 0) (fun y => b_i (y ⟨i, Finset.mem_insert_self _ _⟩) *
          b_j (y ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
      rw [h1, hprod]
      have hfactor : ∀ y : ({i, j} : Finset (Fin n)) → Bool,
          (pi (fun k : ({i, j} : Finset (Fin n)) =>
              coordMarginal (marginal (outputDist g) {i, j}) k) y).toReal *
            (b_i (y ⟨i, Finset.mem_insert_self _ _⟩) *
             b_j (y ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)) =
          ∏ k : ({i, j} : Finset (Fin n)),
            (coordMarginal (marginal (outputDist g) {i, j}) k (y k)).toReal *
              (if k = ⟨i, Finset.mem_insert_self _ _⟩ then b_i (y k) else b_j (y k)) := by
        intro y
        rw [pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        congr 1
        have hpair : (Finset.univ : Finset ({i, j} : Finset (Fin n))) =
            {⟨i, Finset.mem_insert_self _ _⟩,
             ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} := by
          ext ⟨k, hk⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
            true_iff]
          exact Finset.mem_insert.mp hk |>.imp id Finset.mem_singleton.mp
        have hne : (⟨i, Finset.mem_insert_self _ _⟩ : ({i, j} : Finset (Fin n))) ≠
            ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
          fun h => hij (congrArg Subtype.val h)
        rw [hpair, Finset.prod_pair hne]
        simp [Ne.symm hne]
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun (k : ({i, j} : Finset (Fin n))) (b : Bool) =>
        (coordMarginal (marginal (outputDist g) {i, j}) k b).toReal *
          if k = ⟨i, Finset.mem_insert_self _ _⟩ then b_i b else b_j b)]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, Finset.mem_insert_self _ _⟩ :
        ({i, j} : Finset (Fin n)))) ?_
      simp only [↓reduceIte]
      have hcm : ∀ b : Bool,
          (coordMarginal (marginal (outputDist g) {i, j}) ⟨i,
            Finset.mem_insert_self _ _⟩ b).toReal =
          ∑ x ∈ Finset.univ.filter (fun x : BitString m => g x i = b),
            (Fintype.card (BitString m) : ℝ)⁻¹ := by
        intro b
        rw [coordMarginal_marginal, coordMarginal_outputDist,
          _root_.PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp), Finset.sum_filter]
        congr 1; ext x
        by_cases h : g x i = b
        · simp [h, uniformOfFintype_apply, ENNReal.toReal_inv]
        · simp [h, Ne.symm h]
      have hmean0 : ∑ b : Bool,
          (coordMarginal (marginal (outputDist g) {i, j})
            ⟨i, Finset.mem_insert_self _ _⟩ b).toReal * b_i b = 0 := by
        have hsum_b : ∑ b : Bool,
            (coordMarginal (marginal (outputDist g) {i, j})
              ⟨i, Finset.mem_insert_self _ _⟩ b).toReal * b_i b =
            𝔼 x : BitString m, c i x := by
          rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Finset.mul_sum,
            ← Finset.sum_fiberwise_of_maps_to (g := fun x : BitString m => g x i)
              (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hcm b, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hgx : g x i = b := (Finset.mem_filter.mp hx).2
          simp [b_i, c, ind, hgx]
        rw [hsum_b]
        simp [c, μ, Finset.expect_sub_distrib, Finset.expect_const]
      exact hmean0
  have hcov_le : ∀ i j : Fin n, 𝔼 x : BitString m, c i x * c j x ≤ 1 := by
    intro i j
    have hμ01 : ∀ k : Fin n, 0 ≤ μ k ∧ μ k ≤ 1 := fun k =>
      ⟨Finset.expect_nonneg (fun x _ => by simp only [ind]; split_ifs <;> norm_num),
       by
         calc
           μ k ≤ 𝔼 _x : BitString m, (1 : ℝ) :=
             Finset.expect_le_expect (fun x _ => by simp only [ind]; split_ifs <;> norm_num)
           _ = 1 := by simp⟩
    have hc_abs : ∀ k x, |c k x| ≤ 1 := fun k x => by
      obtain ⟨h0, h1⟩ := hμ01 k
      simp only [c, ind]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc
      𝔼 x : BitString m, c i x * c j x ≤ 𝔼 _x : BitString m, (1 : ℝ) := by
        refine Finset.expect_le_expect (fun x _ => ?_)
        calc
          c i x * c j x ≤ |c i x * c j x| := le_abs_self _
          _ = |c i x| * |c j x| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (hc_abs i x) (hc_abs j x) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      _ = 1 := by simp
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, 𝔼 x : BitString m, c i x * c j x) ≤ (d : ℝ) * (n : ℝ) / A := by
    intro i
    let N_i : Finset (Fin n) := (depInputs g i).biUnion (depOutputs g)
    have hsum_le : (∑ j : Fin n, 𝔼 x : BitString m, c i x * c j x) ≤ (N_i.card : ℝ) := by
      calc
        ∑ j : Fin n, 𝔼 x : BitString m, c i x * c j x
            = ∑ j ∈ N_i, 𝔼 x : BitString m, c i x * c j x := by
                symm
                refine Finset.sum_subset (Finset.subset_univ N_i) (fun j _ hj => ?_)
                refine hcov_zero i j ?_
                rw [Finset.disjoint_left]
                intro e hei hej
                exact hj (Finset.mem_biUnion.mpr ⟨e, hei,
                  (mem_depInputs_iff_mem_depOutputs g j e).mp hej⟩)
        _ ≤ ∑ _j ∈ N_i, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hcov_le i j)
        _ = (N_i.card : ℝ) := by simp
    refine le_trans hsum_le ?_
    have hcard : (N_i.card : ℝ) ≤ ∑ e ∈ depInputs g i, ((depOutputs g e).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc
      (N_i.card : ℝ) ≤ ∑ e ∈ depInputs g i, ((depOutputs g e).card : ℝ) := hcard
      _ ≤ ∑ _e ∈ depInputs g i, ((n : ℝ) / A) := Finset.sum_le_sum (fun e _ => hdeg e)
      _ = ((depInputs g i).card : ℝ) * ((n : ℝ) / A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((n : ℝ) / A) := by
            gcongr; exact_mod_cast hg i
      _ = (d : ℝ) * (n : ℝ) / A := by ring
  calc
    ∑ i : Fin n, 𝔼 x : BitString m, ∑ j : Fin n, c i x * c j x
        = ∑ i : Fin n, ∑ j : Fin n, 𝔼 x : BitString m, c i x * c j x := by
            congr 1; ext i; exact Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _i : Fin n, ((d : ℝ) * (n : ℝ) / A) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = (n : ℝ) * ((d : ℝ) * (n : ℝ) / A) := by simp
    _ = (d : ℝ) * (n : ℝ) ^ 2 / A := by ring

/-- Chebyshev tail for `weight (g x) / n` around its mean `p`
(Equation `eq:lem:dyadic_weight_after_cond_2`). -/
theorem weight_mean_dev_le_quarter {m n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {g : BitString m → BitString n} (hg : IsLocal d g)
    {A : ℝ} (hA : (2 : ℝ) ^ (100 * d) ≤ A)
    (hdeg : ∀ j : Fin m, ((depOutputs g j).card : ℝ) ≤ (n : ℝ) / A) :
    ((uniformOfFintype (BitString m)).toOuterMeasure
        {x | (1 / (2 : ℝ) ^ (30 * d)) <
          |(weight (g x) : ℝ) / (n : ℝ) -
            (𝔼 y : BitString m, (weight (g y) : ℝ)) / (n : ℝ)|}).toReal ≤ 1 / 4 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
  let μ : ℝ := 𝔼 y : BitString m, (weight (g y) : ℝ)
  have hvar := weight_variance_le hg hA_pos hdeg
  have hmarkov : ((uniformOfFintype (BitString m)).toOuterMeasure
      {x | (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|}).toReal *
      ((n : ℝ) / (2 : ℝ) ^ (30 * d)) ^ 2 ≤
      𝔼 x : BitString m, ((weight (g x) : ℝ) - μ) ^ 2 := by
    rw [toOuterMeasure_uniformOfFintype_toReal, Finset.expect_eq_sum_div_card, Finset.card_univ,
      Finset.card_filter]
    push_cast
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum (fun x _ => ?_)
    by_cases h : x ∈ ({x | (1 / (2 : ℝ) ^ (30 * d)) <
        |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|} : Set (BitString m))
    · simp only [h, ↓reduceIte, one_mul]
      have hgt : (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)| := h
      have hscaled : (n : ℝ) / (2 : ℝ) ^ (30 * d) < |(weight (g x) : ℝ) - μ| := by
        have hsub : |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)| =
            |(weight (g x) : ℝ) - μ| / (n : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hn_pos]
        rw [hsub, lt_div_iff₀ hn_pos, one_div_mul_eq_div] at hgt
        exact hgt
      have hsq := pow_le_pow_left₀ (by positivity) hscaled.le 2
      simpa [sq_abs] using hsq
    · simp only [h, ↓reduceIte, zero_mul]
      exact sq_nonneg _
  have hstep : ((uniformOfFintype (BitString m)).toOuterMeasure
      {x | (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|}).toReal ≤
      (d : ℝ) / (2 : ℝ) ^ (40 * d) := by
    have hden_pos : (0 : ℝ) < ((n : ℝ) / (2 : ℝ) ^ (30 * d)) ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((uniformOfFintype (BitString m)).toOuterMeasure
        {x | (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|}).toReal *
        ((n : ℝ) / (2 : ℝ) ^ (30 * d)) ^ 2 ≤ (d : ℝ) * (n : ℝ) ^ 2 / (2 : ℝ) ^ (100 * d) := by
      refine le_trans (le_trans hmarkov hvar) ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hA
    have hpow : ((2 : ℝ) ^ (30 * d)) ^ 2 * (2 : ℝ) ^ (40 * d) = (2 : ℝ) ^ (100 * d) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : ((uniformOfFintype (BitString m)).toOuterMeasure
        {x | (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|}).toReal *
        (2 : ℝ) ^ (40 * d) * (n : ℝ) ^ 2 ≤ (d : ℝ) * (n : ℝ) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (100 * d))
      rw [div_mul_cancel₀ _ (by positivity), div_pow] at h3
      have hrew : ((uniformOfFintype (BitString m)).toOuterMeasure
            {x | (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|}).toReal *
            ((n : ℝ) ^ 2 / ((2 : ℝ) ^ (30 * d)) ^ 2) * (2 : ℝ) ^ (100 * d) =
          ((uniformOfFintype (BitString m)).toOuterMeasure
            {x | (1 / (2 : ℝ) ^ (30 * d)) < |(weight (g x) : ℝ) / (n : ℝ) - μ / (n : ℝ)|}).toReal *
            (2 : ℝ) ^ (40 * d) * (n : ℝ) ^ 2 := by
        rw [← hpow]; field_simp
      linarith
    exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hn_pos)
  refine le_trans hstep ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h4d : 4 * d ≤ 2 ^ (40 * d) := by
    have h1 : 4 * d ≤ 2 ^ (d + 2) := by
      have := Nat.lt_two_pow_self (n := d)
      have : 4 * d ≤ 4 * 2 ^ d := Nat.mul_le_mul_left 4 this.le
      simpa [pow_add, mul_comm] using this
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4dr : (4 : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (40 * d) := by exact_mod_cast h4d
  linarith


end

end Papers.arxiv_2511_14127
