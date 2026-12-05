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
public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.BiasedKolmogorov
import Papers.arxiv_2511_14127.KolmogorovHelper
import Papers.arxiv_2511_14127.ParityRandomization
import Papers.arxiv_2511_14127.ParityRandomizationHelper
import Papers.arxiv_2511_14127.Prelim

/-!
# Kolmogorov Distance Bounds for `k`-Wise Biased Local Functions (Section 3.2)

This module formalizes Proposition 3.7 (`prop:kol_dist`, `char.tex:452-584`) unconditionally under
standard Lean axioms:

- `prop_kol_dist_general_single` and `prop_kol_dist_general`: for any `γ ∈ (0, 1)`, `k ≥ 2`, and
  mixture of distributions whose `k`-tuples outside `T_i` (`|T_i| ≤ M_T`) match `U_γ^k`, the
  Hamming-weight Kolmogorov distance to `Bin(n, γ)` is at most
  `4 M_T / √(γ(1 - γ) n) + 10^7 log₂ k / (√k √(min γ (1 - γ)))`.
- `prop_kol_dist_half_single` and `prop_kol_dist_half`: for `γ = 1 / 2` and `d`-local functions
  with max input degree `≤ n / A`, the parity-conditioned Kolmogorov distance (even and odd
  Hamming weights) is bounded via `parity_randomization_theorem` and 2-wise Chebyshev by
  `O((log₂(2 / δ))^((27 max d 1)^d) / √(A δ) + log₂ k / √k + δ)` plus the `O(1 / √n)` term.
- `prop_kol_dist_half_single_kwise` and `prop_kol_dist_half_kwise`: when
  `k ≥ 2 (⌈log₂(2 / δ)⌉ + 2)`, upgrading the `|f(U^m)[S]|` tail from 2-wise Chebyshev to the
  `k`-wise moment bound (`kWise_moment_tail_bound`) removes the `1 / √δ` loss, giving
  `O((log₂(2 / δ))^((27 max d 1)^d + 1) / √A + log₂ k / √k + δ)` plus the `O(1 / √n)` term.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Finset

namespace Papers.arxiv_2511_14127

public section

/-! ### Part 1 of Proposition 3.7: General dyadic/arbitrary bias `γ ∈ (0, 1)` -/

/-- Proposition 3.7 (`prop:kol_dist`, general `γ ∈ (0, 1)`, single distribution):
if `D` on `BitString n` (`n ≥ 1`) is `k`-wise `γ`-biased (`k ≥ 2`) outside `T`, then for all `t`,
`|Pr_D[|x| ≥ t] - Pr[Bin(n, γ) ≥ t]| ≤
  4 |T| / √(γ(1 - γ)n) + 10^7 log₂ k / (√k √(min γ (1 - γ)))`. -/
theorem prop_kol_dist_general_single {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (D : PMF (BitString n)) (T : Finset (Fin n)) (hD : IsKWiseBiased D T k γ h0.le h1.le)
    (t : ℝ) :
    |(D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      ((biasedProduct n γ h0.le h1.le).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal| ≤
      4 * (T.card : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) +
      10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
  classical
  let e : Fin (Tᶜ).card ≃ ↥(Tᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe Tᶜ)).symm
  let D' : PMF (BitString Tᶜ.card) := D.map (projSubset e)
  have hD' : IsKWiseBiased D' ∅ k γ h0.le h1.le :=
    isKWiseBiased_map_projSubset h0.le h1.le hD disjoint_compl_left e
  let U := biasedProduct n γ h0.le h1.le
  let U' := biasedProduct Tᶜ.card γ h0.le h1.le
  have hU' : U.map (projSubset e) = U' := biasedProduct_map_projSubset h0.le h1.le e
  have hpush_D : ∀ s : ℝ, (D'.toOuterMeasure {y | s ≤ (weight y : ℝ)}).toReal =
      (D.toOuterMeasure {x | s ≤ (subWeight Tᶜ x : ℝ)}).toReal := fun s => by
    rw [show D' = D.map (projSubset e) from rfl, _root_.PMF.toOuterMeasure_map_apply]
    congr 2; ext x; simp [weight_projSubset]
  have hpush_U : ∀ s : ℝ, (U'.toOuterMeasure {y | s ≤ (weight y : ℝ)}).toReal =
      (U.toOuterMeasure {x | s ≤ (subWeight Tᶜ x : ℝ)}).toReal := fun s => by
    rw [← hU', _root_.PMF.toOuterMeasure_map_apply]
    congr 2; ext x; simp [weight_projSubset]
  set K_err : ℝ := 10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)))
  -- Lower bound: `Pr_D[|x| ≥ t] ≥ Pr_D[|x[Tᶜ]| ≥ t] ≥ Pr_U[|x[Tᶜ]| ≥ t] - K_err ≥ Pr_U[|x| ≥ t +
  -- |T|] - K_err`.
  have hlower : (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      (4 * (T.card : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) + K_err) ≤
      (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := by
    have h1' : (D.toOuterMeasure {x | t ≤ (subWeight Tᶜ x : ℝ)}).toReal ≤
        (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := by
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (D.toOuterMeasure.mono fun x hx => ?_)
      have hw : subWeight Tᶜ x ≤ weight x := by
        rw [weight_eq_subWeight_add_compl T x]; omega
      exact (show t ≤ (subWeight Tᶜ x : ℝ) from hx).trans (by exact_mod_cast hw)
    have h2' := (abs_le.mp (lem_biased_kol_dist hk h0 h1 D' hD' t)).1
    rw [hpush_D, hpush_U] at h2'
    have h3' : (U.toOuterMeasure {x | t + (T.card : ℝ) ≤ (weight x : ℝ)}).toReal ≤
        (U.toOuterMeasure {x | t ≤ (subWeight Tᶜ x : ℝ)}).toReal := by
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (U.toOuterMeasure.mono fun x hx => ?_)
      have hw : weight x ≤ subWeight Tᶜ x + T.card := by
        rw [weight_eq_subWeight_add_compl T x]
        have := subWeight_le_card T x; omega
      have hwr : (weight x : ℝ) ≤ (subWeight Tᶜ x : ℝ) + (T.card : ℝ) := by exact_mod_cast hw
      change t ≤ (subWeight Tᶜ x : ℝ)
      linarith [show t + (T.card : ℝ) ≤ (weight x : ℝ) from hx]
    have h4' := prob_ge_sub_prob_ge U (fun x => (weight x : ℝ)) (a := t) (b := t + (T.card : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) T.card])
    have h5' := biasedProduct_Ico_nat_le hn h0 h1 t T.card
    linarith
  -- Upper bound: `Pr_D[|x| ≥ t] ≤ Pr_D[|x[Tᶜ]| ≥ t - |T|] ≤ Pr_U[|x[Tᶜ]| ≥ t - |T|] + K_err ≤
  -- Pr_U[|x| ≥ t - |T|] + K_err`.
  have hupper : (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤
      4 * (T.card : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) + K_err := by
    have h1' : (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤
        (D.toOuterMeasure {x | t - (T.card : ℝ) ≤ (subWeight Tᶜ x : ℝ)}).toReal := by
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (D.toOuterMeasure.mono fun x hx => ?_)
      have hw : weight x ≤ subWeight Tᶜ x + T.card := by
        rw [weight_eq_subWeight_add_compl T x]
        have := subWeight_le_card T x; omega
      have hwr : (weight x : ℝ) ≤ (subWeight Tᶜ x : ℝ) + (T.card : ℝ) := by exact_mod_cast hw
      change t - (T.card : ℝ) ≤ (subWeight Tᶜ x : ℝ)
      linarith [show t ≤ (weight x : ℝ) from hx]
    have h2' := (abs_le.mp (lem_biased_kol_dist hk h0 h1 D' hD' (t - (T.card : ℝ)))).2
    rw [hpush_D, hpush_U] at h2'
    have h3' : (U.toOuterMeasure {x | t - (T.card : ℝ) ≤ (subWeight Tᶜ x : ℝ)}).toReal ≤
        (U.toOuterMeasure {x | t - (T.card : ℝ) ≤ (weight x : ℝ)}).toReal := by
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (U.toOuterMeasure.mono fun x hx => ?_)
      have hw : subWeight Tᶜ x ≤ weight x := by
        rw [weight_eq_subWeight_add_compl T x]; omega
      exact (show t - (T.card : ℝ) ≤ (subWeight Tᶜ x : ℝ) from hx).trans (by exact_mod_cast hw)
    have h4' := prob_ge_sub_prob_ge U (fun x => (weight x : ℝ)) (a := t - (T.card : ℝ)) (b := t)
      (by linarith [Nat.cast_nonneg (α := ℝ) T.card])
    have h5' := biasedProduct_Ico_nat_le hn h0 h1 (t - (T.card : ℝ)) T.card
    have hrew : t - (T.card : ℝ) + (T.card : ℝ) = t := by ring
    rw [hrew] at h5'
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩


/-- Proposition 3.7 (`prop:kol_dist`, general `γ ∈ (0, 1)`, finite mixture):
lifts `prop_kol_dist_general_single` to any finite mixture `w.bind D`. -/
theorem prop_kol_dist_general {ι : Type*} [Finite ι] {n k M_T : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (w : PMF ι) (D : ι → PMF (BitString n)) (T : ι → Finset (Fin n))
    (hT : ∀ i, (T i).card ≤ M_T) (hD : ∀ i, IsKWiseBiased (D i) (T i) k γ h0.le h1.le)
    (t : ℝ) :
    |((w.bind D).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      ((biasedProduct n γ h0.le h1.le).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal| ≤
      4 * (M_T : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) +
      10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
  let _ := Fintype.ofFinite ι
  let q : ℝ := ((biasedProduct n γ h0.le h1.le).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal
  have hdiff : ((w.bind D).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal - q =
      ∑ i : ι, (w i).toReal * (((D i).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal - q) := by
    rw [toOuterMeasure_bind_toReal]
    have hq : q = ∑ i : ι, (w i).toReal * q := by
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    conv_lhs => rw [hq]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc
    |∑ i : ι, (w i).toReal * (((D i).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal - q)|
        ≤ ∑ i : ι, |(w i).toReal * (((D i).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal - q)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, (w i).toReal * |((D i).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal - q| := by
          refine Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ i : ι, (w i).toReal *
          (4 * (M_T : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) +
            10000000 * Real.logb 2 (k : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)))) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (prop_kol_dist_general_single hn hk h0 h1 (D i) (T i) (hD i) t).trans ?_
          have hTi : ((T i).card : ℝ) ≤ (M_T : ℝ) := by exact_mod_cast hT i
          gcongr
    _ = 4 * (M_T : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) +
          10000000 * Real.logb 2 (k : ℝ) /
            (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
          rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]


/-! ### Part 2 of Proposition 3.7: Parity-sensitive Kolmogorov bound at `γ = 1 / 2` -/

/-- Core parity-sensitive Kolmogorov bound for a single `d`-local function `f` at `γ = 1 / 2`,
parameterized by an abstract deviation radius `Δ` whose tail on `S = T ∪ depOutputs(R)` is `≤ δ`.
Handles both `Even` (`parityBit = false`) and `Odd` (`parityBit = true`) uniformly. -/
private theorem kol_half_single_core {m n d k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {f : BitString m → BitString n} (_hf : IsLocal d f)
    (T : Finset (Fin n)) (hD : IsKWiseBiased (outputDist f) T k (1 / 2) (by norm_num) (by norm_num))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (R : Finset (Fin m))
    (hR_rand : ((Finset.univ.filter fun x : BitString m =>
        δ ≤ |(𝔼 z : BitString m,
            if ((weight (f (R.piecewise z x)) : ZMod 2) = 1) then (1 : ℝ) else 0) -
          (𝔼 y : BitString m,
            if ((weight (f y) : ZMod 2) = 1) then (1 : ℝ) else 0)|).card : ℝ) /
        (2 : ℝ) ^ m ≤ δ)
    (hS2 : 2 * (T ∪ R.biUnion (depOutputs f)).card ≤ n)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (htail : ((outputDist f).toOuterMeasure
        {y | Δ < |(subWeight (T ∪ R.biUnion (depOutputs f)) y : ℝ) -
          ((T ∪ R.biUnion (depOutputs f)).card : ℝ) / 2|}).toReal ≤ δ)
    (parityBit : Bool) (t : ℝ) :
    let S := T ∪ R.biUnion (depOutputs f)
    let P_par : Set (BitString n) := {y | (weight y % 2 == 1) = parityBit}
    let η_b : ℝ := ((outputDist f).toOuterMeasure P_par).toReal
    |((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
      η_b * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal| ≤
      12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ) +
      15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) + 3 * δ := by
  classical
  intro S P_par η_b
  -- Output bits outside `S` do not depend on inputs in `R`.
  have hS_indep : ∀ (x z : BitString m), subWeight Sᶜ (f (R.piecewise z x)) =
    subWeight Sᶜ (f x) := by
    intro x z
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∉ S := Finset.mem_compl.mp hi
    have hagree : ∀ j ∈ depInputs f i, R.piecewise z x j = x j := by
      intro j hj
      have hjR : j ∉ R := by
        intro hjR
        have hiOut : i ∈ depOutputs f j := (mem_depInputs_iff_mem_depOutputs f i j).mp hj
        have hiBi : i ∈ R.biUnion (depOutputs f) := Finset.mem_biUnion.mpr ⟨j, hjR, hiOut⟩
        exact hiS (Finset.mem_union_right T hiBi)
      simp [Finset.piecewise, hjR]
    rw [eq_of_eq_on_depInputs f hagree]
  -- Relate `P_par` to `weight (f x) : ZMod 2`.
  have hpar_iff : ∀ y : BitString n,
      (y ∈ P_par) ↔ ((weight y : ZMod 2) = if parityBit then 1 else 0) := fun y => by
    simp only [P_par, Set.mem_ofPred_eq]
    have hmod : weight y % 2 = 0 ∨ weight y % 2 = 1 := Nat.mod_two_eq_zero_or_one (weight y)
    have hz_eq : (weight y : ZMod 2) = ((weight y % 2 : ℕ) : ZMod 2) := by
      have hdiv := (Nat.div_add_mod (weight y) 2).symm
      conv_lhs => rw [hdiv]
      push_cast
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_mul, zero_add]
    rw [hz_eq]
    rcases hmod with h0 | h1
    · rw [h0]; cases parityBit <;> simp
    · rw [h1]; cases parityBit <;> simp
  -- Convert `outputDist f` probabilities to uniform expectations on `BitString m`.
  have hprob_eq_expect : ∀ E : Set (BitString n),
      ((outputDist f).toOuterMeasure E).toReal =
        𝔼 x : BitString m, if f x ∈ E then (1 : ℝ) else 0 := fun E => by
    rw [outputDist_toOuterMeasure, toOuterMeasure_apply_toReal,
      Fintype.expect_eq_sum_div_card, Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.mem_preimage, uniformOfFintype_apply, Cslib.BitString.card,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs <;> ring
  have hη_expect : η_b = 𝔼 x : BitString m, if f x ∈ P_par then (1 : ℝ) else 0 := by
    rw [show η_b = ((outputDist f).toOuterMeasure P_par).toReal from rfl, hprob_eq_expect P_par]
    refine expect_congr rfl fun x _ => ?_
    by_cases h : f x ∈ P_par <;> simp [h]
  have hη_ge0 : 0 ≤ η_b := ENNReal.toReal_nonneg
  have hη_le1 : η_b ≤ 1 := by
    rw [hη_expect]
    calc
      𝔼 x : BitString m, (if f x ∈ P_par then (1 : ℝ) else 0)
          ≤ 𝔼 _x : BitString m, (1 : ℝ) := expect_le_expect fun x _ => by split_ifs <;> norm_num
      _ = 1 := expect_const univ_nonempty 1
  -- For any `R`-invariant event `B : BitString m → Prop`, `Pr[B ∧ P_par]` is within `2 δ` of
  -- `η_b * Pr[B]`.
  have hR_decouple : ∀ (B : BitString m → Prop),
      (∀ x z : BitString m, B (R.piecewise z x) ↔ B x) →
      |(𝔼 x : BitString m, if B x ∧ f x ∈ P_par then (1 : ℝ) else 0) -
        η_b * (𝔼 x : BitString m, if B x then (1 : ℝ) else 0)| ≤ 2 * δ := by
    intro B hBinv
    -- Step 1: Involution `(x, z) ↦ (R.piecewise z x, R.piecewise x z)` proves re-randomization.
    let eR : BitString m × BitString m ≃ BitString m × BitString m :=
      { toFun := fun p => (R.piecewise p.2 p.1, R.piecewise p.1 p.2)
        invFun := fun p => (R.piecewise p.2 p.1, R.piecewise p.1 p.2)
        left_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ ?_ <;> (ext i; by_cases hi : i ∈ R <;> simp [Finset.piecewise, hi])
        right_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ ?_ <;> (ext i; by_cases hi : i ∈ R <;> simp [Finset.piecewise, hi]) }
    have hexpect_prod : ∀ g : BitString m × BitString m → ℝ,
        (𝔼 p : BitString m × BitString m, g p) =
          𝔼 x : BitString m, 𝔼 z : BitString m, g (x, z) := fun g => by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
        Fintype.expect_eq_sum_div_card]
      simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
    have hrerand : (𝔼 x : BitString m, if B x ∧ f x ∈ P_par then (1 : ℝ) else 0) =
        𝔼 x : BitString m, (if B x then (1 : ℝ) else 0) *
          (𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) := by
      have h1 : (𝔼 x : BitString m, if B x ∧ f x ∈ P_par then (1 : ℝ) else 0) =
          𝔼 p : BitString m × BitString m, if B p.1 ∧ f p.1 ∈ P_par then (1 : ℝ) else 0 := by
        rw [hexpect_prod]
        refine expect_congr rfl fun x _ => (expect_const univ_nonempty _).symm
      have h2 : (𝔼 p : BitString m × BitString m, if B p.1 ∧ f p.1 ∈ P_par then (1 : ℝ) else 0) =
          𝔼 p : BitString m × BitString m,
            if B (R.piecewise p.2 p.1) ∧ f (R.piecewise p.2 p.1) ∈ P_par then (1 : ℝ) else 0 :=
        (Fintype.expect_equiv eR _ _ fun _ => rfl).symm
      rw [h1, h2, hexpect_prod]
      refine expect_congr rfl fun x _ => ?_
      rw [mul_expect]
      refine expect_congr rfl fun z _ => ?_
      rw [hBinv x z]
      by_cases hBx : B x <;> by_cases hPx : f (R.piecewise z x) ∈ P_par <;> simp [hBx, hPx]
    -- Step 2: Compare `𝔼_z 1_{P_par(f(R.piecewise z x))}` with `η_b` via `hR_rand`.
    have hgap_eq : ∀ x : BitString m,
        |(𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b| =
        |(𝔼 z : BitString m,
            if ((weight (f (R.piecewise z x)) : ZMod 2) = 1) then (1 : ℝ) else 0) -
          (𝔼 y : BitString m,
            if ((weight (f y) : ZMod 2) = 1) then (1 : ℝ) else 0)| := by
      intro x
      cases parityBit
      · -- `parityBit = false`: `1_{z = 0} = 1 - 1_{z = 1}`.
        have hcomp : ∀ u : BitString m,
            (if f u ∈ P_par then (1 : ℝ) else 0) =
              1 - (if (weight (f u) : ZMod 2) = 1 then (1 : ℝ) else 0) := fun u => by
          simp only [hpar_iff, Bool.false_eq_true, ↓reduceIte]
          rcases zmod2_eq_zero_or_one (weight (f u) : ZMod 2) with h0 | h1
          · rw [h0]
            have h01 : (0 : ZMod 2) ≠ 1 := by decide
            simp [h01]
          · rw [h1]
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            simp [h10]
        rw [hη_expect]
        simp_rw [hcomp, expect_sub_distrib, expect_const univ_nonempty]
        rw [show (1 - 𝔼 z : BitString m,
            if (weight (f (R.piecewise z x)) : ZMod 2) = 1 then (1 : ℝ) else 0) -
          (1 - 𝔼 y : BitString m, if (weight (f y) : ZMod 2) = 1 then (1 : ℝ) else 0) =
          -((𝔼 z : BitString m,
              if (weight (f (R.piecewise z x)) : ZMod 2) = 1 then (1 : ℝ) else 0) -
            (𝔼 y : BitString m, if (weight (f y) : ZMod 2) = 1 then (1 : ℝ) else 0)) by ring,
          abs_neg]
      · -- `parityBit = true`: identical indicators!
        have hsame : ∀ u : BitString m,
            (if f u ∈ P_par then (1 : ℝ) else 0) =
              (if (weight (f u) : ZMod 2) = 1 then (1 : ℝ) else 0) := fun u => by
          simp only [hpar_iff, ↓reduceIte]
        rw [hη_expect]
        simp_rw [hsame]
    let bad : Finset (BitString m) := Finset.univ.filter fun x : BitString m =>
      δ ≤ |(𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b|
    have hbad_prob : (#bad : ℝ) / (2 : ℝ) ^ m ≤ δ := by
      have heq : bad = Finset.univ.filter fun x : BitString m =>
          δ ≤ |(𝔼 z : BitString m,
              if ((weight (f (R.piecewise z x)) : ZMod 2) = 1) then (1 : ℝ) else 0) -
            (𝔼 y : BitString m,
              if ((weight (f y) : ZMod 2) = 1) then (1 : ℝ) else 0)| := by
        ext x; simp [bad, hgap_eq x]
      rw [heq]; exact hR_rand
    rw [hrerand, mul_expect, ← expect_sub_distrib]
    have htri : |𝔼 x : BitString m,
          ((if B x then (1 : ℝ) else 0) *
              (𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) -
            η_b * (if B x then (1 : ℝ) else 0))| ≤
        𝔼 x : BitString m,
          |(if B x then (1 : ℝ) else 0) *
            ((𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b)| := by
      have hsub : ∀ x : BitString m,
          (if B x then (1 : ℝ) else 0) *
              (𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) -
            η_b * (if B x then (1 : ℝ) else 0) =
          (if B x then (1 : ℝ) else 0) *
            ((𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b) :=
        fun _ => by ring
      simp_rw [hsub]
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (Fintype.card (BitString m) : ℝ))]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    refine htri.trans ?_
    have hpt : ∀ x : BitString m,
        |(if B x then (1 : ℝ) else 0) *
            ((𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b)| ≤
          δ + (if x ∈ bad then (1 : ℝ) else 0) := by
      intro x
      have h01 : 0 ≤ (𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) ∧
          (𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) ≤ 1 := by
        constructor
        · have := expect_le_expect (s := (Finset.univ : Finset (BitString m)))
            (f := fun _ => (0 : ℝ))
            (g := fun z => if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0)
            (fun z _ => by split_ifs <;> norm_num)
          simpa [expect_const univ_nonempty] using this
        · have := expect_le_expect (s := (Finset.univ : Finset (BitString m)))
            (f := fun z => if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0)
            (g := fun _ => (1 : ℝ))
            (fun z _ => by split_ifs <;> norm_num)
          simpa [expect_const univ_nonempty] using this
      have habs1 : |(𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b| ≤
        1 := by
        rw [abs_le]; constructor <;> linarith
      have hind_le : |(if B x then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      rw [abs_mul]
      by_cases hbx : x ∈ bad
      · simp only [hbx, ↓reduceIte]
        have hmul : |(if B x then (1 : ℝ) else 0)| *
            |(𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b| ≤ 1 :=
          (mul_le_mul hind_le habs1 (abs_nonneg _) zero_le_one).trans (by norm_num)
        linarith
      · simp only [hbx, ↓reduceIte, add_zero]
        have hlt : |(𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) -
          η_b| < δ := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hbx
          exact hbx
        exact (mul_le_mul hind_le hlt.le (abs_nonneg _) zero_le_one).trans (by linarith)
    calc
      𝔼 x : BitString m,
          |(if B x then (1 : ℝ) else 0) *
            ((𝔼 z : BitString m, if f (R.piecewise z x) ∈ P_par then (1 : ℝ) else 0) - η_b)|
          ≤ 𝔼 x : BitString m, (δ + if x ∈ bad then (1 : ℝ) else 0) :=
            expect_le_expect fun x _ => hpt x
      _ = δ + (#bad : ℝ) / (2 : ℝ) ^ m := by
            rw [expect_add_distrib, expect_const univ_nonempty, Fintype.expect_eq_sum_div_card]
            simp
      _ ≤ 2 * δ := by linarith
  -- Apply `lem_biased_kol_dist` to the projection of `outputDist f` onto `Sᶜ`.
  let eOut : Fin (Sᶜ).card ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  let D' : PMF (BitString Sᶜ.card) := (outputDist f).map (projSubset eOut)
  have hSdisj : Disjoint Sᶜ T := Finset.disjoint_of_subset_right Finset.subset_union_left
    disjoint_compl_left
  have hD' : IsKWiseBiased D' ∅ k (1 / 2) (by norm_num) (by norm_num) :=
    isKWiseBiased_map_projSubset (by norm_num) (by norm_num) hD hSdisj eOut
  have hkol_out : ∀ s : ℝ,
      |((outputDist f).toOuterMeasure {y | s ≤ (subWeight Sᶜ y : ℝ)}).toReal -
        ((biasedProduct Sᶜ.card (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {z | s ≤ (weight z : ℝ)}).toReal| ≤
      15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) := by
    intro s
    have hpush : (D'.toOuterMeasure {z | s ≤ (weight z : ℝ)}).toReal =
        ((outputDist f).toOuterMeasure {y | s ≤ (subWeight Sᶜ y : ℝ)}).toReal := by
      rw [show D' = (outputDist f).map (projSubset eOut) from rfl,
        _root_.PMF.toOuterMeasure_map_apply]
      congr 2; ext y; simp [weight_projSubset]
    rw [← hpush]
    have h1 := lem_biased_kol_dist hk (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
      D' hD' s
    refine h1.trans ?_
    have hmin : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hmin]
    have hsqrt2 : (10000000 : ℝ) / Real.sqrt (1 / 2) ≤ 15000000 := by
      have hpos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_iff₀ hpos]
      have hsq : (10000000 : ℝ) ^ 2 ≤ (15000000 * Real.sqrt (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) := by
      refine Real.logb_nonneg (by norm_num) ?_
      exact_mod_cast (show 1 ≤ k by omega)
    have hrew : 10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (1 / 2)) =
        (10000000 / Real.sqrt (1 / 2)) * (Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ)) := by ring
    rw [hrew, show 15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) =
      15000000 * (Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hsqrt2 (div_nonneg hlog_nn (Real.sqrt_nonneg _))
  have hshift := biasedProduct_half_shift_bounds hn S hS2 t hΔ
  set shiftErr : ℝ := 12 * (Δ + Real.sqrt (S.card : ℝ) / 2 + 1) / Real.sqrt (n : ℝ)
  set kolErr : ℝ := 15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ)
  set q : ℝ := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
    {y | t ≤ (weight y : ℝ)}).toReal
  have herr_nn : 0 ≤ shiftErr + kolErr := by
    have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
    have hshift_nn : 0 ≤ shiftErr :=
      div_nonneg (mul_nonneg (by norm_num) (by linarith [Real.sqrt_nonneg (S.card : ℝ)]))
        (Real.sqrt_nonneg _)
    have hkol_nn : 0 ≤ kolErr :=
      div_nonneg (mul_nonneg (by norm_num) hlog_nn) (Real.sqrt_nonneg _)
    exact add_nonneg hshift_nn hkol_nn
  have hη_err : η_b * (shiftErr + kolErr) ≤ shiftErr + kolErr := by
    nlinarith only [hη_le1, herr_nn]
  have htail' : ((outputDist f).toOuterMeasure
      {y | Δ < |(subWeight S y : ℝ) - (S.card : ℝ) / 2|}).toReal ≤ δ := htail
  -- Lower bound using `C_lo = |S|/2 - Δ` and `B_lo(x) := t - C_lo ≤ subWeight Sᶜ (f x)`.
  have hlower : η_b * q - (shiftErr + kolErr + 3 * δ) ≤
      ((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal := by
    let Clo : ℝ := (S.card : ℝ) / 2 - Δ
    let Blo : BitString m → Prop := fun x => t - Clo ≤ (subWeight Sᶜ (f x) : ℝ)
    have hBlo_inv : ∀ x z : BitString m, Blo (R.piecewise z x) ↔ Blo x := fun x z => by
      simp only [Blo, hS_indep x z]
    have hdec := (abs_le.mp (hR_decouple Blo hBlo_inv)).1
    have hBlo_eq : (𝔼 x : BitString m, if Blo x then (1 : ℝ) else 0) =
        ((outputDist f).toOuterMeasure {y | t - Clo ≤ (subWeight Sᶜ y : ℝ)}).toReal :=
      (hprob_eq_expect {y | t - Clo ≤ (subWeight Sᶜ y : ℝ)}).symm
    have hincl : (𝔼 x : BitString m, if Blo x ∧ f x ∈ P_par then (1 : ℝ) else 0) -
        ((outputDist f).toOuterMeasure {y | Δ < |(subWeight S y : ℝ) - (S.card : ℝ) / 2|}).toReal ≤
        ((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal := by
      rw [hprob_eq_expect, hprob_eq_expect, ← expect_sub_distrib]
      refine expect_le_expect fun x _ => ?_
      by_cases h1 : Blo x ∧ f x ∈ P_par
      · by_cases h2 : Δ < |(subWeight S (f x) : ℝ) - (S.card : ℝ) / 2|
        · simp only [h1, h2, Set.mem_ofPred_eq, ↓reduceIte]
          split_ifs <;> norm_num
        · push Not at h2
          have hSlo : Clo ≤ (subWeight S (f x) : ℝ) := by
            have := (abs_le.mp h2).1
            simp only [Clo]; linarith
          have hwt : t ≤ (weight (f x) : ℝ) := by
            have hw : (weight (f x) : ℝ) = (subWeight S (f x) : ℝ) + (subWeight Sᶜ (f x) : ℝ) := by
              rw [weight_eq_subWeight_add_compl S (f x), Nat.cast_add]
            have hbo : t - Clo ≤ (subWeight Sᶜ (f x) : ℝ) := h1.1
            linarith
          have hmem : f x ∈ ({y | t ≤ (weight y : ℝ)} ∩ P_par : Set _) := ⟨hwt, h1.2⟩
          simp only [h1, hmem, not_lt.mpr h2, Set.mem_ofPred_eq, and_self, ↓reduceIte, sub_zero]
          exact le_rfl
      · simp only [h1, ↓reduceIte]
        split_ifs <;> norm_num
    have hkol_lo := (abs_le.mp (hkol_out (t - Clo))).1
    have hBlo_lb : q - shiftErr - kolErr ≤
        ((outputDist f).toOuterMeasure {y | t - Clo ≤ (subWeight Sᶜ y : ℝ)}).toReal := by
      linarith only [hshift.1, hkol_lo]
    have hη_mul : η_b * (q - shiftErr - kolErr) ≤
        η_b * ((outputDist f).toOuterMeasure {y | t - Clo ≤ (subWeight Sᶜ y : ℝ)}).toReal :=
      mul_le_mul_of_nonneg_left hBlo_lb hη_ge0
    have hmul_eq : η_b * (q - shiftErr - kolErr) = η_b * q - η_b * (shiftErr + kolErr) := by ring
    rw [hBlo_eq] at hdec
    linarith only [hdec, hincl, htail', hη_mul, hmul_eq, hη_err]
  -- Upper bound using `C_up = |S|/2 + Δ` and `B_up(x) := t - C_up ≤ subWeight Sᶜ (f x)`.
  have hupper : ((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
      η_b * q ≤ shiftErr + kolErr + 3 * δ := by
    let Cup : ℝ := (S.card : ℝ) / 2 + Δ
    let Bup : BitString m → Prop := fun x => t - Cup ≤ (subWeight Sᶜ (f x) : ℝ)
    have hBup_inv : ∀ x z : BitString m, Bup (R.piecewise z x) ↔ Bup x := fun x z => by
      simp only [Bup, hS_indep x z]
    have hdec := (abs_le.mp (hR_decouple Bup hBup_inv)).2
    have hBup_eq : (𝔼 x : BitString m, if Bup x then (1 : ℝ) else 0) =
        ((outputDist f).toOuterMeasure {y | t - Cup ≤ (subWeight Sᶜ y : ℝ)}).toReal :=
      (hprob_eq_expect {y | t - Cup ≤ (subWeight Sᶜ y : ℝ)}).symm
    have hincl : ((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal ≤
        (𝔼 x : BitString m, if Bup x ∧ f x ∈ P_par then (1 : ℝ) else 0) +
        ((outputDist f).toOuterMeasure {y | Δ < |(subWeight S y : ℝ) -
          (S.card : ℝ) / 2|}).toReal := by
      rw [hprob_eq_expect, hprob_eq_expect, ← expect_add_distrib]
      refine expect_le_expect fun x _ => ?_
      by_cases hmem : f x ∈ ({y | t ≤ (weight y : ℝ)} ∩ P_par : Set _)
      · by_cases h2 : Δ < |(subWeight S (f x) : ℝ) - (S.card : ℝ) / 2|
        · simp only [hmem, h2, Set.mem_ofPred_eq, ↓reduceIte]
          split_ifs <;> norm_num
        · push Not at h2
          have hSup : (subWeight S (f x) : ℝ) ≤ Cup := by
            have := (abs_le.mp h2).2
            simp only [Cup]; linarith
          have hbu : Bup x := by
            have hw : (weight (f x) : ℝ) = (subWeight S (f x) : ℝ) + (subWeight Sᶜ (f x) : ℝ) := by
              rw [weight_eq_subWeight_add_compl S (f x), Nat.cast_add]
            have hwt : t ≤ (weight (f x) : ℝ) := hmem.1
            simp only [Bup]; linarith
          have h1 : Bup x ∧ f x ∈ P_par := ⟨hbu, hmem.2⟩
          simp only [hmem, h1, not_lt.mpr h2, Set.mem_ofPred_eq, and_self, ↓reduceIte, add_zero]
          exact le_rfl
      · simp only [hmem, ↓reduceIte]
        split_ifs <;> norm_num
    have hkol_up := (abs_le.mp (hkol_out (t - Cup))).2
    have hBup_ub : ((outputDist f).toOuterMeasure {y | t - Cup ≤ (subWeight Sᶜ y : ℝ)}).toReal ≤
        q + shiftErr + kolErr := by
      linarith only [hshift.2, hkol_up]
    have hη_mul : η_b * ((outputDist f).toOuterMeasure {y | t - Cup ≤
      (subWeight Sᶜ y : ℝ)}).toReal ≤
        η_b * (q + shiftErr + kolErr) :=
      mul_le_mul_of_nonneg_left hBup_ub hη_ge0
    have hmul_eq : η_b * (q + shiftErr + kolErr) = η_b * q + η_b * (shiftErr + kolErr) := by ring
    rw [hBup_eq] at hdec
    linarith only [hdec, hincl, htail', hη_mul, hmul_eq, hη_err]
  exact abs_le.mpr ⟨by linarith only [hlower], hupper⟩

private theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem toOuterMeasure_toReal_le_one {γ : Type*} [Finite γ] (R : PMF γ) (A : Set γ) :
    (R.toOuterMeasure A).toReal ≤ 1 := by
  classical
  let _ := Fintype.ofFinite γ
  rw [toOuterMeasure_apply_toReal]
  calc
    ∑ x, (if x ∈ A then (R x).toReal else 0) ≤ ∑ x, (R x).toReal :=
      Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := pmf_sum_toReal_eq_one R

private theorem prob_sub_mul_prob_abs_le_one {α β : Type*} [Finite α] [Finite β]
    (P : PMF α) (Q : PMF β) (E₁ E₂ : Set α) (F : Set β) :
    |(P.toOuterMeasure (E₁ ∩ E₂)).toReal -
      (P.toOuterMeasure E₂).toReal * (Q.toOuterMeasure F).toReal| ≤ 1 := by
  have h1 : 0 ≤ (P.toOuterMeasure (E₁ ∩ E₂)).toReal := ENNReal.toReal_nonneg
  have h2 : (P.toOuterMeasure (E₁ ∩ E₂)).toReal ≤ 1 := toOuterMeasure_toReal_le_one P _
  have h3 : 0 ≤ (P.toOuterMeasure E₂).toReal := ENNReal.toReal_nonneg
  have h4 : (P.toOuterMeasure E₂).toReal ≤ 1 := toOuterMeasure_toReal_le_one P _
  have h5 : 0 ≤ (Q.toOuterMeasure F).toReal := ENNReal.toReal_nonneg
  have h6 : (Q.toOuterMeasure F).toReal ≤ 1 := toOuterMeasure_toReal_le_one Q _
  have hprod0 : 0 ≤ (P.toOuterMeasure E₂).toReal * (Q.toOuterMeasure F).toReal := mul_nonneg h3 h5
  have hprod1 : (P.toOuterMeasure E₂).toReal * (Q.toOuterMeasure F).toReal ≤ 1 :=
    (mul_le_mul h4 h6 h5 zero_le_one).trans (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- Proposition 3.7 (`prop:kol_dist`, `γ = 1 / 2`, single `d`-local function, 2-wise Chebyshev):
for `k ≥ 2`, `A ≥ 1`, `n ≥ 4 |T| + 1`, and `δ ∈ (0, 1 / 2)`, both the even-weight and odd-weight
Kolmogorov distances are bounded by
`24 (log₂(2 / δ))^((27 max d 1)^d) / √(A δ) + 15000000 log₂ k / √k + 3 δ + (12 |T| + 24 √(|T| / δ) +
  12) / √n`. -/
theorem prop_kol_dist_half_single {m n d k : ℕ} (hk : 2 ≤ k)
    {A : ℝ} (hA : 1 ≤ A)
    {f : BitString m → BitString n} (hf : IsLocal d f)
    (hdeg : ∀ j : Fin m, ((depOutputs f j).card : ℝ) ≤ (n : ℝ) / A)
    (T : Finset (Fin n)) (hnT : 4 * T.card + 1 ≤ n)
    (hD : IsKWiseBiased (outputDist f) T k (1 / 2) (by norm_num) (by norm_num))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (parityBit : Bool) (t : ℝ) :
    let P_par : Set (BitString n) := {y | (weight y % 2 == 1) = parityBit}
    let η_b : ℝ := ((outputDist f).toOuterMeasure P_par).toReal
    |((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
      η_b * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal| ≤
      24 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) / Real.sqrt (A * δ) +
      15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
      3 * δ +
      (12 * (T.card : ℝ) + 24 * Real.sqrt ((T.card : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) := by
  classical
  intro P_par η_b
  have hn1 : 1 ≤ n := by omega
  have hp_deg := weight_mod_two_mem_lowDegree hf
  obtain ⟨R, hRcard, hRrand⟩ := parity_randomization_theorem hp_deg hδ0 hδ1
  let S : Finset (Fin n) := T ∪ R.biUnion (depOutputs f)
  set rB : ℝ := (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d)
  have hL : 2 < Real.logb 2 (2 / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [this, lt_div_iff₀ hδ0]; linarith
  have hrB_ge1 : 1 ≤ rB := one_le_pow₀ (by linarith)
  have hScard_le : (S.card : ℝ) ≤ (T.card : ℝ) + rB * (n : ℝ) / A := by
    have h1 : S.card ≤ T.card + (R.biUnion (depOutputs f)).card := Finset.card_union_le _ _
    have h2 : ((R.biUnion (depOutputs f)).card : ℝ) ≤ (R.card : ℝ) * ((n : ℝ) / A) := by
      have hbi : (R.biUnion (depOutputs f)).card ≤ ∑ j ∈ R, (depOutputs f j).card :=
        Finset.card_biUnion_le
      calc
        ((R.biUnion (depOutputs f)).card : ℝ)
            ≤ ∑ j ∈ R, ((depOutputs f j).card : ℝ) := by exact_mod_cast hbi
        _ ≤ ∑ _j ∈ R, ((n : ℝ) / A) := Finset.sum_le_sum fun j _ => hdeg j
        _ = (R.card : ℝ) * ((n : ℝ) / A) := by simp [nsmul_eq_mul]
    have h3 : (R.card : ℝ) * ((n : ℝ) / A) ≤ rB * (n : ℝ) / A := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hRcard (by positivity)
    have h1r : (S.card : ℝ) ≤ (T.card : ℝ) + ((R.biUnion (depOutputs f)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  by_cases hS2 : 2 * S.card ≤ n
  · have htail := chebyshev_subWeight_tail hk (S := S) Finset.subset_union_left hD hδ0
    have hcore := kol_half_single_core hn1 hk hf T hD hδ0 hδ1 R hRrand hS2
      (Δ := Real.sqrt ((S.card : ℝ) / δ) + (T.card : ℝ)) (by positivity) htail parityBit t
    refine hcore.trans ?_
    -- Bound `12 * (√(|S|/δ) + |T| + √(|S|)/2 + 1) / √n`.
    have hsqrt_half : Real.sqrt (S.card : ℝ) / 2 ≤ Real.sqrt ((S.card : ℝ) / δ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      have hsd : Real.sqrt δ ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hpos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos hsd
    have hsqrt_S : Real.sqrt ((S.card : ℝ) / δ) ≤
        Real.sqrt ((T.card : ℝ) / δ) + rB * Real.sqrt (n : ℝ) / Real.sqrt (A * δ) := by
      have hdiv : (S.card : ℝ) / δ ≤ (T.card : ℝ) / δ + rB * (n : ℝ) / (A * δ) := by
        have h1 := div_le_div_of_nonneg_right hScard_le hδ0.le
        rw [add_div, div_div] at h1
        exact h1
      calc
        Real.sqrt ((S.card : ℝ) / δ)
            ≤ Real.sqrt ((T.card : ℝ) / δ + rB * (n : ℝ) / (A * δ)) := Real.sqrt_le_sqrt hdiv
        _ ≤ Real.sqrt ((T.card : ℝ) / δ) + Real.sqrt (rB * (n : ℝ) / (A * δ)) :=
              sqrt_add_le (by positivity) (by positivity)
        _ = Real.sqrt ((T.card : ℝ) / δ) +
              Real.sqrt rB * Real.sqrt (n : ℝ) / Real.sqrt (A * δ) := by
              congr 1
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
        _ ≤ Real.sqrt ((T.card : ℝ) / δ) + rB * Real.sqrt (n : ℝ) / Real.sqrt (A * δ) := by
              have hsr : Real.sqrt rB ≤ rB := by
                rw [Real.sqrt_le_left (by positivity)]
                nlinarith
              gcongr
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hnum : 12 * (Real.sqrt ((S.card : ℝ) / δ) + (T.card : ℝ) +
          Real.sqrt (S.card : ℝ) / 2 + 1) ≤
        24 * rB * Real.sqrt (n : ℝ) / Real.sqrt (A * δ) +
        (12 * (T.card : ℝ) + 24 * Real.sqrt ((T.card : ℝ) / δ) + 12) := by
      have hrew : 24 * (rB * Real.sqrt (n : ℝ) / Real.sqrt (A * δ)) =
          24 * rB * Real.sqrt (n : ℝ) / Real.sqrt (A * δ) := by ring
      linarith [hsqrt_half, hsqrt_S, hrew]
    have hdiv_n := div_le_div_of_nonneg_right hnum hsn_pos.le
    rw [add_div, div_right_comm, mul_div_cancel_right₀ _ hsn_pos.ne'] at hdiv_n
    linarith
  · -- `2 * |S| > n` with `4 * |T| < n` forces `rB / √(A δ) > 1 / 4`, so RHS `> 6 > 1 ≥ LHS`.
    push Not at hS2
    have h1 : (n : ℝ) / 4 < rB * (n : ℝ) / A := by
      have hSr : (n : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hS2
      have hTr : 4 * (T.card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnT
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2 : 1 / 4 < rB / A := by
      have hrew : rB * (n : ℝ) / A = (rB / A) * (n : ℝ) := by ring
      rw [hrew] at h1
      nlinarith
    have hsqrt_le_A : Real.sqrt (A * δ) ≤ A := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h3 : 1 / 4 < rB / Real.sqrt (A * δ) :=
      h2.trans_le (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
        hsqrt_le_A)
    have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
    have hrem_nn : 0 ≤ 15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) + 3 * δ +
        (12 * (T.card : ℝ) + 24 * Real.sqrt ((T.card : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) := by
      positivity
    have h24 : 6 < 24 * rB / Real.sqrt (A * δ) := by
      rw [mul_div_assoc]; linarith
    exact (prob_sub_mul_prob_abs_le_one (outputDist f) _ _ _ _).trans
      (by linarith only [h24, hrem_nn])

/-- Proposition 3.7 (`prop:kol_dist`, `γ = 1 / 2`, finite mixture, 2-wise Chebyshev). -/
theorem prop_kol_dist_half {ι : Type*} [Finite ι] {m n d k M_T : ℕ} (hk : 2 ≤ k)
    {A : ℝ} (hA : 1 ≤ A) (hnT : 4 * M_T + 1 ≤ n)
    (w : PMF ι) (f : ι → BitString m → BitString n)
    (hf : ∀ i, IsLocal d (f i))
    (hdeg : ∀ i j, ((depOutputs (f i) j).card : ℝ) ≤ (n : ℝ) / A)
    (T : ι → Finset (Fin n)) (hT : ∀ i, (T i).card ≤ M_T)
    (hD : ∀ i, IsKWiseBiased (outputDist (f i)) (T i) k (1 / 2) (by norm_num) (by norm_num)) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 → ∀ t : ℝ,
        |(((w.bind fun i => outputDist (f i)).toOuterMeasure
            ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal) -
          η * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤
          24 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) / Real.sqrt (A * δ) +
          15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
          3 * δ +
          (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) ∧
        |(((w.bind fun i => outputDist (f i)).toOuterMeasure
            ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal) -
          (1 - η) * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤
          24 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) / Real.sqrt (A * δ) +
          15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
          3 * δ +
          (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) := by
  let _ := Fintype.ofFinite ι
  let F := w.bind fun i => outputDist (f i)
  let η : ℝ := (F.toOuterMeasure {y | Even (weight y)}).toReal
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hη1 : η ≤ 1 := toOuterMeasure_toReal_le_one F _
  have hodd_η : (F.toOuterMeasure {y | Odd (weight y)}).toReal = 1 - η := by
    have hcompl : ({y : BitString n | Odd (weight y)} : Set _) =
        ({y : BitString n | Even (weight y)} : Set _)ᶜ := by
      ext y; simp [Nat.not_even_iff_odd]
    rw [hcompl]
    linarith [toOuterMeasure_toReal_add_compl F {y : BitString n | Even (weight y)}]
  refine ⟨η, hη0, hη1, fun {δ} hδ0 hδ1 t => ?_⟩
  have hlift : ∀ (b : Bool),
      let P_par : Set (BitString n) := {y | (weight y % 2 == 1) = b}
      |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
        (F.toOuterMeasure P_par).toReal *
          ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤
        24 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) / Real.sqrt (A * δ) +
        15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
        3 * δ +
        (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ) := by
    intro b P_par
    set q := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
      {y | t ≤ (weight y : ℝ)}).toReal
    have hdiff : (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
        (F.toOuterMeasure P_par).toReal * q =
        ∑ i : ι, (w i).toReal *
          (((outputDist (f i)).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
            ((outputDist (f i)).toOuterMeasure P_par).toReal * q) := by
      simp only [F, toOuterMeasure_bind_toReal, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    calc
      |∑ i : ι, _| ≤ ∑ i : ι, (w i).toReal *
          |((outputDist (f i)).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
            ((outputDist (f i)).toOuterMeasure P_par).toReal * q| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ i : ι, (w i).toReal *
            (24 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) / Real.sqrt (A * δ) +
              15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) + 3 * δ +
              (12 * (M_T : ℝ) + 24 * Real.sqrt ((M_T : ℝ) / δ) + 12) / Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hTi : ((T i).card : ℝ) ≤ (M_T : ℝ) := by exact_mod_cast hT i
            have hsingle := prop_kol_dist_half_single hk hA (hf i) (hdeg i) (T i)
              (by have := hT i; omega) (hD i) hδ0 hδ1 b t
            refine hsingle.trans ?_
            gcongr
      _ = _ := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  have hev_eq : ({y : BitString n | Even (weight y)} : Set _) =
      {y : BitString n | (weight y % 2 == 1) = false} := by
    ext y; simp [Nat.even_iff]
  have hodd_eq : ({y : BitString n | Odd (weight y)} : Set _) =
      {y : BitString n | (weight y % 2 == 1) = true} := by
    ext y; simp [Nat.odd_iff]
  constructor
  · simpa only [← hev_eq, η] using hlift false
  · simpa only [← hodd_eq, hodd_η] using hlift true

/-- Upgraded `k`-wise parity-sensitive Kolmogorov bound for a single `d`-local function at `γ = 1/2`
when `2 * (⌈log₂(2 / δ)⌉ + 2) ≤ k`, removing the `1 / √δ` factor from the `A`-dependence. -/
theorem prop_kol_dist_half_single_kwise {m n d k : ℕ}
    {A : ℝ} (hA : 1 ≤ A)
    {f : BitString m → BitString n} (hf : IsLocal d f)
    (hdeg : ∀ j : Fin m, ((depOutputs f j).card : ℝ) ≤ (n : ℝ) / A)
    (T : Finset (Fin n)) (hnT : 4 * T.card + 1 ≤ n)
    (hD : IsKWiseBiased (outputDist f) T k (1 / 2) (by norm_num) (by norm_num))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hk_ge : 2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2) ≤ k)
    (parityBit : Bool) (t : ℝ) :
    let P_par : Set (BitString n) := {y | (weight y % 2 == 1) = parityBit}
    let η_b : ℝ := ((outputDist f).toOuterMeasure P_par).toReal
    |((outputDist f).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
      η_b * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {y | t ≤ (weight y : ℝ)}).toReal| ≤
      96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A +
      15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
      3 * δ +
      (12 * (T.card : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (T.card : ℝ) + 12) /
        Real.sqrt (n : ℝ) := by
  classical
  intro P_par η_b
  have hk2 : 2 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  let r : ℕ := 2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2)
  have hr4 : 4 ≤ r := by simp only [r]; omega
  have hL : 2 < Real.logb 2 (2 / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [this, lt_div_iff₀ hδ0]; linarith
  have hsqrt2r : Real.sqrt (2 * (r : ℝ)) ≤ 4 * Real.logb 2 (2 / δ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hceil : (Nat.ceil (Real.logb 2 (2 / δ)) : ℝ) < Real.logb 2 (2 / δ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hrcast : (r : ℝ) = 2 * ((Nat.ceil (Real.logb 2 (2 / δ)) : ℝ) + 2) := by
      simp only [r]; push_cast; ring
    rw [hrcast]
    nlinarith
  have hp_deg := weight_mod_two_mem_lowDegree hf
  obtain ⟨R, hRcard, hRrand⟩ := parity_randomization_theorem hp_deg hδ0 hδ1
  let S : Finset (Fin n) := T ∪ R.biUnion (depOutputs f)
  set rB : ℝ := (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d)
  have hrB_ge1 : 1 ≤ rB := one_le_pow₀ (by linarith)
  have hScard_le : (S.card : ℝ) ≤ (T.card : ℝ) + rB * (n : ℝ) / A := by
    have h1 : S.card ≤ T.card + (R.biUnion (depOutputs f)).card := Finset.card_union_le _ _
    have h2 : ((R.biUnion (depOutputs f)).card : ℝ) ≤ (R.card : ℝ) * ((n : ℝ) / A) := by
      have hbi : (R.biUnion (depOutputs f)).card ≤ ∑ j ∈ R, (depOutputs f j).card :=
        Finset.card_biUnion_le
      calc
        ((R.biUnion (depOutputs f)).card : ℝ)
            ≤ ∑ j ∈ R, ((depOutputs f j).card : ℝ) := by exact_mod_cast hbi
        _ ≤ ∑ _j ∈ R, ((n : ℝ) / A) := Finset.sum_le_sum fun j _ => hdeg j
        _ = (R.card : ℝ) * ((n : ℝ) / A) := by simp [nsmul_eq_mul]
    have h3 : (R.card : ℝ) * ((n : ℝ) / A) ≤ rB * (n : ℝ) / A := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hRcard (by positivity)
    have h1r : (S.card : ℝ) ≤ (T.card : ℝ) + ((R.biUnion (depOutputs f)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  by_cases hS2 : 2 * S.card ≤ n
  · have htail := kwise_subWeight_tail (S := S) Finset.subset_union_left hD hδ0 hk_ge
    have hcore := kol_half_single_core hn1 hk2 hf T hD hδ0 hδ1 R hRrand hS2
      (Δ := Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) + (T.card : ℝ)) (by positivity) htail parityBit t
    refine hcore.trans ?_
    have hsqrt_half : Real.sqrt (S.card : ℝ) / 2 ≤ Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) := by
      rw [Real.sqrt_mul (by positivity)]
      have hge1 : (1 : ℝ) ≤ Real.sqrt (2 * (r : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
        linarith
      nlinarith [Real.sqrt_nonneg (S.card : ℝ)]
    have hsqrt_S : Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) ≤
        4 * Real.logb 2 (2 / δ) * Real.sqrt (T.card : ℝ) +
        4 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) * Real.sqrt (n : ℝ) / Real.sqrt A := by
      rw [Real.sqrt_mul (by positivity)]
      have hS_split : Real.sqrt (S.card : ℝ) ≤
          Real.sqrt (T.card : ℝ) + rB * Real.sqrt (n : ℝ) / Real.sqrt A := by
        calc
          Real.sqrt (S.card : ℝ)
              ≤ Real.sqrt ((T.card : ℝ) + rB * (n : ℝ) / A) := Real.sqrt_le_sqrt hScard_le
          _ ≤ Real.sqrt (T.card : ℝ) + Real.sqrt (rB * (n : ℝ) / A) :=
                sqrt_add_le (by positivity) (by positivity)
          _ = Real.sqrt (T.card : ℝ) + Real.sqrt rB * Real.sqrt (n : ℝ) / Real.sqrt A := by
                congr 1
                rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
          _ ≤ Real.sqrt (T.card : ℝ) + rB * Real.sqrt (n : ℝ) / Real.sqrt A := by
                have hsr : Real.sqrt rB ≤ rB := by
                  rw [Real.sqrt_le_left (by positivity)]; nlinarith
                gcongr
      calc
        Real.sqrt (2 * (r : ℝ)) * Real.sqrt (S.card : ℝ)
            ≤ (4 * Real.logb 2 (2 / δ)) *
                (Real.sqrt (T.card : ℝ) + rB * Real.sqrt (n : ℝ) / Real.sqrt A) :=
              mul_le_mul hsqrt2r hS_split (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.logb 2 (2 / δ) * Real.sqrt (T.card : ℝ) +
              4 * (Real.logb 2 (2 / δ) * rB) * Real.sqrt (n : ℝ) / Real.sqrt A := by ring
        _ = _ := by simp only [rB, pow_succ, mul_comm (Real.logb 2 (2 / δ))]
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hnum : 12 * (Real.sqrt (2 * (r : ℝ) * (S.card : ℝ)) + (T.card : ℝ) +
          Real.sqrt (S.card : ℝ) / 2 + 1) ≤
        96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) * Real.sqrt (n : ℝ) / Real.sqrt A +
        (12 * (T.card : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (T.card : ℝ) + 12) := by
      have hrew : 24 * (4 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) *
            Real.sqrt (n : ℝ) / Real.sqrt A) =
          96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) *
            Real.sqrt (n : ℝ) / Real.sqrt A := by ring
      linarith [hsqrt_half, hsqrt_S, hrew]
    have hdiv_n := div_le_div_of_nonneg_right hnum hsn_pos.le
    rw [add_div, div_right_comm, mul_div_cancel_right₀ _ hsn_pos.ne'] at hdiv_n
    linarith
  · push Not at hS2
    have h1 : (n : ℝ) / 4 < rB * (n : ℝ) / A := by
      have hSr : (n : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hS2
      have hTr : 4 * (T.card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnT
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2 : 1 / 4 < rB / A := by
      have hrew : rB * (n : ℝ) / A = (rB / A) * (n : ℝ) := by ring
      rw [hrew] at h1
      nlinarith
    have hsqrt_le_A : Real.sqrt A ≤ A := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hrB_le_succ : rB ≤ (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) := by
      simp only [rB, pow_succ]
      nlinarith
    have h3 : 1 / 4 < (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A :=
      h2.trans_le ((div_le_div_of_nonneg_right hrB_le_succ (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le_A))
    have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
    have hrem_nn : 0 ≤ 15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) + 3 * δ +
        (12 * (T.card : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (T.card : ℝ) + 12) /
          Real.sqrt (n : ℝ) := by
      positivity
    have h96 : 24 < 96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A := by
      rw [mul_div_assoc]; linarith
    exact (prob_sub_mul_prob_abs_le_one (outputDist f) _ _ _ _).trans
      (by linarith only [h96, hrem_nn])

/-- Upgraded `k`-wise parity-sensitive Kolmogorov bound for a finite mixture of `d`-local functions
at `γ = 1 / 2` (eliminating `1 / √δ` when `2 * (⌈log₂(2 / δ)⌉ + 2) ≤ k`). -/
theorem prop_kol_dist_half_kwise {ι : Type*} [Finite ι] {m n d k M_T : ℕ}
    {A : ℝ} (hA : 1 ≤ A) (hnT : 4 * M_T + 1 ≤ n)
    (w : PMF ι) (f : ι → BitString m → BitString n)
    (hf : ∀ i, IsLocal d (f i))
    (hdeg : ∀ i j, ((depOutputs (f i) j).card : ℝ) ≤ (n : ℝ) / A)
    (T : ι → Finset (Fin n)) (hT : ∀ i, (T i).card ≤ M_T)
    (hD : ∀ i, IsKWiseBiased (outputDist (f i)) (T i) k (1 / 2) (by norm_num) (by norm_num)) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
        2 * (Nat.ceil (Real.logb 2 (2 / δ)) + 2) ≤ k → ∀ t : ℝ,
        |(((w.bind fun i => outputDist (f i)).toOuterMeasure
            ({y | t ≤ (weight y : ℝ)} ∩ {y | Even (weight y)})).toReal) -
          η * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤
          96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A +
          15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
          3 * δ +
          (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
            Real.sqrt (n : ℝ) ∧
        |(((w.bind fun i => outputDist (f i)).toOuterMeasure
            ({y | t ≤ (weight y : ℝ)} ∩ {y | Odd (weight y)})).toReal) -
          (1 - η) * ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤
          96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A +
          15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
          3 * δ +
          (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
            Real.sqrt (n : ℝ) := by
  let _ := Fintype.ofFinite ι
  let F := w.bind fun i => outputDist (f i)
  let η : ℝ := (F.toOuterMeasure {y | Even (weight y)}).toReal
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hη1 : η ≤ 1 := toOuterMeasure_toReal_le_one F _
  have hodd_η : (F.toOuterMeasure {y | Odd (weight y)}).toReal = 1 - η := by
    have hcompl : ({y : BitString n | Odd (weight y)} : Set _) =
        ({y : BitString n | Even (weight y)} : Set _)ᶜ := by
      ext y; simp [Nat.not_even_iff_odd]
    rw [hcompl]
    linarith [toOuterMeasure_toReal_add_compl F {y : BitString n | Even (weight y)}]
  refine ⟨η, hη0, hη1, fun {δ} hδ0 hδ1 hk_ge t => ?_⟩
  have hL_nn : 0 ≤ Real.logb 2 (2 / δ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hδ0).mpr (by linarith))
  have hlift : ∀ (b : Bool),
      let P_par : Set (BitString n) := {y | (weight y % 2 == 1) = b}
      |(F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
        (F.toOuterMeasure P_par).toReal *
          ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
            {y | t ≤ (weight y : ℝ)}).toReal| ≤
        96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A +
        15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) +
        3 * δ +
        (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
          Real.sqrt (n : ℝ) := by
    intro b P_par
    set q := ((biasedProduct n (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
      {y | t ≤ (weight y : ℝ)}).toReal
    have hdiff : (F.toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
        (F.toOuterMeasure P_par).toReal * q =
        ∑ i : ι, (w i).toReal *
          (((outputDist (f i)).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
            ((outputDist (f i)).toOuterMeasure P_par).toReal * q) := by
      simp only [F, toOuterMeasure_bind_toReal, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    calc
      |∑ i : ι, _| ≤ ∑ i : ι, (w i).toReal *
          |((outputDist (f i)).toOuterMeasure ({y | t ≤ (weight y : ℝ)} ∩ P_par)).toReal -
            ((outputDist (f i)).toOuterMeasure P_par).toReal * q| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ i : ι, (w i).toReal *
            (96 * (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d + 1) / Real.sqrt A +
              15000000 * Real.logb 2 (k : ℝ) / Real.sqrt (k : ℝ) + 3 * δ +
              (12 * (M_T : ℝ) + 96 * Real.logb 2 (2 / δ) * Real.sqrt (M_T : ℝ) + 12) /
                Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hTi : ((T i).card : ℝ) ≤ (M_T : ℝ) := by exact_mod_cast hT i
            have hsingle := prop_kol_dist_half_single_kwise hA (hf i) (hdeg i) (T i)
              (by have := hT i; omega) (hD i) hδ0 hδ1 hk_ge b t
            refine hsingle.trans ?_
            gcongr
      _ = _ := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  have hev_eq : ({y : BitString n | Even (weight y)} : Set _) =
      {y : BitString n | (weight y % 2 == 1) = false} := by
    ext y; simp [Nat.even_iff]
  have hodd_eq : ({y : BitString n | Odd (weight y)} : Set _) =
      {y : BitString n | (weight y % 2 == 1) = true} := by
    ext y; simp [Nat.odd_iff]
  constructor
  · simpa only [← hev_eq, η] using hlift false
  · simpa only [← hodd_eq, hodd_η] using hlift true

end

end Papers.arxiv_2511_14127
