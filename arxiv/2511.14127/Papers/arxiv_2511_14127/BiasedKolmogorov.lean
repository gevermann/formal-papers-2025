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
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2511_14127.ChebyshevSandwich
import Papers.arxiv_2511_14127.Prelim
import Papers.arxiv_2511_14127.Binomial
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Kolmogorov Distance for `k`-Wise Independent Distributions

This module formalizes Lemma 3.6 (`lem:biased_kol_dist`, a special case of Theorem I.5 of
Gopalan–O'Donnell–Wu–Zuckerman 2010): any distribution on `BitString n` whose `k`-tuples match
the `γ`-biased product distribution `U_γ^k` (`k ≥ 2`, `γ ∈ (0, 1)`) fools Hamming-weight
thresholds up to Kolmogorov distance `O(log k / (√k · √(min γ (1 - γ))))`.

## Main results

* `lem_biased_kol_dist`: Kolmogorov distance bound for `k`-wise `U_γ`-biased distributions
  (`k ≥ 2`, `γ ∈ (0, 1)`).
* `lem_biased_kol_dist_k0_false`: boundary witness showing the `k ≥ 2` hypothesis is necessary
  (at `k = 0`, `IsKWiseBiased` is vacuous while Kolmogorov distance can be `1/2`).
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF Polynomial

namespace Papers.arxiv_2511_14127

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (P : PMF α) :
    ∑ x : α, (P x).toReal = 1 :=
  Cslib.Probability.PMF.sum_toReal P

/-! ### `k`-wise biased polynomial expectation equality and moment tail -/

private theorem marginal_biasedProduct {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (S : Finset (Fin n)) :
    marginal (biasedProduct n γ h0 h1) S = pi (fun _ : S => biasedBit γ h0 h1) := by
  classical
  ext y
  rw [marginal_apply, pi_apply]
  let e : BitString n ≃ (S → Bool) × ({j : Fin n // j ∉ S} → Bool) :=
    { toFun := fun x => (S.restrict x, fun j => x j.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x => by ext i; by_cases hi : i ∈ S <;> simp [Finset.restrict, hi]
      right_inv := fun ⟨y₁, y₂⟩ => by ext ⟨i, hi⟩ <;> simp [Finset.restrict, hi] }
  have hsum_e : ∑ x : BitString n,
        (@ite ℝ≥0∞ (y = S.restrict x) (Classical.propDecidable _)
          (biasedProduct n γ h0 h1 x) 0) =
      ∑ p : (S → Bool) × ({j : Fin n // j ∉ S} → Bool),
        if y = p.1 then biasedProduct n γ h0 h1 (e.symm p) else 0 := by
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have hleft : e.symm (e x) = x := e.symm_apply_apply x
    have hfst : (e x).1 = S.restrict x := rfl
    rw [hleft, hfst]
    split_ifs <;> rfl
  rw [hsum_e, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    have hsplit : ∀ z : {j : Fin n // j ∉ S} → Bool,
        biasedProduct n γ h0 h1 (e.symm (y, z)) =
        (∏ i : S, biasedBit γ h0 h1 (y i)) *
          (∏ j : {j : Fin n // j ∉ S}, biasedBit γ h0 h1 (z j)) := by
      intro z
      rw [biasedProduct_apply_prod,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
      congr 1
      · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · intro i hi; simp [e, (Finset.mem_filter.mp hi).2]
      · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · intro i hi; simp [e, (Finset.mem_filter.mp hi).2]
    simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hone : ∑ b : Bool, biasedBit γ h0 h1 b = 1 := by
      simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
    simp only [hone, Finset.prod_const_one, mul_one]
  · intro y' _ hy'; simp [Ne.symm hy']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem isKWiseIndep_of_isKWiseBiased {n k : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {D : PMF (BitString n)} (hD : IsKWiseBiased D ∅ k γ h0 h1) {j : ℕ} (hjk : j ≤ k) :
    IsKWiseIndep D j := by
  rw [isKWiseIndep_iff]
  intro S hS
  rw [isProductDist_iff, hD S (Finset.disjoint_empty_right S) (le_trans hS hjk)]
  congr 1; funext i
  have hcoord : coordMarginal (pi (fun _ : S => biasedBit γ h0 h1)) i = biasedBit γ h0 h1 := by
    ext b
    rw [coordMarginal_apply]
    let e : (S → Bool) ≃ Bool × ({s : S // s ≠ i} → Bool) :=
      { toFun := fun y => (y i, fun s => y s.1)
        invFun := fun p s => if hs : s = i then p.1 else p.2 ⟨s, hs⟩
        left_inv := fun y => by ext s; by_cases hs : s = i <;> simp [hs]
        right_inv := fun ⟨b', z⟩ =>
          Prod.ext (by simp) (funext fun ⟨s, hs⟩ => by simp [hs]) }
    have hsum_e : ∑ y : S → Bool,
          (@ite ℝ≥0∞ (b = y i) (Classical.propDecidable _)
            (pi (fun _ : S => biasedBit γ h0 h1) y) 0) =
        ∑ p : Bool × ({s : S // s ≠ i} → Bool),
          if b = p.1 then pi (fun _ : S => biasedBit γ h0 h1) (e.symm p) else 0 := by
      refine Fintype.sum_equiv e _ _ (fun y => ?_)
      have hleft : e.symm (e y) = y := e.symm_apply_apply y
      have hfst : (e y).1 = y i := rfl
      rw [hleft, hfst]
      split_ifs <;> rfl
    rw [hsum_e, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      have hsplit : ∀ z : {s : S // s ≠ i} → Bool,
          pi (fun _ : S => biasedBit γ h0 h1) (e.symm (b, z)) =
          biasedBit γ h0 h1 b * ∏ s : {s : S // s ≠ i}, biasedBit γ h0 h1 (z s) := by
        intro z
        rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp [e]
        · refine Finset.prod_bij (fun s hs => ⟨s, (Finset.mem_erase.mp hs).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro s₁ _ s₂ _ h; exact congrArg Subtype.val h
          · intro ⟨s, hs⟩ _; exact ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩
          · intro s hs; simp [e, (Finset.mem_erase.mp hs).1]
      simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
      have hone : ∑ a : Bool, biasedBit γ h0 h1 a = 1 := by
        simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
      simp only [hone, Finset.prod_const_one, mul_one]
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hcoord.symm

private theorem isKWiseBiased_biasedProduct (n k : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    IsKWiseBiased (biasedProduct n γ h0 h1) ∅ k γ h0 h1 :=
  fun S _ _ => marginal_biasedProduct h0 h1 S

private theorem coordMarginal_of_isKWiseBiased {n k : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {D : PMF (BitString n)} (hD : IsKWiseBiased D ∅ k γ h0 h1)
    (i : Fin n) : coordMarginal D i = biasedBit γ h0 h1 := by
  have hm := hD {i} (Finset.disjoint_empty_right _) (by simpa using hk)
  ext b
  have h1' := congrArg (fun Q : PMF (↥({i} : Finset (Fin n)) → Bool) => Q (fun _ => b)) hm
  rw [pi_apply] at h1'
  have hprod : (∏ _j : ({i} : Finset (Fin n)), biasedBit γ h0 h1 b) = biasedBit γ h0 h1 b := by
    simp
  rw [hprod] at h1'
  rw [← h1', coordMarginal_apply, marginal_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hiff : (b = x i) ↔
    ((fun _ : ({i} : Finset (Fin n)) => b) = ({i} : Finset (Fin n)).restrict x) := by
    constructor
    · intro h; ext ⟨j, hj⟩
      have hj' : j = i := Finset.mem_singleton.mp hj
      subst hj'; exact h
    · intro h
      have := congrFun h ⟨i, Finset.mem_singleton_self i⟩
      simpa [Finset.restrict] using this
  by_cases h₁ : b = x i
  · rw [ite_eq_left h₁, ite_eq_left (hiff.mp h₁)]
  · rw [ite_eq_right h₁, ite_eq_right (fun h₂ => h₁ (hiff.mpr h₂))]

/-- If `D` is `k`-wise `U_γ`-biased and `P : ℝ[X]` has degree `≤ k`, then `𝔼_D[P(a |x| + b)] =
𝔼_{U_γ^n}[P(a |x| + b)]`. -/
private theorem kWiseBiased_poly_eval_eq {n k : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {D : PMF (BitString n)} (hD : IsKWiseBiased D ∅ k γ h0 h1)
    (P : ℝ[X]) (hdeg : P.natDegree ≤ k) (a b : ℝ) :
    ∑ x : BitString n, (D x).toReal * P.eval (a * (weight x : ℝ) + b) =
      ∑ x : BitString n, (biasedProduct n γ h0 h1 x).toReal * P.eval (a * (weight x : ℝ) + b) := by
  classical
  -- First prove for every monomial `j ≤ k` that `𝔼_D[(weight x)^j] = 𝔼_U[(weight x)^j]`.
  have hpow_eq : ∀ j : ℕ, j ≤ k →
      ∑ x : BitString n, (D x).toReal * (weight x : ℝ) ^ j =
        ∑ x : BitString n, (biasedProduct n γ h0 h1 x).toReal * (weight x : ℝ) ^ j := by
    intro j hjk
    have hexp : ∀ x : BitString n,
        (weight x : ℝ) ^ j = ∑ f : Fin j → Fin n, ∏ r : Fin j, if x (f r) then (1 : ℝ) else 0 := by
      intro x
      have hw : (weight x : ℝ) = ∑ i : Fin n, if x i then (1 : ℝ) else 0 := by
        rw [weight_eq_sum_toNat]
        push_cast
        refine Finset.sum_congr rfl (fun i _ => by cases x i <;> simp)
      rw [hw]
      simpa using Fintype.sum_pow (fun i : Fin n => if x i then (1 : ℝ) else 0) j
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl (fun f _ => ?_)
    let S : Finset (Fin n) := Finset.univ.image f
    have hScard : S.card ≤ k := le_trans Finset.card_image_le (by simpa using hjk)
    have hmarg : marginal D S = marginal (biasedProduct n γ h0 h1) S := by
      rw [hD S (Finset.disjoint_empty_right S) hScard, marginal_biasedProduct h0 h1 S]
    let g : (S → Bool) → ℝ := fun y =>
      ∏ r : Fin j, if y ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩ then (1 : ℝ) else 0
    have hpush : ∀ R : PMF (BitString n),
        ∑ x : BitString n, (R x).toReal * ∏ r : Fin j, (if x (f r) then (1 : ℝ) else 0) =
        ∑ y : S → Bool, (marginal R S y).toReal * g y := by
      intro R
      rw [← Finset.sum_fiberwise_of_maps_to (g := S.restrict) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hm : (marginal R S y).toReal =
          ∑ x ∈ Finset.univ.filter (fun x : BitString n => S.restrict x = y), (R x).toReal := by
        rw [marginal_apply,
          ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
          Finset.sum_filter]
        congr 1; ext x
        by_cases h : S.restrict x = y <;> simp [h, Ne.symm]
      rw [hm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hrest : S.restrict x = y := (Finset.mem_filter.mp hx).2
      congr 1
      simp only [g]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      have hpt : y ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩ = x (f r) := by
        rw [← hrest]; rfl
      rw [hpt]
    rw [hpush D, hpush (biasedProduct n γ h0 h1), hmarg]
  -- Compose `Q = P.comp (C a * X + C b)` with `Q.natDegree ≤ P.natDegree ≤ k`.
  let Q : ℝ[X] := P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)
  have hQ_eval : ∀ x : BitString n, P.eval (a * (weight x : ℝ) + b) = Q.eval (weight x : ℝ) := by
    intro x; simp [Q]
  have hQ_deg : Q.natDegree ≤ k := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      simp
    calc
      P.natDegree * (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree
          ≤ k * 1 := Nat.mul_le_mul hdeg hlin
      _ = k := mul_one k
  simp_rw [hQ_eval, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjk : j ≤ k := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hQ_deg
  have hpull : ∀ R : PMF (BitString n),
      ∑ x : BitString n, (R x).toReal * (Q.coeff j * (weight x : ℝ) ^ j) =
      Q.coeff j * ∑ x : BitString n, (R x).toReal * (weight x : ℝ) ^ j := by
    intro R; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hpull D, hpull (biasedProduct n γ h0 h1), hpow_eq j hjk]

/-- Moment bound for `biasedProduct n γ`: for even `s` with `4 ≤ s`, `2s ≤ k`, and
`B = 320 √(k n)`, `𝔼_{U_γ^n}[(16 |weight x - γ n| / B)^s] ≤ 2 * (1/2)^s`. -/
private theorem biasedProduct_scaled_moment_le {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs4 : 4 ≤ s) (hsk : 2 * s ≤ k) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    let B : ℝ := 320 * Real.sqrt ((k : ℝ) * (n : ℝ))
    ∑ x : BitString n, (biasedProduct n γ h0 h1 x).toReal *
        (16 * |(weight x : ℝ) - (n : ℝ) * γ| / B) ^ s ≤ 2 * (1 / 2 : ℝ) ^ s := by
  classical
  intro B
  set U := biasedProduct n γ h0 h1
  set M : ℝ := 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) with hM_def
  have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr hkn_pos
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hsq : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hkn_pos.le]; linarith
    dsimp only [M]; linarith
  let W : BitString n → ℝ := fun x => |(weight x : ℝ) - (n : ℝ) * γ|
  -- Every `x` has `W x < 2^n * M`.
  have hW_lt : ∀ x : BitString n, W x < (2 : ℝ) ^ n * M := by
    intro x
    have hw_le : (weight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast weight_le_length x
    have hW_le : W x ≤ (n : ℝ) := by
      dsimp only [W]
      rw [abs_le]
      constructor <;> nlinarith
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    nlinarith
  -- Tail probability bound on `W` via `kWise_moment_tail_bound` with exponent `2s`.
  have htail_U : ∀ t : ℝ, 0 < t →
      (U.toOuterMeasure {x | t ≤ W x}).toReal ≤
        2 * (((n : ℝ) * ((2 * s : ℕ) : ℝ)) / t ^ 2) ^ s := by
    intro t ht
    let X : ∀ _i : Fin n, Bool → ℝ := fun _ b => if b then 1 else 0
    have hX : ∀ (i : Fin n) (b : Bool), X i b ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b; cases b <;> simp [X]
    have hInd : IsKWiseIndep U (2 * s) :=
      isKWiseIndep_of_isKWiseBiased h0 h1 (isKWiseBiased_biasedProduct n (2 * s) h0 h1) le_rfl
    have hμ : ∀ i : Fin n, ∑ b : Bool, (coordMarginal U i b).toReal * X i b = γ := by
      intro i
      have hcm := coordMarginal_of_isKWiseBiased (k := 1) le_rfl h0 h1
        (isKWiseBiased_biasedProduct n 1 h0 h1) i
      rw [hcm, Fintype.sum_bool]
      simp [biasedBit_apply_toReal, X]
    have hset : {x : BitString n | t ≤ W x} =
        {x : BitString n | t ≤ |(∑ i : Fin n, X i (x i)) -
          ∑ i : Fin n, ∑ b : Bool, (coordMarginal U i b).toReal * X i b|} := by
      ext x
      simp only [Set.mem_ofPred_eq, W, hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hw : (weight x : ℝ) = ∑ i : Fin n, X i (x i) := by
        rw [weight_eq_sum_toNat]
        push_cast
        refine Finset.sum_congr rfl (fun i _ => by cases x i <;> simp [X])
      rw [hw]
    rw [hset]
    have hkb := kWise_moment_tail_bound (k := 2 * s) (by omega) ⟨s, by omega⟩ U hInd X hX ht
    have hdiv2 : 2 * s / 2 = s := by omega
    rw [hdiv2] at hkb
    have hBR : bellareRompelConst (2 * s) ≤ 2 :=
      le_trans (bellareRompelConst_le (by omega)) (by norm_num)
    exact le_trans hkb (mul_le_mul_of_nonneg_right hBR (by positivity))
  -- Split `BitString n` into `{W x < M}` and shells `{2^j M ≤ W x < 2^(j+1) M}` for `j < n`.
  let bulk : Finset (BitString n) := Finset.univ.filter (fun x => W x < M)
  let shell : ℕ → Finset (BitString n) := fun j =>
    Finset.univ.filter (fun x => (2 : ℝ) ^ j * M ≤ W x ∧ W x < (2 : ℝ) ^ (j + 1) * M)
  have hpoint_le : ∀ x : BitString n,
      (U x).toReal * (16 * W x / B) ^ s ≤
      (if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0) +
      ∑ j ∈ Finset.range n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0 := by
    intro x
    by_cases hlt : W x < M
    · have hmem : x ∈ bulk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have h1 : 16 * W x / B ≤ 1 / 2 := by
        dsimp only [B, M] at *
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hterm : (U x).toReal * (16 * W x / B) ^ s ≤ (U x).toReal * (1 / 2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 s) ENNReal.toReal_nonneg
      have hnn : 0 ≤ ∑ j ∈ Finset.range n,
          if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0 :=
        Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
      simp only [hmem, ↓reduceIte]
      linarith
    · push Not at hlt
      -- Find `j < n` with `2^j * M ≤ W x < 2^(j+1) * M`.
      have hex : ∃ j ∈ Finset.range n, x ∈ shell j := by
        let q : ℕ := Nat.floor (W x / M)
        have hq1 : 1 ≤ q := (Nat.le_floor_iff (by positivity)).mpr (by
          simpa using (one_le_div hM_pos).mpr hlt)
        let j : ℕ := Nat.log 2 q
        have hj_lb : (2 : ℝ) ^ j ≤ (q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hj_ub : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
          have : q + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) q
          exact_mod_cast this
        have hq_le : (q : ℝ) ≤ W x / M := Nat.floor_le (by positivity)
        have hq_gt : W x / M < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlb : (2 : ℝ) ^ j * M ≤ W x := by
          have h1 : (2 : ℝ) ^ j ≤ W x / M := le_trans hj_lb hq_le
          exact (le_div_iff₀ hM_pos).mp h1
        have hub : W x < (2 : ℝ) ^ (j + 1) * M := by
          have h1 : W x / M < (2 : ℝ) ^ (j + 1) := lt_of_lt_of_le hq_gt hj_ub
          exact (div_lt_iff₀ hM_pos).mp h1
        have hj_lt : j < n := by
          by_contra hge
          push Not at hge
          have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hge
          have : (2 : ℝ) ^ n * M ≤ W x := le_trans (mul_le_mul_of_nonneg_right hpow hM_pos.le) hlb
          linarith [hW_lt x]
        exact ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlb, hub⟩⟩
      obtain ⟨j₀, hj₀_mem, hj₀_sh⟩ := hex
      have hW_ub : W x < (2 : ℝ) ^ (j₀ + 1) * M := (Finset.mem_filter.mp hj₀_sh).2.2
      have hscale : 16 * W x / B ≤ (2 : ℝ) ^ j₀ := by
        have hB_eq : B = 32 * M := by dsimp only [B, M]; ring
        rw [hB_eq, div_le_iff₀ (by positivity)]
        have hpow : (2 : ℝ) ^ (j₀ + 1) = 2 * (2 : ℝ) ^ j₀ := by rw [pow_succ, mul_comm]
        nlinarith
      have hterm : (U x).toReal * (16 * W x / B) ^ s ≤ (U x).toReal * ((2 : ℝ) ^ j₀) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale s) ENNReal.toReal_nonneg
      have hsingle : (if x ∈ shell j₀ then (U x).toReal * ((2 : ℝ) ^ j₀) ^ s else 0) ≤
          ∑ j ∈ Finset.range n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0 :=
        Finset.single_le_sum (f :=
          fun j => if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0)
          (fun j _ => by split_ifs <;> positivity) hj₀_mem
      simp only [hj₀_sh, ↓reduceIte] at hsingle
      have hnn_bulk : 0 ≤ if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0 := by
        split_ifs <;> positivity
      linarith
  -- Sum over `x : BitString n`.
  have hsum_le :
      ∑ x : BitString n, (U x).toReal * (16 * W x / B) ^ s ≤
      (∑ x : BitString n, if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0) +
      ∑ j ∈ Finset.range n,
        (∑ x : BitString n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0) := by
    calc
      ∑ x : BitString n, (U x).toReal * (16 * W x / B) ^ s
          ≤ ∑ x : BitString n,
              ((if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0) +
               ∑ j ∈ Finset.range n,
                 if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0) :=
            Finset.sum_le_sum (fun x _ => hpoint_le x)
      _ = (∑ x : BitString n, if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0) +
          ∑ x : BitString n, ∑ j ∈ Finset.range n,
            if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0 := Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_comm]
  -- Bound the bulk sum by `(1/2)^s`.
  have hbulk_le : (∑ x : BitString n, if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0) ≤
      (1 / 2 : ℝ) ^ s := by
    calc
      ∑ x : BitString n, (if x ∈ bulk then (U x).toReal * (1 / 2 : ℝ) ^ s else 0)
          ≤ ∑ x : BitString n, (U x).toReal * (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum (fun x _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg ENNReal.toReal_nonneg (by positivity))
      _ = (∑ x : BitString n, (U x).toReal) * (1 / 2 : ℝ) ^ s := by rw [← Finset.sum_mul]
      _ = (1 / 2 : ℝ) ^ s := by rw [pmf_sum_toReal U, one_mul]
  -- Bound each shell `j` by `2 * (1 / 100)^s * (1 / 2)^j`.
  have hshell_le : ∀ j ∈ Finset.range n,
      (∑ x : BitString n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0) ≤
        2 * (1 / 100 : ℝ) ^ s * (1 / 2 : ℝ) ^ j := by
    intro j _
    have hprob : ∑ x : BitString n, (if x ∈ shell j then (U x).toReal else 0) ≤
        (U.toOuterMeasure {x | (2 : ℝ) ^ j * M ≤ W x}).toReal := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases hx : x ∈ shell j
      · have hmem : x ∈ ({x | (2 : ℝ) ^ j * M ≤ W x} : Set (BitString n)) :=
          (Finset.mem_filter.mp hx).2.1
        simp [hx, hmem]
      · simp only [hx, ↓reduceIte]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hpull : (∑ x : BitString n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0) =
        (∑ x : BitString n, if x ∈ shell j then (U x).toReal else 0) * ((2 : ℝ) ^ j) ^ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
    rw [hpull]
    have htail_j := htail_U ((2 : ℝ) ^ j * M) (by positivity)
    have hfrac : ((n : ℝ) * ((2 * s : ℕ) : ℝ)) / ((2 : ℝ) ^ j * M) ^ 2 * (2 : ℝ) ^ j ≤
        (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ j := by
      have h2s_le : ((2 * s : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
      have hMsq : M ^ 2 = 100 * ((k : ℝ) * (n : ℝ)) := by
        dsimp only [M]; rw [mul_pow, Real.sq_sqrt hkn_pos.le]; ring
      have hrew : ((n : ℝ) * ((2 * s : ℕ) : ℝ)) / ((2 : ℝ) ^ j * M) ^ 2 * (2 : ℝ) ^ j =
          (((2 * s : ℕ) : ℝ) / (k : ℝ)) * (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [mul_pow, hMsq, one_div_pow]
        have hpow_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hrew]
      have hratio : ((2 * s : ℕ) : ℝ) / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h2s_le
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
    have hpow_j : (((n : ℝ) * ((2 * s : ℕ) : ℝ)) / ((2 : ℝ) ^ j * M) ^ 2) ^ s *
        ((2 : ℝ) ^ j) ^ s ≤ (1 / 100 : ℝ) ^ s * (1 / 2 : ℝ) ^ j := by
      rw [← mul_pow]
      have h1 : (((n : ℝ) * ((2 * s : ℕ) : ℝ)) / ((2 : ℝ) ^ j * M) ^ 2 * (2 : ℝ) ^ j) ^ s ≤
          ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ j) ^ s :=
        pow_le_pow_left₀ (by positivity) hfrac s
      rw [mul_pow (1 / 100 : ℝ)] at h1
      have h2 : ((1 / 2 : ℝ) ^ j) ^ s ≤ (1 / 2 : ℝ) ^ j := by
        have hle1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        simpa [pow_one] using pow_le_pow_of_le_one (by positivity) hle1 (by omega : 1 ≤ s)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc
      (∑ x : BitString n, if x ∈ shell j then (U x).toReal else 0) * ((2 : ℝ) ^ j) ^ s
          ≤ (2 * (((n : ℝ) * ((2 * s : ℕ) : ℝ)) / ((2 : ℝ) ^ j * M) ^ 2) ^ s) *
              ((2 : ℝ) ^ j) ^ s :=
            mul_le_mul_of_nonneg_right (le_trans hprob htail_j) (by positivity)
      _ = 2 * ((((n : ℝ) * ((2 * s : ℕ) : ℝ)) / ((2 : ℝ) ^ j * M) ^ 2) ^ s *
              ((2 : ℝ) ^ j) ^ s) := by ring
      _ ≤ 2 * ((1 / 100 : ℝ) ^ s * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hpow_j (by norm_num)
      _ = 2 * (1 / 100 : ℝ) ^ s * (1 / 2 : ℝ) ^ j := by ring
  -- Sum the geometric series over `j ∈ range n`.
  have hgeom : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hrew : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ n) := by ring
    linarith
  have hshells_le : (∑ j ∈ Finset.range n,
        ∑ x : BitString n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0) ≤
      (1 / 2 : ℝ) ^ s := by
    calc
      (∑ j ∈ Finset.range n,
          ∑ x : BitString n, if x ∈ shell j then (U x).toReal * ((2 : ℝ) ^ j) ^ s else 0)
          ≤ ∑ j ∈ Finset.range n, 2 * (1 / 100 : ℝ) ^ s * (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum hshell_le
      _ = 2 * (1 / 100 : ℝ) ^ s * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
      _ ≤ 2 * (1 / 100 : ℝ) ^ s * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * (1 / 100 : ℝ) ^ s := by ring
      _ ≤ (1 / 2 : ℝ) ^ s := by
            have h4 : (4 : ℝ) ≤ (50 : ℝ) ^ s := by
              have h1 : (50 : ℝ) ^ 1 ≤ (50 : ℝ) ^ s :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              linarith [pow_one (50 : ℝ)]
            have hrew : (1 / 2 : ℝ) ^ s = (50 : ℝ) ^ s * (1 / 100 : ℝ) ^ s := by
              rw [← mul_pow]; norm_num
            rw [hrew]
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

/-! ### Elementary logarithmic and probability helpers -/

private theorem logb_two_le_four_mul_sqrt {k : ℕ} (hk : 1 ≤ k) :
    Real.logb 2 (k : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog_sq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
    rw [Real.log_sqrt hk_pos.le]; ring
  have hlog_le : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [this]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  rw [Real.logb, hlog_sq]
  have hnum : 2 * Real.log (Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (k : ℝ) := by linarith
  have hdiv : 2 * Real.sqrt (k : ℝ) / Real.log 2 ≤ 2 * Real.sqrt (k : ℝ) / (1 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_ge
  have hdiv2 : 2 * Real.log (Real.sqrt (k : ℝ)) / Real.log 2 ≤
      2 * Real.sqrt (k : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right hnum (by linarith)
  linarith

private theorem event_prob_toReal_eq_sum {n : ℕ} (P : PMF (BitString n)) (E : Set (BitString n))
    [DecidablePred (· ∈ E)] :
    (P.toOuterMeasure E).toReal =
      ∑ x : BitString n, (P x).toReal * (if x ∈ E then (1 : ℝ) else 0) := by
  classical
  rw [toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x ∈ E <;> simp [hx]

private theorem binPMF_Icc_weight_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {a b : ℝ} (hab : a < b) :
    ((biasedProduct n γ h0.le h1.le).toOuterMeasure
      {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ b}).toReal ≤
      4 * ((Int.ceil (b - a) : ℤ) : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
  classical
  have heq : ((biasedProduct n γ h0.le h1.le).toOuterMeasure
        {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ b}).toReal =
      ((binPMF n γ h0.le h1.le).toOuterMeasure
        {j : Fin (n + 1) | a ≤ (j : ℝ) ∧ (j : ℝ) ≤ b}).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    rw [← Finset.sum_fiberwise_of_maps_to (g := weightFin) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hbin : (binPMF n γ h0.le h1.le j).toReal =
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = j),
          (biasedProduct n γ h0.le h1.le x).toReal := by
      rw [binPMF_apply_sum,
        ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
        Finset.sum_filter]
      congr 1; ext x
      by_cases h : weightFin x = j <;> simp [h, Ne.symm]
    by_cases hj : a ≤ (j : ℝ) ∧ (j : ℝ) ≤ b
    · have hmem : j ∈ ({j : Fin (n + 1) | a ≤ (j : ℝ) ∧ (j : ℝ) ≤ b} : Set (Fin (n + 1))) := hj
      simp only [hmem, ↓reduceIte, hbin]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hwx : (weight x : ℝ) = (j : ℝ) := by
        exact_mod_cast congrArg Fin.val (Finset.mem_filter.mp hx).2
      have hxmem : x ∈ ({x : BitString n | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ b} :
          Set (BitString n)) := by
        simpa [hwx] using hj
      simp [hxmem]
    · have hnot : j ∉ ({j : Fin (n + 1) | a ≤ (j : ℝ) ∧ (j : ℝ) ≤ b} : Set (Fin (n + 1))) := hj
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hwx : (weight x : ℝ) = (j : ℝ) := by
        exact_mod_cast congrArg Fin.val (Finset.mem_filter.mp hx).2
      have hxnot : x ∉ ({x : BitString n | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ b} :
          Set (BitString n)) := by
        simpa [hwx] using hj
      simp [hxnot]
  rw [heq]
  exact binPMF_Icc_le hn h0 h1 hab

/-! ### Main theorem: `lem:biased_kol_dist` and boundary witness -/

/-- Far-threshold case of `lem_biased_kol_dist`: when `|t - n γ| > 10 √(k n)` and `k ≥ 4`,
the Kolmogorov distance is at most `2 / k`. -/
private theorem lem_biased_kol_dist_far {n k : ℕ} (hk4 : 4 ≤ k) (hn1 : 1 ≤ n)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (D : PMF (BitString n)) (hD : IsKWiseBiased D ∅ k γ h0 h1)
    {t : ℝ} (ht_far : 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) < |t - (n : ℝ) * γ|) :
    |(D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      ((biasedProduct n γ h0 h1).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal| ≤
      2 / (k : ℝ) := by
  classical
  set U := biasedProduct n γ h0 h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let ke : ℕ := 2 * (k / 2)
  have hke_le : ke ≤ k := by omega
  have hke4 : 4 ≤ ke := by omega
  have htail_both : ∀ R : PMF (BitString n), IsKWiseBiased R ∅ k γ h0 h1 →
      (R.toOuterMeasure {x | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
        |(weight x : ℝ) - (n : ℝ) * γ|}).toReal ≤ 2 / (k : ℝ) := by
    intro R hR
    let X : ∀ _i : Fin n, Bool → ℝ := fun _ b => if b then 1 else 0
    have hX : ∀ (i : Fin n) (b : Bool), X i b ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b; cases b <;> simp [X]
    have hInd : IsKWiseIndep R ke := isKWiseIndep_of_isKWiseBiased h0 h1 hR hke_le
    have hμ : ∀ i : Fin n, ∑ b : Bool, (coordMarginal R i b).toReal * X i b = γ := by
      intro i
      rw [coordMarginal_of_isKWiseBiased (by omega) h0 h1 hR i, Fintype.sum_bool]
      simp [biasedBit_apply_toReal, X]
    have hset : {x : BitString n | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
          |(weight x : ℝ) - (n : ℝ) * γ|} =
        {x : BitString n | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
          |(∑ i : Fin n, X i (x i)) -
            ∑ i : Fin n, ∑ b : Bool, (coordMarginal R i b).toReal * X i b|} := by
      ext x
      simp only [Set.mem_ofPred_eq, hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hw : (weight x : ℝ) = ∑ i : Fin n, X i (x i) := by
        rw [weight_eq_sum_toNat]; push_cast
        refine Finset.sum_congr rfl (fun i _ => by cases x i <;> simp [X])
      rw [hw]
    rw [hset]
    have hkb := kWise_moment_tail_bound (k := ke) hke4 ⟨k / 2, by omega⟩ R hInd X hX
      (by positivity : (0 : ℝ) < 10 * Real.sqrt ((k : ℝ) * (n : ℝ)))
    refine le_trans hkb ?_
    have hBR : bellareRompelConst ke ≤ 2 :=
      le_trans (bellareRompelConst_le hke4) (by norm_num)
    have hbase : ((n : ℝ) * (ke : ℝ)) / (10 * Real.sqrt ((k : ℝ) * (n : ℝ))) ^ 2 ≤ 1 / 100 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hke_r : (ke : ℝ) ≤ (k : ℝ) := by exact_mod_cast hke_le
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hpow : (((n : ℝ) * (ke : ℝ)) / (10 * Real.sqrt ((k : ℝ) * (n : ℝ))) ^ 2) ^ (ke / 2) ≤
        (1 / 100 : ℝ) ^ (ke / 2) :=
      pow_le_pow_left₀ (by positivity) hbase (ke / 2)
    have h100_le : (1 / 100 : ℝ) ^ (ke / 2) ≤ 1 / (k : ℝ) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) hk_pos]
      have h2 : (ke / 2 : ℕ) < (2 : ℕ) ^ (ke / 2) := Nat.lt_two_pow_self
      have h2k : k ≤ 2 * (ke / 2) + 1 := by omega
      have h4 : (2 : ℕ) ^ (ke / 2) * 4 ≤ (100 : ℕ) ^ (ke / 2) := by
        have h50 : (4 : ℕ) ≤ 50 ^ (ke / 2) :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ ke / 2))
        calc
          2 ^ (ke / 2) * 4 ≤ 2 ^ (ke / 2) * 50 ^ (ke / 2) := Nat.mul_le_mul_left _ h50
          _ = 100 ^ (ke / 2) := by rw [← Nat.mul_pow]
      have hk_le_nat : k ≤ 100 ^ (ke / 2) := by omega
      exact_mod_cast hk_le_nat
    calc
      bellareRompelConst ke *
          (((n : ℝ) * (ke : ℝ)) / (10 * Real.sqrt ((k : ℝ) * (n : ℝ))) ^ 2) ^ (ke / 2)
          ≤ 2 * (1 / 100 : ℝ) ^ (ke / 2) := mul_le_mul hBR hpow (by positivity) (by norm_num)
      _ ≤ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left h100_le (by norm_num)
      _ = 2 / (k : ℝ) := by ring
  have hD_tail := htail_both D hD
  have hU_tail := htail_both U (isKWiseBiased_biasedProduct n k h0 h1)
  rcases le_or_gt ((n : ℝ) * γ) t with ht_hi | ht_lo
  · have hsub_gt : 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) < t - (n : ℝ) * γ := by
      rwa [abs_of_nonneg (sub_nonneg.mpr ht_hi)] at ht_far
    have hmono : ∀ R : PMF (BitString n),
        (R.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤
        (R.toOuterMeasure {x | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
          |(weight x : ℝ) - (n : ℝ) * γ|}).toReal := by
      intro R
      rw [event_prob_toReal_eq_sum, event_prob_toReal_eq_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases hx : t ≤ (weight x : ℝ)
      · have hx2 : 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ |(weight x : ℝ) - (n : ℝ) * γ| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hmem1 : x ∈ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) := hx
        have hmem2 : x ∈ ({x | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
            |(weight x : ℝ) - (n : ℝ) * γ|} : Set (BitString n)) := hx2
        rw [ite_eq_left hmem1, ite_eq_left hmem2]
      · have hnot1 : x ∉ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) := hx
        rw [ite_eq_right hnot1, mul_zero]
        split_ifs <;> positivity
    have hd_le := le_trans (hmono D) hD_tail
    have hu_le := le_trans (hmono U) hU_tail
    have hd_nn : 0 ≤ (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := ENNReal.toReal_nonneg
    have hu_nn : 0 ≤ (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  · have hsub_gt : 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) < (n : ℝ) * γ - t := by
      have := abs_of_neg (sub_neg.mpr ht_lo)
      rw [this] at ht_far
      linarith
    have hcomp : ∀ R : PMF (BitString n),
        1 - (R.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal =
        (R.toOuterMeasure {x | (weight x : ℝ) < t}).toReal := by
      intro R
      rw [event_prob_toReal_eq_sum, event_prob_toReal_eq_sum]
      conv_lhs => arg 1; rw [← pmf_sum_toReal R]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : t ≤ (weight x : ℝ)
      · have hmem1 : x ∈ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) := hx
        have hnot2 : x ∉ ({x | (weight x : ℝ) < t} : Set (BitString n)) := not_lt.mpr hx
        rw [ite_eq_left hmem1, ite_eq_right hnot2]; ring
      · have hnot1 : x ∉ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) := hx
        have hmem2 : x ∈ ({x | (weight x : ℝ) < t} : Set (BitString n)) := not_le.mp hx
        rw [ite_eq_right hnot1, ite_eq_left hmem2]; ring
    have hmono : ∀ R : PMF (BitString n),
        (R.toOuterMeasure {x | (weight x : ℝ) < t}).toReal ≤
        (R.toOuterMeasure {x | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
          |(weight x : ℝ) - (n : ℝ) * γ|}).toReal := by
      intro R
      rw [event_prob_toReal_eq_sum, event_prob_toReal_eq_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases hx : (weight x : ℝ) < t
      · have hx2 : 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ |(weight x : ℝ) - (n : ℝ) * γ| := by
          rw [abs_of_neg (by linarith)]; linarith
        have hmem1 : x ∈ ({x | (weight x : ℝ) < t} : Set (BitString n)) := hx
        have hmem2 : x ∈ ({x | 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤
            |(weight x : ℝ) - (n : ℝ) * γ|} : Set (BitString n)) := hx2
        rw [ite_eq_left hmem1, ite_eq_left hmem2]
      · have hnot1 : x ∉ ({x | (weight x : ℝ) < t} : Set (BitString n)) := hx
        rw [ite_eq_right hnot1, mul_zero]
        split_ifs <;> positivity
    have hd_le := le_trans (hmono D) hD_tail
    have hu_le := le_trans (hmono U) hU_tail
    have hd_nn : 0 ≤ (D.toOuterMeasure {x | (weight x : ℝ) < t}).toReal := ENNReal.toReal_nonneg
    have hu_nn : 0 ≤ (U.toOuterMeasure {x | (weight x : ℝ) < t}).toReal := ENNReal.toReal_nonneg
    have hdiff : (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
        (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal =
        (U.toOuterMeasure {x | (weight x : ℝ) < t}).toReal -
        (D.toOuterMeasure {x | (weight x : ℝ) < t}).toReal := by
      linarith [hcomp D, hcomp U]
    rw [hdiff, abs_le]; constructor <;> linarith

/-- Binomial transition-window mass bound used in `lem_biased_kol_dist_near`. -/
private theorem biasedProduct_window_le {n k m r : ℕ}
    (hk_small : 4000000 ≤ k) (hnk : k < n) (hm3 : 3 ≤ m)
    (hm_ub_log : (m : ℝ) ≤ 4 * Real.logb 2 (k : ℝ))
    (hr_def : r = k / (16 * m)) (hr24 : 24 ≤ r)
    (hr_lb : (k : ℝ) / (32 * (m : ℝ)) ≤ (r : ℝ))
    {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (a b : ℝ)
    (hba : b - a = 2 * (6 / (r : ℝ)) * (320 * Real.sqrt ((k : ℝ) * (n : ℝ)))) :
    ((biasedProduct n γ h0.le h1.le).toOuterMeasure
      {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ b}).toReal ≤
      9000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hmin_pos : 0 < min γ (1 - γ) := lt_min h0 (sub_pos.mpr h1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let η : ℝ := 6 / (r : ℝ)
  let B : ℝ := 320 * Real.sqrt ((k : ℝ) * (n : ℝ))
  have h2ηB_ge1 : (1 : ℝ) ≤ 2 * η * B := by
    have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by
      rw [hr_def]; exact_mod_cast Nat.div_le_self k (16 * m)
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
      rw [Real.le_sqrt hk_pos.le (by positivity)]
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk.le
      nlinarith only [hk_pos, this]
    dsimp only [η, B]
    have h1' : 2 * (6 / (r : ℝ)) * (320 * Real.sqrt ((k : ℝ) * (n : ℝ))) =
        3840 * (Real.sqrt ((k : ℝ) * (n : ℝ)) / (r : ℝ)) := by ring
    rw [h1']
    have h2' : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) / (r : ℝ) := by
      rw [one_le_div hr_pos]; linarith
    linarith
  have hab : a < b := by change b - a = 2 * η * B at hba; linarith
  have hbin := binPMF_Icc_weight_le hn1 h0 h1 hab
  refine le_trans hbin ?_
  change b - a = 2 * η * B at hba
  rw [hba]
  have hceil_le : ((Int.ceil (2 * η * B) : ℤ) : ℝ) ≤ 4 * η * B := by
    have hlt : ((Int.ceil (2 * η * B) : ℤ) : ℝ) < 2 * η * B + 1 := Int.ceil_lt_add_one _
    linarith
  have h4ηB_le : 4 * (4 * η * B) ≤ 4000000 * Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) /
      Real.sqrt (k : ℝ) := by
    dsimp only [η, B]
    have hinv_r : 1 / (r : ℝ) ≤ 32 * (m : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hr_pos hk_pos]
      have := mul_le_mul_of_nonneg_right hr_lb (show (0 : ℝ) ≤ 32 * (m : ℝ) by positivity)
      have hsimpl : (k : ℝ) / (32 * (m : ℝ)) * (32 * (m : ℝ)) = (k : ℝ) := by field_simp
      linarith
    have hsqrt_kn : Real.sqrt ((k : ℝ) * (n : ℝ)) = Real.sqrt (k : ℝ) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul hk_pos.le (n : ℝ)
    have hrew : 4 * (4 * (6 / (r : ℝ)) * (320 * Real.sqrt ((k : ℝ) * (n : ℝ)))) =
        30720 * Real.sqrt (k : ℝ) * Real.sqrt (n : ℝ) * (1 / (r : ℝ)) := by
      rw [hsqrt_kn]; ring
    rw [hrew]
    calc
      30720 * Real.sqrt (k : ℝ) * Real.sqrt (n : ℝ) * (1 / (r : ℝ))
          ≤ 30720 * Real.sqrt (k : ℝ) * Real.sqrt (n : ℝ) * (32 * (m : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_r (by positivity)
      _ = 983040 * (m : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ) := by
            field_simp
            rw [Real.sq_sqrt hk_pos.le]
            ring
      _ ≤ 983040 * (4 * Real.logb 2 (k : ℝ)) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_ub_log (by norm_num))
                (Real.sqrt_nonneg _))
              hsqrt_k_pos.le
      _ ≤ 4000000 * Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ) := by
            have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
              Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
            have hnn : 0 ≤ Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ) := by
              positivity
            have hrew1 : 983040 * (4 * Real.logb 2 (k : ℝ)) * Real.sqrt (n : ℝ) /
                  Real.sqrt (k : ℝ) =
                3932160 * (Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) := by
              ring
            have hrew2 : 4000000 * Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ) =
                4000000 * (Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) := by
              ring
            rw [hrew1, hrew2]; linarith only [hnn]
  have hγ_lb : min γ (1 - γ) / 2 ≤ γ * (1 - γ) := by
    rcases le_total γ (1 - γ) with hle | hle
    · rw [min_eq_left hle]; nlinarith only [hle, h0, h1]
    · rw [min_eq_right hle]; nlinarith only [hle, h0, h1]
  have hsqrt_γ_lb : Real.sqrt (min γ (1 - γ)) * Real.sqrt (n : ℝ) / 2 ≤
      Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
    have h1' : (min γ (1 - γ) / 4) * (n : ℝ) ≤ γ * (1 - γ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hγ_lb, hmin_pos]) hn_pos.le
    have h2' := Real.sqrt_le_sqrt h1'
    have h3' : Real.sqrt ((min γ (1 - γ) / 4) * (n : ℝ)) =
        Real.sqrt (min γ (1 - γ)) * Real.sqrt (n : ℝ) / 2 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div hmin_pos.le,
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    linarith only [h2', h3']
  have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
  calc
    4 * ((Int.ceil (2 * η * B) : ℤ) : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ))
        ≤ (4 * (4 * η * B)) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hceil_le (by norm_num))
            (Real.sqrt_nonneg _)
    _ ≤ (4000000 * Real.logb 2 (k : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) /
          (Real.sqrt (min γ (1 - γ)) * Real.sqrt (n : ℝ) / 2) :=
        div_le_div₀ (by positivity) h4ηB_le (by positivity) hsqrt_γ_lb
    _ = 8000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp
        ring
    _ ≤ 9000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
        have hnn : 0 ≤ Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
          positivity
        have h1' : 8000000 * Real.logb 2 (k : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) =
            8000000 * (Real.logb 2 (k : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)))) := by ring
        have h2' : 9000000 * Real.logb 2 (k : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) =
            9000000 * (Real.logb 2 (k : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)))) := by ring
        linarith only [h1', h2', hnn]

/-- Near-threshold case of `lem_biased_kol_dist`: `k ≥ 4000000`, `k < n`,
`|t - n γ| ≤ 10 √(k n)`. -/
private theorem lem_biased_kol_dist_near {n k : ℕ}
    (hk_small : 4000000 ≤ k) (hnk : k < n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (D : PMF (BitString n)) (hD : IsKWiseBiased D ∅ k γ h0.le h1.le)
    {t : ℝ} (ht_far : |t - (n : ℝ) * γ| ≤ 10 * Real.sqrt ((k : ℝ) * (n : ℝ))) :
    |(D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      ((biasedProduct n γ h0.le h1.le).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal| ≤
      10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
  classical
  set U := biasedProduct n γ h0.le h1.le
  set RHS : ℝ :=
    10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)))
  have hmin_pos : 0 < min γ (1 - γ) := lt_min h0 (sub_pos.mpr h1)
  have hmin_le : min γ (1 - γ) ≤ 1 := le_trans (min_le_left _ _) h1.le
  have hsqrt_min_pos : 0 < Real.sqrt (min γ (1 - γ)) := Real.sqrt_pos.mpr hmin_pos
  have hsqrt_min_le1 : Real.sqrt (min γ (1 - γ)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hmin_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlogk_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hk_pos, Real.rpow_one]
    exact_mod_cast (show 2 ≤ k by omega)
  have hn1 : 1 ≤ n := by omega
  -- Case 4 (Main case): `k ≥ 4000000`, `k < n`, `|t - n * γ| ≤ 10 * √(k * n)`.
  let m : ℕ := Nat.ceil (Real.logb 2 (k : ℝ)) + 2
  have hm3 : 3 ≤ m := by
    have : 1 ≤ Nat.ceil (Real.logb 2 (k : ℝ)) := by
      exact_mod_cast le_trans hlogk_ge1 (Nat.le_ceil _)
    omega
  have hkm : (k : ℝ) ≤ (2 : ℝ) ^ (m - 2) := by
    have h1 : Real.logb 2 (k : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by
      have : m - 2 = Nat.ceil (Real.logb 2 (k : ℝ)) := by omega
      rw [this]; exact Nat.le_ceil _
    have h2 := (Real.logb_le_iff_le_rpow (by norm_num) hk_pos).mp h1
    simpa [Real.rpow_natCast] using h2
  have hm_ub_log : (m : ℝ) ≤ 4 * Real.logb 2 (k : ℝ) := by
    have hlt : (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) < Real.logb 2 (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    dsimp only [m]
    push_cast
    linarith
  have hm_ub_sqrt : (m : ℝ) ≤ 5 * Real.sqrt (k : ℝ) := by
    have h1 := logb_two_le_four_mul_sqrt (by omega : 1 ≤ k)
    have hlt : (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) < Real.logb 2 (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hsq2000 : (2000 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hk_pos.le]
      have : (4000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_small
      linarith
    dsimp only [m]
    push_cast
    linarith
  let r : ℕ := k / (16 * m)
  have h16m_pos : 0 < 16 * m := by omega
  have hr24 : 24 ≤ r := by
    have hsq2000 : (2000 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hk_pos.le]
      have : (4000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_small
      linarith
    have h16m_le : (16 * m : ℝ) * 24 ≤ (k : ℝ) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      nlinarith
    have hnat : 16 * m * 24 ≤ k := by exact_mod_cast h16m_le
    exact (Nat.le_div_iff_mul_le h16m_pos).mpr (by linarith)
  have hr_lb : (k : ℝ) / (32 * (m : ℝ)) ≤ (r : ℝ) := by
    have hdiv_ge : (k : ℝ) / (16 * (m : ℝ)) - 1 < (r : ℝ) := by
      have h1 : k < (r + 1) * (16 * m) := by
        have := Nat.lt_mul_div_succ k h16m_pos
        dsimp only [r]; linarith
      have h2 : (k : ℝ) < ((r : ℝ) + 1) * (16 * (m : ℝ)) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith
    have hr_ge2 : (2 : ℝ) ≤ (k : ℝ) / (16 * (m : ℝ)) := by
      have : (24 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr24
      have hmul : (r : ℝ) * (16 * (m : ℝ)) ≤ (k : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self k (16 * m)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : (k : ℝ) / (32 * (m : ℝ)) ≤ (k : ℝ) / (16 * (m : ℝ)) - 1 := by
      have : (k : ℝ) / (32 * (m : ℝ)) = ((k : ℝ) / (16 * (m : ℝ))) / 2 := by ring
      linarith
    linarith
  let η : ℝ := 6 / (r : ℝ)
  let s : ℕ := 4 * m * r
  have hs4 : 4 ≤ s := by dsimp only [s]; nlinarith
  have hs_even : Even s := ⟨2 * m * r, by dsimp only [s]; ring⟩
  have h2s_le_k : 2 * s ≤ k := by
    have h1 : r * (16 * m) ≤ k := Nat.div_mul_le_self k (16 * m)
    dsimp only [s]; nlinarith
  have hs_le_k : s ≤ k := by omega
  obtain ⟨Ppos, Pneg, hPpos_deg, hPneg_deg, hPpos_ge, hPpos_le, hPneg_le, hPneg_gap⟩ :=
    exists_step_sandwich_polys hk_small hm3 hkm hr24
  -- Define `B = 320 √(k n)` and `Z(x) = ((weight x : ℝ) - t) / B`.
  let B : ℝ := 320 * Real.sqrt ((k : ℝ) * (n : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let Z : BitString n → ℝ := fun x => (1 / B) * (weight x : ℝ) + (-t / B)
  have hZ_eq : ∀ x : BitString n, Z x = ((weight x : ℝ) - t) / B := fun x => by
    dsimp only [Z]; ring
  have hZ_nonneg_iff : ∀ x : BitString n, 0 ≤ Z x ↔ t ≤ (weight x : ℝ) := fun x => by
    rw [hZ_eq, div_nonneg_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
    · intro h; exact Or.inl ⟨by linarith, hB_pos.le⟩
  -- Polynomial expectation matching between `D` and `U`.
  have hmatch_pos :
      ∑ x : BitString n, (D x).toReal * Ppos.eval (Z x) =
      ∑ x : BitString n, (U x).toReal * Ppos.eval (Z x) :=
    kWiseBiased_poly_eval_eq h0.le h1.le hD Ppos (le_trans hPpos_deg hs_le_k) (1 / B) (-t / B)
  have hmatch_neg :
      ∑ x : BitString n, (D x).toReal * Pneg.eval (Z x) =
      ∑ x : BitString n, (U x).toReal * Pneg.eval (Z x) :=
    kWiseBiased_poly_eval_eq h0.le h1.le hD Pneg (le_trans hPneg_deg hs_le_k) (1 / B) (-t / B)
  -- Bound `𝔼_U[(8 Z)^s] ≤ 1 / k`.
  have h8Z_exp : ∑ x : BitString n, (U x).toReal * (8 * Z x) ^ s ≤ 1 / (k : ℝ) := by
    have hpt : ∀ x : BitString n,
        (8 * Z x) ^ s ≤
          (16 * |(weight x : ℝ) - (n : ℝ) * γ| / B) ^ s + (1 / 2 : ℝ) ^ s := by
      intro x
      have htri : |8 * Z x| ≤
        8 * |(weight x : ℝ) - (n : ℝ) * γ| / B + 8 * |t - (n : ℝ) * γ| / B := by
        rw [hZ_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_div, abs_of_pos hB_pos]
        have hsub : |(weight x : ℝ) - t| ≤ |(weight x : ℝ) - (n : ℝ) * γ| + |t - (n : ℝ) * γ| := by
          have : (weight x : ℝ) - t = ((weight x : ℝ) - (n : ℝ) * γ) - (t - (n : ℝ) * γ) := by ring
          rw [this]; exact abs_sub _ _
        have h1 := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 8)
        have h2 := div_le_div_of_nonneg_right h1 hB_pos.le
        have hrew1 : 8 * (|(weight x : ℝ) - t| / B) = 8 * |(weight x : ℝ) - t| / B := by ring
        have hrew2 : 8 * (|(weight x : ℝ) - (n : ℝ) * γ| + |t - (n : ℝ) * γ|) / B =
            8 * |(weight x : ℝ) - (n : ℝ) * γ| / B + 8 * |t - (n : ℝ) * γ| / B := by ring
        linarith
      have hterm2 : 16 * |t - (n : ℝ) * γ| / B ≤ 1 / 2 := by
        dsimp only [B]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      -- `(a + b)^s ≤ (2a)^s + (2b)^s` for `a, b ≥ 0`.
      set a1 : ℝ := 8 * |(weight x : ℝ) - (n : ℝ) * γ| / B
      set b1 : ℝ := 8 * |t - (n : ℝ) * γ| / B
      have hab : (a1 + b1) ^ s ≤ (2 * a1) ^ s + (2 * b1) ^ s := by
        rcases le_total a1 b1 with hle | hle
        · have h1 : (a1 + b1) ^ s ≤ (2 * b1) ^ s :=
            pow_le_pow_left₀ (by positivity) (by linarith) s
          have h2 : 0 ≤ (2 * a1) ^ s := by positivity
          linarith
        · have h1 : (a1 + b1) ^ s ≤ (2 * a1) ^ s :=
            pow_le_pow_left₀ (by positivity) (by linarith) s
          have h2 : 0 ≤ (2 * b1) ^ s := by positivity
          linarith
      rw [← hs_even.pow_abs (8 * Z x)]
      have hpow1 : |8 * Z x| ^ s ≤ (a1 + b1) ^ s := pow_le_pow_left₀ (abs_nonneg _) htri s
      have h2a : 2 * a1 = 16 * |(weight x : ℝ) - (n : ℝ) * γ| / B := by dsimp only [a1]; ring
      have h2b : (2 * b1) ^ s ≤ (1 / 2 : ℝ) ^ s := by
        have : 2 * b1 = 16 * |t - (n : ℝ) * γ| / B := by dsimp only [b1]; ring
        rw [this]
        exact pow_le_pow_left₀ (by positivity) hterm2 s
      linarith [h2a ▸ hab]
    have hsum1 : ∑ x : BitString n, (U x).toReal * (8 * Z x) ^ s ≤
        (∑ x : BitString n, (U x).toReal * (16 * |(weight x : ℝ) - (n : ℝ) * γ| / B) ^ s) +
        (∑ x : BitString n, (U x).toReal * (1 / 2 : ℝ) ^ s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    have hmom := biasedProduct_scaled_moment_le hn1 (by omega : 1 ≤ k) hs4 h2s_le_k h0.le h1.le
    have hconst : ∑ x : BitString n, (U x).toReal * (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ s := by
      rw [← Finset.sum_mul, pmf_sum_toReal U, one_mul]
    have h3half : 3 * (1 / 2 : ℝ) ^ s ≤ 1 / (k : ℝ) := by
      have hs_ge : m ≤ s := by dsimp only [s]; nlinarith
      have hpow_le : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs_ge
      have h4k : (1 / 2 : ℝ) ^ m ≤ 1 / (4 * (k : ℝ)) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
        have hsplit : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
          conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
          ring
        linarith
      have : 3 * (1 / (4 * (k : ℝ))) ≤ 1 / (k : ℝ) := by
        rw [show 3 * (1 / (4 * (k : ℝ))) = 3 / (4 * (k : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) hk_pos]
        linarith
      linarith
    linarith
  have hwin_bound : ∀ a b : ℝ, b - a = 2 * η * B →
      ((U.toOuterMeasure {x | a ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ b}).toReal) ≤
        9000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) :=
    fun a b hba => biasedProduct_window_le hk_small hnk hm3 hm_ub_log rfl hr24 hr_lb h0 h1 a b hba
  -- Combine upper sandwich (`Pr_D - Pr_U ≤ RHS`) and lower sandwich (`Pr_U - Pr_D ≤ RHS`).
  have h4k_le : 4 / (k : ℝ) ≤
      1000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
    have h1 : 4 / (k : ℝ) ≤ 4 / Real.sqrt (k : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hsqrt_k_pos
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hk_pos.le]; exact_mod_cast (show 1 ≤ k by omega)
      nlinarith only [hsq1, Real.sq_sqrt hk_pos.le]
    have h2 : 4 / Real.sqrt (k : ℝ) ≤
        1000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
      rw [div_le_div_iff₀ hsqrt_k_pos (by positivity)]
      nlinarith only [hsqrt_k_pos, hsqrt_min_pos, hsqrt_min_le1, hlogk_ge1]
    exact le_trans h1 h2
  have hupper : (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤ RHS := by
    have hD_le_P : (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤
        ∑ x : BitString n, (D x).toReal * Ppos.eval (Z x) := by
      rw [event_prob_toReal_eq_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have h := hPpos_ge (Z x)
      have hite : (if x ∈ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) then (1 : ℝ) else 0) =
          if 0 ≤ Z x then 1 else 0 := by simp [hZ_nonneg_iff]
      rw [hite]
      exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
    have hU_gap : (∑ x : BitString n, (U x).toReal * Ppos.eval (Z x)) -
        (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤
        2 / (k : ℝ) + 2 * (1 / (k : ℝ)) +
        (U.toOuterMeasure {x | t - 2 * η * B ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t}).toReal := by
      rw [event_prob_toReal_eq_sum, event_prob_toReal_eq_sum, ← Finset.sum_sub_distrib]
      have hsum_le :
          ∑ x : BitString n, ((U x).toReal * Ppos.eval (Z x) -
            (U x).toReal * (if x ∈ ({x | t ≤ (weight x : ℝ)} : Set _) then 1 else 0)) ≤
          ∑ x : BitString n, (U x).toReal * (2 / (k : ℝ) + 2 * (8 * Z x) ^ s +
            (if x ∈ ({x | t - 2 * η * B ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t} : Set _)
              then 1 else 0)) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := hPpos_le (Z x)
        have hite1 : (if x ∈ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) then (1 : ℝ) else 0) =
            if 0 ≤ Z x then 1 else 0 := by simp [hZ_nonneg_iff]
        rw [hite1]
        refine le_trans h ?_
        have hwin : (if -2 * η < Z x ∧ Z x < 0 then (1 : ℝ) else 0) ≤
            if x ∈ ({x | t - 2 * η * B ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t} : Set _)
              then 1 else 0 := by
          split_ifs with h1' h2'
          · exact le_rfl
          · exfalso; apply h2'
            rw [hZ_eq] at h1'
            have hlt1 : -2 * η * B < (weight x : ℝ) - t := (lt_div_iff₀ hB_pos).mp h1'.1
            have hlt2 : (weight x : ℝ) - t < 0 := by
              simpa using (div_lt_iff₀ hB_pos).mp h1'.2
            exact ⟨by linarith, by linarith⟩
          · norm_num
          · exact le_rfl
        linarith only [hwin]
      refine le_trans hsum_le ?_
      have hexpand :
          ∑ x : BitString n, (U x).toReal * (2 / (k : ℝ) + 2 * (8 * Z x) ^ s +
            (if x ∈ ({x | t - 2 * η * B ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t} : Set _)
              then 1 else 0)) =
          (∑ x : BitString n, (U x).toReal) * (2 / (k : ℝ)) +
          2 * (∑ x : BitString n, (U x).toReal * (8 * Z x) ^ s) +
          (∑ x : BitString n, (U x).toReal *
            (if x ∈ ({x | t - 2 * η * B ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t} : Set _)
              then 1 else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [hexpand, pmf_sum_toReal U, one_mul]
      linarith only [h8Z_exp]
    have hw := hwin_bound (t - 2 * η * B) t (by ring)
    have h4k_eq : 2 / (k : ℝ) + 2 * (1 / (k : ℝ)) = 4 / (k : ℝ) := by ring
    have hRHS_split :
        1000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) +
        9000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) = RHS := by
      dsimp only [RHS]; ring
    linarith only [hD_le_P, hmatch_pos, hU_gap, hw, h4k_le, h4k_eq, hRHS_split]
  have hlower : (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤ RHS := by
    have hP_le_D : ∑ x : BitString n, (D x).toReal * Pneg.eval (Z x) ≤
        (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := by
      rw [event_prob_toReal_eq_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have h := hPneg_le (Z x)
      have hite : (if x ∈ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) then (1 : ℝ) else 0) =
          if 0 ≤ Z x then 1 else 0 := by simp [hZ_nonneg_iff]
      rw [hite]
      exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
    have hU_gap : (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
        (∑ x : BitString n, (U x).toReal * Pneg.eval (Z x)) ≤
        2 / (k : ℝ) + 2 * (1 / (k : ℝ)) +
        (U.toOuterMeasure {x | t ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t + 2 * η * B}).toReal := by
      rw [event_prob_toReal_eq_sum, event_prob_toReal_eq_sum, ← Finset.sum_sub_distrib]
      have hsum_le :
          ∑ x : BitString n,
            ((U x).toReal * (if x ∈ ({x | t ≤ (weight x : ℝ)} : Set _) then 1 else 0) -
              (U x).toReal * Pneg.eval (Z x)) ≤
          ∑ x : BitString n, (U x).toReal * (2 / (k : ℝ) + 2 * (8 * Z x) ^ s +
            (if x ∈ ({x | t ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t + 2 * η * B} : Set _)
              then 1 else 0)) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := hPneg_gap (Z x)
        have hite1 : (if x ∈ ({x | t ≤ (weight x : ℝ)} : Set (BitString n)) then (1 : ℝ) else 0) =
            if 0 ≤ Z x then 1 else 0 := by simp [hZ_nonneg_iff]
        rw [hite1]
        refine le_trans h ?_
        have hwin : (if 0 ≤ Z x ∧ Z x < 2 * η then (1 : ℝ) else 0) ≤
            if x ∈ ({x | t ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t + 2 * η * B} : Set _)
              then 1 else 0 := by
          split_ifs with h1' h2'
          · exact le_rfl
          · exfalso; apply h2'
            rw [hZ_eq] at h1'
            have hge1 : 0 ≤ (weight x : ℝ) - t := by
              simpa using (le_div_iff₀ hB_pos).mp h1'.1
            have hlt2 : (weight x : ℝ) - t < 2 * η * B := (div_lt_iff₀ hB_pos).mp h1'.2
            exact ⟨by linarith, by linarith⟩
          · norm_num
          · exact le_rfl
        linarith only [hwin]
      refine le_trans hsum_le ?_
      have hexpand :
          ∑ x : BitString n, (U x).toReal * (2 / (k : ℝ) + 2 * (8 * Z x) ^ s +
            (if x ∈ ({x | t ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t + 2 * η * B} : Set _)
              then 1 else 0)) =
          (∑ x : BitString n, (U x).toReal) * (2 / (k : ℝ)) +
          2 * (∑ x : BitString n, (U x).toReal * (8 * Z x) ^ s) +
          (∑ x : BitString n, (U x).toReal *
            (if x ∈ ({x | t ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ t + 2 * η * B} : Set _)
              then 1 else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [hexpand, pmf_sum_toReal U, one_mul]
      linarith only [h8Z_exp]
    have hw := hwin_bound t (t + 2 * η * B) (by ring)
    have h4k_eq : 2 / (k : ℝ) + 2 * (1 / (k : ℝ)) = 4 / (k : ℝ) := by ring
    have hRHS_split :
        1000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) +
        9000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) = RHS := by
      dsimp only [RHS]; ring
    linarith only [hP_le_D, hmatch_neg, hU_gap, hw, h4k_le, h4k_eq, hRHS_split]
  exact abs_le.mpr ⟨by linarith only [hlower], hupper⟩

/-- Lemma 3.6 (`lem:biased_kol_dist`, `[gopalan2010fooling, Thm. I.5]`):
for `γ ∈ (0, 1)`, `k ≥ 2`, `t ∈ ℝ`, and any distribution `D` on `BitString n` whose `k`-tuples
have distribution `U_γ^k`,
`|Pr_{x ~ D}[|x| ≥ t] - Pr_{x ~ U_γ^n}[|x| ≥ t]| ≤ 10^7 * log₂ k / (√k * √(min γ (1 - γ)))`. -/
theorem lem_biased_kol_dist {n k : ℕ} (hk : 2 ≤ k) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (D : PMF (BitString n)) (hD : IsKWiseBiased D ∅ k γ h0.le h1.le) (t : ℝ) :
    |(D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
      ((biasedProduct n γ h0.le h1.le).toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal| ≤
      10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
  classical
  set U := biasedProduct n γ h0.le h1.le
  set RHS : ℝ :=
    10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)))
  have hmin_pos : 0 < min γ (1 - γ) := lt_min h0 (sub_pos.mpr h1)
  have hmin_le : min γ (1 - γ) ≤ 1 := le_trans (min_le_left _ _) h1.le
  have hsqrt_min_pos : 0 < Real.sqrt (min γ (1 - γ)) := Real.sqrt_pos.mpr hmin_pos
  have hsqrt_min_le1 : Real.sqrt (min γ (1 - γ)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hmin_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlogk_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hk_pos, Real.rpow_one]
    exact_mod_cast hk
  have hRHS_nonneg : 0 ≤ RHS := by dsimp only [RHS]; positivity
  -- Case 1: `k < 4000000` (trivial `|p - q| ≤ 1 ≤ RHS`).
  by_cases hk_small : k < 4000000
  · have hle1 : |(D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal -
        (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal| ≤ 1 := by
      have hd0 : 0 ≤ (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := ENNReal.toReal_nonneg
      have hu0 : 0 ≤ (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal := ENNReal.toReal_nonneg
      have hd1 : (D.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤ 1 := by
        rw [event_prob_toReal_eq_sum]
        calc
          ∑ x : BitString n, (D x).toReal * (if x ∈ ({x | t ≤
            (weight x : ℝ)} : Set _) then 1 else 0)
              ≤ ∑ x : BitString n, (D x).toReal :=
                Finset.sum_le_sum (fun x _ => by
                  split_ifs <;> nlinarith [ENNReal.toReal_nonneg (a := D x)])
          _ = 1 := pmf_sum_toReal D
      have hu1 : (U.toOuterMeasure {x | t ≤ (weight x : ℝ)}).toReal ≤ 1 := by
        rw [event_prob_toReal_eq_sum]
        calc
          ∑ x : BitString n, (U x).toReal * (if x ∈ ({x | t ≤
            (weight x : ℝ)} : Set _) then 1 else 0)
              ≤ ∑ x : BitString n, (U x).toReal :=
                Finset.sum_le_sum (fun x _ => by
                  split_ifs <;> nlinarith [ENNReal.toReal_nonneg (a := U x)])
          _ = 1 := pmf_sum_toReal U
      rw [abs_le]; constructor <;> linarith
    refine le_trans hle1 ?_
    dsimp only [RHS]
    rw [one_le_div (by positivity)]
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ 2000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (k : ℝ) ≤ 4000000 := by exact_mod_cast hk_small.le
      linarith
    have hprod : Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ)) ≤ 2000 := by
      nlinarith [hsqrt_k_pos, hsqrt_min_pos]
    nlinarith
  push Not at hk_small
  -- Case 2: `n ≤ k` (exact equality `D = U`).
  by_cases hnk : n ≤ k
  · have hDU : D = U := by
      have hm := hD Finset.univ (Finset.disjoint_empty_right _) (by simpa using hnk)
      have hmU := marginal_biasedProduct h0.le h1.le (Finset.univ : Finset (Fin n))
      rw [← hmU] at hm
      ext x
      have h1' := congrArg (fun Q : PMF (Finset.univ → Bool) => Q (Finset.univ.restrict x)) hm
      have hmap : ∀ R : PMF (BitString n),
          marginal R Finset.univ (Finset.univ.restrict x) = R x := by
        intro R
        rw [marginal_apply, Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          have hne : Finset.univ.restrict x ≠ Finset.univ.restrict y := by
            intro heq; apply hy; ext i
            have := congrFun heq ⟨i, Finset.mem_univ i⟩
            simpa [Finset.restrict] using this.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      simpa [hmap] using h1'
    rw [hDU, sub_self, abs_zero]
    exact hRHS_nonneg
  push Not at hnk
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Case 3: `|t - n * γ| > 10 * √(k * n)` (direct `k`-wise moment tail bound).
  have hinv_k_le_RHS : 2 / (k : ℝ) ≤ RHS := by
    dsimp only [RHS]
    have h1 : 2 / (k : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hsqrt_k_pos
      have : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hk_pos.le]; exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [Real.sq_sqrt hk_pos.le]
    have h2 : 2 / Real.sqrt (k : ℝ) ≤
        10000000 * Real.logb 2 (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (min γ (1 - γ))) := by
      rw [div_le_div_iff₀ hsqrt_k_pos (by positivity)]
      nlinarith
    exact le_trans h1 h2
  by_cases ht_far : 10 * Real.sqrt ((k : ℝ) * (n : ℝ)) < |t - (n : ℝ) * γ|
  · exact le_trans (lem_biased_kol_dist_far (by omega) hn1 h0.le h1.le D hD ht_far) hinv_k_le_RHS
  push Not at ht_far
  exact lem_biased_kol_dist_near hk_small hnk h0 h1 D hD ht_far

/-- Boundary witness for `lem:biased_kol_dist` (`char.tex:441-446`): at `k = 0`, the hypothesis
`IsKWiseBiased D ∅ 0 (1/2)` holds vacuously for the point mass `D = pure (fun _ => true)` on
`BitString 1`, yet its Kolmogorov distance to `U_{1/2}^1` at threshold `t = 1` is `1/2`, while
the formal bound `logb 2 0 / √0` evaluates to `0` (and is mathematically undefined). -/
theorem lem_biased_kol_dist_k0_false :
    ∃ D : PMF (BitString 1),
      IsKWiseBiased D ∅ 0 (1 / 2) (by norm_num) (by norm_num) ∧
      |(D.toOuterMeasure {x | (1 : ℝ) ≤ (weight x : ℝ)}).toReal -
        ((biasedProduct 1 (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
          {x | (1 : ℝ) ≤ (weight x : ℝ)}).toReal| = 1 / 2 := by
  let x1 : BitString 1 := fun _ => true
  refine ⟨_root_.PMF.pure x1, ?_, ?_⟩
  · intro S _ hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    ext y
    rw [marginal_apply, pi_apply]
    have hprod : (∏ i : ↥(∅ : Finset (Fin 1)),
        biasedBit (1 / 2) (by norm_num) (by norm_num) (y i)) = 1 :=
      Finset.prod_eq_one (fun ⟨_, h⟩ _ => False.elim (Finset.notMem_empty _ h))
    rw [hprod]
    have huniq : ∀ x : BitString 1, y = (∅ : Finset (Fin 1)).restrict x := by
      intro x; ext ⟨_, h⟩; exact False.elim (Finset.notMem_empty _ h)
    have hsum : (∑ x : BitString 1,
          @ite ℝ≥0∞ (y = (∅ : Finset (Fin 1)).restrict x) (Classical.propDecidable _)
            (_root_.PMF.pure x1 x) 0) = ∑ x : BitString 1, _root_.PMF.pure x1 x :=
      Finset.sum_congr rfl (fun x _ => ite_eq_left (huniq x))
    rw [hsum]
    simpa [tsum_fintype] using _root_.PMF.tsum_coe (_root_.PMF.pure x1)
  · classical
    have hD1 : ((_root_.PMF.pure x1).toOuterMeasure {x | (1 : ℝ) ≤ (weight x : ℝ)}).toReal = 1 := by
      rw [event_prob_toReal_eq_sum]
      rw [Finset.sum_eq_single x1]
      · have hw : weight x1 = 1 := by simp [x1, weight_eq_sum_toNat]
        have hmem : x1 ∈ ({x : BitString 1 | (1 : ℝ) ≤ (weight x : ℝ)} : Set (BitString 1)) := by
          simp [hw]
        rw [ite_eq_left hmem]
        simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ x1) h
    have hU1 : ((biasedProduct 1 (1 / 2) (by norm_num) (by norm_num)).toOuterMeasure
        {x | (1 : ℝ) ≤ (weight x : ℝ)}).toReal = 1 / 2 := by
      rw [event_prob_toReal_eq_sum]
      let x0 : BitString 1 := fun _ => false
      have huniv : (Finset.univ : Finset (BitString 1)) = {x0, x1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; ext i; fin_cases i; exact hx
        · right; ext i; fin_cases i; exact hx
      have hne : x0 ≠ x1 := by
        intro h; have := congrFun h 0; simp [x0, x1] at this
      rw [huniv, Finset.sum_pair hne]
      have hw0 : weight x0 = 0 := by simp [x0, weight_eq_sum_toNat]
      have hw1 : weight x1 = 1 := by simp [x1, weight_eq_sum_toNat]
      have hnot0 : x0 ∉ ({x : BitString 1 | (1 : ℝ) ≤ (weight x : ℝ)} : Set (BitString 1)) := by
        simp [hw0]
      have hmem1 : x1 ∈ ({x : BitString 1 | (1 : ℝ) ≤ (weight x : ℝ)} : Set (BitString 1)) := by
        simp [hw1]
      have hp1 : (biasedProduct 1 (1 / 2) (by norm_num) (by norm_num) x1).toReal = 1 / 2 := by
        rw [biasedProduct_apply, hw1]
        simp
      rw [ite_eq_right hnot0, ite_eq_left hmem1, hp1]
      ring
    rw [hD1, hU1]
    norm_num

end Papers.arxiv_2511_14127
