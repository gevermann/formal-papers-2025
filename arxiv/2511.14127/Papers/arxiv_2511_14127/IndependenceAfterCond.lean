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
public import Papers.arxiv_2511_14127.RemovingInfluences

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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.DyadicWeightAfterCond
import Papers.arxiv_2511_14127.Hypergraph
import Papers.arxiv_2511_14127.NeighborhoodWeight
import Papers.arxiv_2511_14127.Prelim
import Papers.arxiv_2511_14127.WeightCoupling

/-!
# Independence After Conditioning (Section 3.1, Proposition 3.1)

This module formalizes Proposition 3.1 (`prop:independence_after_cond`) unconditionally under
standard Lean axioms: after conditioning on the high-degree input set `S = highDegInputs f A`,
for every assignment `ρ : S → Bool` there exist a dyadic bias `a / 2^d` and an exceptional output
set `T` of size `O_{d, k, A}(1)` outside which all `k`-tuples of output bits are distributed as
`U_{a / 2^d}^k`.

## Main results

- `prop_independence_after_cond`: Proposition 3.1 (`prop:independence_after_cond`).
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-- Hoeffding upper tail for a sum of events on pairwise disjoint coordinate blocks under
`biasedProduct n γ`. -/
private theorem biasedProduct_blocks_hoeffding {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (F₀ : Finset (Finset (Fin n))) (hF₀_pos : 1 ≤ F₀.card)
    (hF₀_disj : (F₀ : Set (Finset (Fin n))).Pairwise Disjoint)
    (W : (I : Finset (Fin n)) → I ∈ F₀ → Set (I → Bool))
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let μ_prod : ℝ :=
      ∑ I ∈ F₀.attach, ((pi (fun _ : I.1 => biasedBit γ hγ0 hγ1)).toOuterMeasure (W I.1 I.2)).toReal
    let P : BitString n → ℝ :=
      fun y => ∑ I ∈ F₀.attach, @ite ℝ (I.1.restrict y ∈ W I.1 I.2) (Classical.propDecidable _) 1 0
    ((biasedProduct n γ hγ0 hγ1).toOuterMeasure
      {y | μ_prod + (F₀.card : ℝ) * δ ≤ P y}).toReal ≤
      Real.exp (-(2 * (F₀.card : ℝ) * δ ^ 2)) := by
  classical
  intro μ_prod P
  have hmap_prod := map_blocks_biasedProduct_eq_pi hγ0 hγ1 F₀ id
    (fun I₁ hI₁ I₂ hI₂ hne => hF₀_disj hI₁ hI₂ hne)
  dsimp only [id] at hmap_prod
  let eF : Fin F₀.card ≃ F₀ := Fintype.equivOfCardEq (by simp)
  let p_fin : ∀ r : Fin F₀.card, PMF ((eF r).1 → Bool) :=
    fun r => pi (fun _ : (eF r).1 => biasedBit γ hγ0 hγ1)
  let X_fin : ∀ r : Fin F₀.card, ((eF r).1 → Bool) → ℝ :=
    fun r u => if u ∈ W (eF r).1 (eF r).2 then 1 else 0
  have hhoeff := hoeffding_upper hF₀_pos p_fin X_fin (a := 0) (b := 1) (δ := δ)
    (by norm_num) hδ0 (fun r u => by simp only [X_fin]; split_ifs <;> simp)
  have hcastL : ∀ (a b : F₀) (h : a = b) (z : ∀ I : F₀, I.1 → Bool),
      cast (by rw [h] : (a.1 → Bool) = (b.1 → Bool)) (z a) = z b := by
    rintro a _ rfl z; rfl
  have hcastR : ∀ (r₁ r₂ : Fin F₀.card) (h : r₁ = r₂) (h' : ((eF r₁).1 → Bool) = ((eF r₂).1 → Bool))
      (ω : ∀ r : Fin F₀.card, (eF r).1 → Bool), cast h' (ω r₁) = ω r₂ := by
    rintro r₁ _ rfl _ ω; rfl
  let reidx : (∀ I : F₀, I.1 → Bool) ≃ (∀ r : Fin F₀.card, (eF r).1 → Bool) :=
    { toFun := fun z r => z (eF r)
      invFun := fun ω I => cast (by rw [Equiv.apply_symm_apply]) (ω (eF.symm I))
      left_inv := fun z => funext fun I => hcastL _ I (eF.apply_symm_apply I) z
      right_inv := fun ω => funext fun r => hcastR _ r (eF.symm_apply_apply r) _ ω }
  have hmap_fin : (pi (fun I : F₀ => pi (fun _ : I.1 => biasedBit γ hγ0 hγ1))).map reidx =
      pi p_fin := by
    ext ω
    rw [_root_.PMF.map_apply, tsum_eq_single (reidx.symm ω)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, pi_apply, p_fin]
      refine (Fintype.prod_equiv eF _ _ (fun r => ?_)).symm
      have hval : reidx.symm ω (eF r) = ω r := congrFun (reidx.apply_symm_apply ω) r
      rw [hval]
    · intro z hz
      have hne : ω ≠ reidx z := fun h => hz (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
  have hmean_fin : ∑ r : Fin F₀.card, ∑ u, (p_fin r u).toReal * X_fin r u = μ_prod := by
    have hpt : ∀ r : Fin F₀.card,
        ∑ u : (eF r).1 → Bool, (p_fin r u).toReal * X_fin r u =
        ((pi (fun _ : (eF r).1 => biasedBit γ hγ0 hγ1)).toOuterMeasure
          (W (eF r).1 (eF r).2)).toReal := by
      intro r
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl (fun u _ => by simp only [X_fin, p_fin]; split_ifs <;> ring)
    simp_rw [hpt]
    rw [Fintype.sum_equiv eF _ (fun I : F₀ =>
      ((pi (fun _ : I.1 => biasedBit γ hγ0 hγ1)).toOuterMeasure (W I.1 I.2)).toReal)
      (fun _ => rfl)]
    rfl
  have hpre : {y : BitString n | μ_prod + (F₀.card : ℝ) * δ ≤ P y} =
      (reidx ∘ (fun y (I : F₀) => I.1.restrict y)) ⁻¹'
        {ω | δ ≤ (∑ r : Fin F₀.card, X_fin r (ω r)) / (F₀.card : ℝ) -
          (∑ r : Fin F₀.card, ∑ u, (p_fin r u).toReal * X_fin r u) / (F₀.card : ℝ)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, hmean_fin]
    have hsum_y : ∑ r : Fin F₀.card, X_fin r (reidx (fun I : F₀ => I.1.restrict y) r) = P y := by
      simpa [P, X_fin, reidx] using
        Fintype.sum_equiv eF (fun r => X_fin r (reidx (fun I : F₀ => I.1.restrict y) r))
          (fun I : F₀ => if I.1.restrict y ∈ W I.1 I.2 then (1 : ℝ) else 0) (fun _ => rfl)
    have hcard_pos : (0 : ℝ) < (F₀.card : ℝ) := by positivity
    rw [hsum_y, ← sub_div, le_div_iff₀ hcard_pos]
    constructor <;> intro h <;> linarith
  rw [hpre, ← _root_.PMF.toOuterMeasure_map_apply, ← _root_.PMF.map_comp, hmap_prod, hmap_fin]
  simpa using hhoeff

/-- Symmetric slice upper bound on a block-dependent event `Large` intersected with a weight band
`Close = {y | |weight y / n - γ| < thresh}`. -/
private theorem symmetric_blocks_inter_close_le {n : ℕ} {γ thresh M_prob : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM_pos : 0 < M_prob)
    (D : PMF (BitString n)) (hD : IsSymmetric D)
    (T₀ : Finset (Fin n)) (hT₀_lt : T₀.card < n)
    (Large : Set (BitString n)) (LargeT : Set (T₀ → Bool))
    (hpre : Large = T₀.restrict ⁻¹' LargeT)
    (hprod_le : ((biasedProduct n γ hγ0 hγ1).toOuterMeasure Large).toReal ≤ M_prob / 2)
    (hterm1 : (T₀.card : ℝ) * thresh ≤ M_prob / 4)
    (hterm2 : (T₀.card : ℝ) ^ 2 / ((n - T₀.card + 1 : ℕ) : ℝ) ≤ M_prob / 4) :
    (D.toOuterMeasure (Large ∩
      {y | |(weight y : ℝ) / (n : ℝ) - γ| < thresh})).toReal ≤ M_prob := by
  classical
  subst hpre
  let Large : Set (BitString n) := T₀.restrict ⁻¹' LargeT
  let Close : Set (BitString n) := {y | |(weight y : ℝ) / (n : ℝ) - γ| < thresh}
  have hprod_marg : marginal (biasedProduct n γ hγ0 hγ1) T₀ =
      pi (fun _ : T₀ => biasedBit γ hγ0 hγ1) := by
    have h1 := marginal_biasedProduct_isProduct n hγ0 hγ1 T₀
    rw [isProductDist_iff] at h1
    rw [h1]; congr 1; ext i
    have hc : coordMarginal (marginal (biasedProduct n γ hγ0 hγ1) T₀) i =
        coordMarginal (biasedProduct n γ hγ0 hγ1) i.1 := by
      exact coordMarginal_marginal _ _ _
    rw [hc, coordMarginal_biasedProduct]
  have hslice_ub : ∀ w0 : Fin (n + 1),
      |(w0 : ℝ) / (n : ℝ) - γ| < thresh →
      ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure Large).toReal ≤
        M_prob := by
    intro w0 hw0
    have htv := dist_marginal_sliceUniform_biasedProduct_le
      (Nat.lt_succ_iff.mp w0.isLt) T₀ hT₀_lt hγ0 hγ1
    have hdiff := toOuterMeasure_sub_le_dist
      (marginal (sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)) T₀)
      (pi (fun _ : T₀ => biasedBit γ hγ0 hγ1)) LargeT
    have h1 : ((marginal (sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)) T₀).toOuterMeasure
        LargeT).toReal =
        ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure Large).toReal := by
      rw [marginal_toOuterMeasure]
    have h2 : ((pi (fun _ : T₀ => biasedBit γ hγ0 hγ1)).toOuterMeasure LargeT).toReal =
        ((biasedProduct n γ hγ0 hγ1).toOuterMeasure Large).toReal := by
      rw [← hprod_marg, marginal_toOuterMeasure]
    have hterm1' : (T₀.card : ℝ) * |(w0 : ℝ) / (n : ℝ) - γ| ≤ M_prob / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hw0.le (Nat.cast_nonneg _)) hterm1
    linarith only [hdiff, h1, h2, htv, hprod_le, hterm1', hterm2]
  have hD_decomp : (D.toOuterMeasure (Large ∩ Close)).toReal =
      ∑ w0 : Fin (n + 1), (weightDist D w0).toReal *
        ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure
          (Large ∩ Close)).toReal := by
    conv_lhs => rw [eq_weightDist_bind_sliceUniform_of_isSymmetric hD]
    rw [toOuterMeasure_apply_toReal]
    trans (∑ y : BitString n, ∑ w0 : Fin (n + 1), (weightDist D w0).toReal *
        (if y ∈ Large ∩ Close then
          (sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt) y).toReal else 0))
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ Large ∩ Close
      · simp only [hy, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _))]
        congr 1; ext w0; exact ENNReal.toReal_mul
      · simp [hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w0 _ => ?_)
    rw [← Finset.mul_sum, toOuterMeasure_apply_toReal]
    congr 1; exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  rw [hD_decomp]
  have hterm_le : ∀ w0 : Fin (n + 1),
      ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure
        (Large ∩ Close)).toReal ≤ M_prob := by
    intro w0
    by_cases hw0 : |(w0 : ℝ) / (n : ℝ) - γ| < thresh
    · refine le_trans ?_ (hslice_ub w0 hw0)
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure.mono
          Set.inter_subset_left)
    · have hzero : ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure
          (Large ∩ Close)).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        by_cases hy : y ∈ Large ∩ Close
        · simp only [hy, ↓reduceIte, sliceUniform_apply]
          have hne : weight y ≠ w0.1 := fun h => hw0 (by simpa [Close, h] using hy.2)
          simp [hne]
        · simp [hy]
      rw [hzero]; exact hM_pos.le
  have hsum1 : ∑ w0 : Fin (n + 1), (weightDist D w0).toReal = 1 := by
    have h := _root_.PMF.tsum_coe (weightDist D)
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
  calc
    ∑ w0 : Fin (n + 1), (weightDist D w0).toReal *
        ((sliceUniform n w0.1 (Nat.lt_succ_iff.mp w0.isLt)).toOuterMeasure
          (Large ∩ Close)).toReal
        ≤ ∑ w0 : Fin (n + 1), (weightDist D w0).toReal * M_prob :=
          Finset.sum_le_sum (fun w0 _ =>
            mul_le_mul_of_nonneg_left (hterm_le w0) ENNReal.toReal_nonneg)
    _ = M_prob := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Lower bound helper for `prop_independence_after_cond`: from a low-degree large event `Large`
and weight concentration on `Close`, lift `Pr[fρ ∈ Large ∩ Close]` to `Pr[D ∈ Large ∩ Close]`. -/
private theorem prop_independence_lower_bound {m n d k : ℕ} {A ε M_prob : ℝ}
    (hε_pos : 0 < ε) (hM_pos : 0 < M_prob)
    (hM_eq : M_prob = 1 / (32 * (2 : ℝ) ^ (d * Nat.ceil A) * (9 : ℝ) ^ (k * d)))
    (f : BitString m → BitString n) (D : PMF (BitString n)) (hdist : dist (outputDist f) D ≤ ε)
    (S : Finset (Fin m)) (ρ : S → Bool) (hS_le_ceil : S.card ≤ d * Nat.ceil A)
    (hε_tiny : 8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) * ε ≤ M_prob)
    (hexp_n_tiny : 8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) *
      Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ M_prob)
    (Large Close : Set (BitString n))
    (hLarge_fρ : 1 / (4 * (9 : ℝ) ^ (k * d)) ≤
      ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Large).toReal)
    (ha_conc : ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure Closeᶜ).toReal ≤
      (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))))) :
    2 * M_prob ≤ (D.toOuterMeasure (Large ∩ Close)).toReal := by
  let fρ := restrictFuncSub f S ρ
  have hNotClose_fρ : ((outputDist fρ).toOuterMeasure Closeᶜ).toReal ≤
      1 / (8 * (9 : ℝ) ^ (k * d)) := by
    refine le_trans ha_conc ?_
    have h2S : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (d * Nat.ceil A) :=
      pow_le_pow_right₀ (by norm_num) hS_le_ceil
    have h120 : 1 + (2 : ℝ) ^ (20 * d) ≤ 2 * (2 : ℝ) ^ (20 * d) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * d) := one_le_pow₀ (by norm_num)
      linarith
    have hC_pos : 0 < dyadicWeightEpsConst := by linarith only [dyadicWeightEpsConst_ge]
    have hsum := add_le_add hε_tiny hexp_n_tiny
    have hpow : (2 : ℝ) ^ (20 * d + d * Nat.ceil A) =
        (2 : ℝ) ^ (20 * d) * (2 : ℝ) ^ (d * Nat.ceil A) := pow_add _ _ _
    have h1 : (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ S.card ≤
        2 * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) := by
      rw [hpow]
      have hm := mul_le_mul h120 h2S (by positivity) (by positivity)
      linarith only [hm]
    have hfac_nn : 0 ≤ dyadicWeightEpsConst * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) :=
      mul_nonneg hC_pos.le (add_nonneg hε_pos.le (Real.exp_nonneg _))
    have hstep : (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤
        2 * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) * dyadicWeightEpsConst *
          (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by
      have hm := mul_le_mul_of_nonneg_right h1 hfac_nn
      linarith only [hm]
    have hstep2 : 2 * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤ M_prob / 2 := by linarith only [hsum]
    have hM_le : M_prob / 2 ≤ 1 / (8 * (9 : ℝ) ^ (k * d)) := by
      rw [hM_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2dA : (1 : ℝ) ≤ (2 : ℝ) ^ (d * Nat.ceil A) := one_le_pow₀ (by norm_num)
      have h9pos : (0 : ℝ) < (9 : ℝ) ^ (k * d) := by positivity
      nlinarith only [h2dA, h9pos]
    exact le_trans hstep (le_trans hstep2 hM_le)
  have hInter_fρ : 1 / (8 * (9 : ℝ) ^ (k * d)) ≤
      ((outputDist fρ).toOuterMeasure (Large ∩ Close)).toReal := by
    have hu : ((outputDist fρ).toOuterMeasure Large).toReal ≤
        ((outputDist fρ).toOuterMeasure (Large ∩ Close)).toReal +
        ((outputDist fρ).toOuterMeasure Closeᶜ).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have hnn : 0 ≤ (outputDist fρ y).toReal := ENNReal.toReal_nonneg
      by_cases hL : y ∈ Large
      · by_cases hC : y ∈ Close
        · have hLC : y ∈ Large ∩ Close := ⟨hL, hC⟩
          have hCc : y ∉ Closeᶜ := fun h => h hC
          simp only [hL, hLC, hCc, ↓reduceIte]; linarith only [hnn]
        · have hLC : y ∉ Large ∩ Close := fun h => hC h.2
          have hCc : y ∈ Closeᶜ := hC
          simp only [hL, hLC, hCc, ↓reduceIte]; linarith only [hnn]
      · have hLC : y ∉ Large ∩ Close := fun h => hL h.1
        simp only [hL, hLC, ↓reduceIte]; split_ifs <;> linarith only [hnn]
    have hhalf : 1 / (4 * (9 : ℝ) ^ (k * d)) =
        1 / (8 * (9 : ℝ) ^ (k * d)) + 1 / (8 * (9 : ℝ) ^ (k * d)) := by ring
    linarith only [hu, hLarge_fρ, hNotClose_fρ, hhalf]
  have hf_lb : 4 * M_prob ≤ ((outputDist f).toOuterMeasure (Large ∩ Close)).toReal := by
    have hlift := toOuterMeasure_restrictFuncSub_le f S ρ (Large ∩ Close)
    have h2S : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (d * Nat.ceil A) :=
      pow_le_pow_right₀ (by norm_num) hS_le_ceil
    have hdiv : 1 / (8 * (9 : ℝ) ^ (k * d)) / (2 : ℝ) ^ (d * Nat.ceil A) ≤
        ((outputDist f).toOuterMeasure (Large ∩ Close)).toReal := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((outputDist fρ).toOuterMeasure (Large ∩ Close)).toReal ≤
          (2 : ℝ) ^ (d * Nat.ceil A) * ((outputDist f).toOuterMeasure (Large ∩ Close)).toReal :=
        le_trans hlift (mul_le_mul_of_nonneg_right h2S ENNReal.toReal_nonneg)
      linarith only [hInter_fρ, h1]
    have h4M : 4 * M_prob = 1 / (8 * (9 : ℝ) ^ (k * d)) / (2 : ℝ) ^ (d * Nat.ceil A) := by
      rw [hM_eq]; ring
    linarith only [hdiv, h4M]
  have hdiff := toOuterMeasure_sub_le_dist (outputDist f) D (Large ∩ Close)
  have hε_le_M : ε ≤ M_prob := by
    have hC1 : (1 : ℝ) ≤ dyadicWeightEpsConst := by linarith only [dyadicWeightEpsConst_ge]
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * d + d * Nat.ceil A) := one_le_pow₀ (by norm_num)
    have h8ge : (1 : ℝ) ≤ 8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) := by
      have hmul := mul_le_mul hC1 h2ge zero_le_one (by linarith only [hC1])
      linarith only [hmul]
    exact le_trans (le_mul_of_one_le_left hε_pos.le h8ge) hε_tiny
  linarith only [hdiff, hf_lb, hdist, hε_le_M, hM_pos]

/-- Arithmetic and slice-decomposition upper bound `< 2 * M_prob` on `Pr_{w ~ D}[w ∈ Large ∩ Close]`
for `prop_independence_after_cond`, extracted to keep tactic elaboration fast. -/
private theorem prop_independence_upper_bound {n d k R_max : ℕ} {γ M_prob : ℝ}
    (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM_pos : 0 < M_prob) (hM1 : M_prob ≤ 1)
    (D : PMF (BitString n)) (hD : IsSymmetric D)
    (T₀ : Finset (Fin n)) (hT₀_card : T₀.card ≤ R_max * k)
    (hn_2Rk : 2 * R_max * k + 2 ≤ n)
    (hn_big1 : ((8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob) ^ (800 * d) ≤ (n : ℝ))
    (Large : Set (BitString n)) (LargeT : Set (T₀ → Bool))
    (hpre : Large = T₀.restrict ⁻¹' LargeT)
    (hprod_le : ((biasedProduct n γ hγ0 hγ1).toOuterMeasure Large).toReal ≤ M_prob / 2) :
    (D.toOuterMeasure (Large ∩
      {y | |(weight y : ℝ) / (n : ℝ) - γ| < ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹})).toReal <
      2 * M_prob := by
  have h2mul : 2 * R_max * k = 2 * (R_max * k) := by ring
  have hT₀_lt : T₀.card < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hterm1 : (T₀.card : ℝ) * ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤ M_prob / 4 := by
    have hroot : (8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob ≤ (n : ℝ) ^ (1 / (800 * (d : ℝ))) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_big1
        (by positivity : (0 : ℝ) ≤ 1 / (800 * (d : ℝ)))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      have hexp : ((800 * d : ℕ) : ℝ) * (1 / (800 * (d : ℝ))) = 1 := by
        push_cast; exact mul_one_div_cancel (by positivity)
      rw [hexp, Real.rpow_one] at h1
      exact h1
    have hinv : ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        M_prob / (8 * (R_max * k + 1 : ℕ) : ℝ) := by
      have := inv_anti₀ (by positivity) hroot
      simpa [inv_div] using this
    have hT0r : (T₀.card : ℝ) ≤ ((R_max * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show T₀.card ≤ R_max * k + 1 by omega)
    calc
      (T₀.card : ℝ) * ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹
          ≤ ((R_max * k + 1 : ℕ) : ℝ) * (M_prob / (8 * (R_max * k + 1 : ℕ) : ℝ)) := by gcongr
      _ = M_prob / 8 := by
            have hne : ((R_max * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
      _ ≤ M_prob / 4 := by linarith only [hM_pos]
  have hterm2 : (T₀.card : ℝ) ^ 2 / ((n - T₀.card + 1 : ℕ) : ℝ) ≤ M_prob / 4 := by
    have hnhalf : (n : ℝ) / 2 ≤ ((n - T₀.card + 1 : ℕ) : ℝ) := by
      have h2T : 2 * T₀.card ≤ n := by omega
      have hnat : n ≤ 2 * (n - T₀.card + 1) := by omega
      have hr : (n : ℝ) ≤ 2 * ((n - T₀.card + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    have hroot2 : ((8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob) ^ 2 ≤ (n : ℝ) := by
      have hbase : 1 ≤ (8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob := by
        rw [one_le_div hM_pos]
        have : (1 : ℝ) ≤ (8 * (R_max * k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ 8 * (R_max * k + 1) by omega)
        linarith only [this, hM1]
      exact le_trans (pow_le_pow_right₀ hbase (by omega : 2 ≤ 800 * d)) hn_big1
    have hT0r : (T₀.card : ℝ) ≤ ((R_max * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show T₀.card ≤ R_max * k + 1 by omega)
    calc
      (T₀.card : ℝ) ^ 2 / ((n - T₀.card + 1 : ℕ) : ℝ)
          ≤ ((R_max * k + 1 : ℕ) : ℝ) ^ 2 / ((n : ℝ) / 2) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hT0r 2)
              (by positivity) hnhalf
      _ ≤ ((R_max * k + 1 : ℕ) : ℝ) ^ 2 /
            (((8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob) ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hroot2])
      _ = M_prob ^ 2 / 32 := by
            have hne : ((R_max * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp; ring
      _ ≤ M_prob / 4 := by nlinarith only [hM_pos, hM1]
  have hle_M := symmetric_blocks_inter_close_le hγ0 hγ1 hM_pos D hD T₀ hT₀_lt Large LargeT
    hpre hprod_le hterm1 hterm2
  linarith only [hle_M, hM_pos]

/-- Proposition 3.1 (`prop:independence_after_cond`): conditioning on `S = highDegInputs f A`
(`A ≥ 2^(100 d)`), for every `k ≤ log_2(1/ε) / C_d` and every `ρ : S → Bool`, there exist
`a_ρ : Fin (2^d + 1)` and `T_ρ ⊆ Fin n` of size `|T_ρ| ≤ O_{d, k, A}(1)` such that every
`k`-tuple of output bits outside `T_ρ` has distribution `U_{a_ρ / 2^d}^k`. -/
theorem prop_independence_after_cond :
    ∃ (c_abs : ℕ), 1 ≤ c_abs ∧
    ∀ d : ℕ, 1 ≤ d →
    ∃ (C_d N₀ : ℕ), 1 ≤ C_d ∧
    ∀ (k : ℕ) (A : ℝ), (2 : ℝ) ^ (100 * d) ≤ A →
    ∃ (B_T : ℕ),
    ∀ {m n : ℕ} (_ : N₀ ≤ n) {ε : ℝ} (_ : 0 < ε)
      (_ : ε < (2 : ℝ) ^ (-((c_abs * d : ℕ) : ℝ) * A))
      (_ : (k : ℝ) ≤ Real.logb 2 (1 / ε) / (C_d : ℝ))
      {f : BitString m → BitString n} (_ : IsLocal d f)
      {D : PMF (BitString n)} (_ : IsSymmetric D) (_ : dist (outputDist f) D ≤ ε)
      (ρ : highDegInputs f A → Bool),
      ∃ (a : Fin (2 ^ d + 1)) (T : Finset (Fin n)),
        T.card ≤ B_T ∧
        IsKWiseBiased (outputDist (restrictFuncSub f (highDegInputs f A) ρ)) T k
          ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)) := by
  classical
  -- Choose `c_abs` large enough so `dyadicWeightEpsConst ≤ 2^(c_C)` and `c_abs = 2 * c_C + 200`.
  let c_C : ℕ := Nat.ceil (Real.logb 2 (max dyadicWeightEpsConst 2)) + 1
  let c_abs : ℕ := 2 * c_C + 200
  refine ⟨c_abs, by omega, fun d hd => ?_⟩
  refine ⟨40 * d, 2 ^ (40000 * d ^ 2), by omega, fun k A hA => ?_⟩
  -- Explicit `B_T = max N_thresh (R_max * k)` depending only on `d, k, A`.
  let M_prob : ℝ := 1 / (32 * (2 : ℝ) ^ (d * Nat.ceil A) * (9 : ℝ) ^ (k * d))
  let R_max : ℕ := Nat.ceil ((2 : ℝ) ^ (2 * k * d) * Real.log (4 / M_prob)) + 1
  let N_small : ℕ :=
    max (Nat.ceil ((8 * (R_max * k + 1 : ℕ) / M_prob) ^ (800 * d)) + 2 * R_max * k + 2)
    (Nat.ceil ((Real.log (8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d +
      d * Nat.ceil A) / M_prob)) ^ 2) + 2 ^ 40)
  refine ⟨max N_small (R_max * k), ?_⟩
  intro m n hnN₀ ε hε_pos hε_lt hk_le f hf D hD hdist ρ
  let S := highDegInputs f A
  let fρ : BitString m → BitString n := restrictFuncSub f S ρ
  have hfρ : IsLocal d fρ := isLocal_restrictFuncSub hf S ρ
  -- If `n < N_small`, set `T = Finset.univ` (`|T| = n ≤ N_small ≤ B_T`) and `a = 0`!
  by_cases hn_small : n < N_small
  · refine ⟨⟨0, Nat.succ_pos _⟩, Finset.univ, by simp; omega, ?_⟩
    intro I hIdisj _
    have hIempty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => Finset.disjoint_left.mp hIdisj hx (Finset.mem_univ x))
    subst hIempty
    ext y
    have huniq : ∀ z : (∅ : Finset (Fin n)) → Bool, z = y :=
      fun z => funext (fun i => False.elim (Finset.notMem_empty i.1 i.2))
    have hsum1 : ∑ z : (∅ : Finset (Fin n)) → Bool, marginal (outputDist fρ) ∅ z = 1 := by
      simpa [tsum_fintype] using _root_.PMF.tsum_coe (marginal (outputDist fρ) ∅)
    have hsum2 : ∑ z : (∅ : Finset (Fin n)) → Bool,
        pi (fun _ : (∅ : Finset (Fin n)) =>
          biasedBit (((⟨0, Nat.succ_pos _⟩ : Fin (2 ^ d + 1)) : ℝ) / (2 : ℝ) ^ d) (by positivity)
            ((div_le_one (by positivity)).mpr
              (by exact_mod_cast Nat.lt_succ_iff.mp (⟨0, Nat.succ_pos _⟩ : Fin (2 ^ d + 1)).isLt)))
          z = 1 := by
      simp
    rw [Finset.sum_eq_single y (fun z _ hz => absurd (huniq z) hz)
      (fun h => absurd (Finset.mem_univ _) h)] at hsum1 hsum2
    rw [hsum1, hsum2]
  · -- Large `n ≥ N_small`: apply `dyadic_weight_after_cond` and bound disjoint bad `k`-tuples.
    push Not at hn_small
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hnN₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
    have hA_ge4 : 4 ≤ A := le_trans (by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ (100 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this) hA
    have hceilA_le : (Nat.ceil A : ℝ) ≤ 2 * A := by
      have := (Nat.ceil_lt_add_one hA_pos.le).le; linarith
    have hS_le_ceil : S.card ≤ d * Nat.ceil A := by
      have h1 := card_highDegInputs_le hn1 hf hA_pos
      have h2 : (S.card : ℝ) ≤ ((d * Nat.ceil A : ℕ) : ℝ) := by
        push_cast; exact le_trans h1 (mul_le_mul_of_nonneg_left (Nat.le_ceil A) (Nat.cast_nonneg _))
      exact_mod_cast h2
    -- Show `ε` and `exp (-n^0.9)` are tiny relative to `M_prob`.
    have hM_pos : 0 < M_prob := by simp only [M_prob]; positivity
    have h9kd_le : (9 : ℝ) ^ (k * d) ≤ (2 : ℝ) ^ (4 * k * d) := by
      rw [show (2 : ℝ) ^ (4 * k * d) = ((2 : ℝ) ^ 4) ^ (k * d) by rw [← pow_mul]; ring_nf]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hε_kd : ε ≤ 1 / (2 : ℝ) ^ (40 * k * d) := by
      have h1 : (40 * d : ℝ) * (k : ℝ) ≤ Real.logb 2 (1 / ε) := by
        have hpos : (0 : ℝ) < ((40 * d : ℕ) : ℝ) := by positivity
        have := (le_div_iff₀ hpos).mp hk_le
        push_cast at this; linarith
      have h2 : (2 : ℝ) ^ ((40 * d : ℝ) * (k : ℝ)) ≤ 1 / ε := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
      have h3 : (2 : ℝ) ^ (40 * k * d) = (2 : ℝ) ^ ((40 * d : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [h3, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hε_pos).mp h2
      linarith
    have hε_dA : ε < 1 / (2 : ℝ) ^ (((c_abs : ℝ) * (d : ℝ)) * A) := by
      have hrew : -((c_abs * d : ℕ) : ℝ) * A = -(((c_abs : ℝ) * (d : ℝ)) * A) := by
        push_cast; ring
      rw [hrew, Real.rpow_neg (by norm_num), ← one_div] at hε_lt
      exact hε_lt
    have hC0_le : dyadicWeightEpsConst ≤ (2 : ℝ) ^ ((c_C : ℝ) * (d : ℝ) * A) := by
      have h1 : dyadicWeightEpsConst ≤ max dyadicWeightEpsConst 2 := le_max_left _ _
      have h2 : max dyadicWeightEpsConst 2 ≤ (2 : ℝ) ^ (c_C : ℝ) := by
        have hpos : (0 : ℝ) < max dyadicWeightEpsConst 2 :=
          lt_of_lt_of_le (by norm_num) (le_max_right _ _)
        have hlog : Real.logb 2 (max dyadicWeightEpsConst 2) ≤ (c_C : ℝ) := by
          have := Nat.le_ceil (Real.logb 2 (max dyadicWeightEpsConst 2))
          simp only [c_C]; push_cast; linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at hpow
      have h3 : (2 : ℝ) ^ (c_C : ℝ) ≤ (2 : ℝ) ^ ((c_C : ℝ) * (d : ℝ) * A) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hc0 : (0 : ℝ) ≤ (c_C : ℝ) := Nat.cast_nonneg _
        have hdA : (1 : ℝ) ≤ (d : ℝ) * A := by nlinarith [hd1, hA_ge4]
        rw [mul_assoc]
        exact le_mul_of_one_le_right hc0 hdA
      exact le_trans h1 (le_trans h2 h3)
    -- Show `exp (-n^0.9)` is tiny: `8 * dyadicWeightEpsConst * 2^(20d + d*ceil A) * exp(-n^0.9) ≤
    -- M_prob`.
    have hexp_n_tiny :
        8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) *
          Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))) ≤ M_prob := by
      have harg_ge : Real.log (8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d +
        d * Nat.ceil A) / M_prob) ≤
          (n : ℝ) ^ (9 / 10 : ℝ) := by
        have hC_pos : 0 < dyadicWeightEpsConst := by linarith [dyadicWeightEpsConst_ge]
        let X : ℝ := Real.log (8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d +
          d * Nat.ceil A) / M_prob)
        have hn_ge_sq : X ^ 2 ≤ (n : ℝ) := by
          have h1 : Nat.ceil (X ^ 2) ≤ n :=
            le_trans (le_trans (Nat.le_add_right _ _) (le_max_right _ _)) hn_small
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        have hn_ge2 : (2 : ℝ) ^ 40 ≤ (n : ℝ) := by
          have h1 : 2 ^ 40 ≤ n :=
            le_trans (le_trans (Nat.le_add_left _ _) (le_max_right _ _)) hn_small
          exact_mod_cast h1
        by_cases hX0 : X ≤ 0
        · exact le_trans hX0 (Real.rpow_nonneg hn_pos.le _)
        · push Not at hX0
          have hsqrt : X ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.le_sqrt hX0.le hn_pos.le]
            exact hn_ge_sq
          have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num])
              (by norm_num)
          exact le_trans hsqrt hrpow
      have hC_pos : 0 < dyadicWeightEpsConst := by linarith [dyadicWeightEpsConst_ge]
      have h1 := Real.exp_le_exp.mpr harg_ge
      rw [Real.exp_log (by positivity)] at h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h2 := (div_le_iff₀ hM_pos).mp h1
      linarith
    -- Also `8 * dyadicWeightEpsConst * 2^(20d + d*ceil A) * ε ≤ M_prob` (using `ε = ε^(1/2) *
    -- ε^(1/2)`!).
    have hε_tiny :
        8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) * ε ≤ M_prob := by
      have hC_pos : 0 < dyadicWeightEpsConst := by linarith [dyadicWeightEpsConst_ge]
      have hsqrt_prod : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      have hε1 : Real.sqrt ε ≤ 1 / (2 : ℝ) ^ (20 * k * d) := by
        rw [Real.sqrt_le_left (by positivity), one_div_pow, ← pow_mul, show 20 * k * d * 2 =
          40 * k * d by ring]
        exact hε_kd
      have hε2 : Real.sqrt ε ≤ 1 / (2 : ℝ) ^ (((c_C : ℝ) + 100) * (d : ℝ) * A) := by
        rw [Real.sqrt_le_left (by positivity), one_div_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        have h200 : ((c_C : ℝ) + 100) * (d : ℝ) * A * (2 : ℕ) =
            ((c_abs : ℝ) * (d : ℝ)) * A := by
          simp only [c_abs]; push_cast; ring
        rw [h200]; exact hε_dA.le
      -- Combine: `256 * C0 * 2^(20 d + 2 * d * ceil A) * 9^(kd) * ε ≤ 1`.
      have hfactor1 : 256 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + 2 * (d * Nat.ceil A)) *
          Real.sqrt ε ≤ 1 := by
        have hpow_le : (2 : ℝ) ^ (20 * d + 2 * (d * Nat.ceil A)) ≤
          (2 : ℝ) ^ (24 * (d : ℝ) * A) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have h256 : (256 : ℝ) ≤ (2 : ℝ) ^ (76 * (d : ℝ) * A) := by
          have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
          rw [this]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        calc
          256 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + 2 * (d * Nat.ceil A)) * Real.sqrt ε
              ≤ (2 : ℝ) ^ (76 * (d : ℝ) * A) * (2 : ℝ) ^ ((c_C : ℝ) * (d : ℝ) * A) *
                  (2 : ℝ) ^ (24 * (d : ℝ) * A) *
                  (1 / (2 : ℝ) ^ (((c_C : ℝ) + 100) * (d : ℝ) * A)) := by
                gcongr
          _ = (2 : ℝ) ^ (76 * (d : ℝ) * A + (c_C : ℝ) * (d : ℝ) * A + 24 * (d : ℝ) * A) /
                (2 : ℝ) ^ (((c_C : ℝ) + 100) * (d : ℝ) * A) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), mul_one_div]
          _ = 1 := by
                have h100 : 76 * (d : ℝ) * A + (c_C : ℝ) * (d : ℝ) * A + 24 * (d : ℝ) * A =
                    ((c_C : ℝ) + 100) * (d : ℝ) * A := by ring
                rw [h100, div_self (by positivity)]
      have hfactor2 : (9 : ℝ) ^ (k * d) * Real.sqrt ε ≤ 1 := by
        calc
          (9 : ℝ) ^ (k * d) * Real.sqrt ε ≤
            (2 : ℝ) ^ (4 * k * d) * (1 / (2 : ℝ) ^ (20 * k * d)) := by
            gcongr
          _ ≤ (2 : ℝ) ^ (20 * k * d) * (1 / (2 : ℝ) ^ (20 * k * d)) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right d (by omega))) (by positivity)
          _ = 1 := by field_simp
      have hM_rew : M_prob = 1 / (32 * (2 : ℝ) ^ (d * Nat.ceil A) * (9 : ℝ) ^ (k * d)) := rfl
      rw [hM_rew, le_div_iff₀ (by positivity)]
      have hprod_le : (256 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d +
        2 * (d * Nat.ceil A)) * Real.sqrt ε) *
          ((9 : ℝ) ^ (k * d) * Real.sqrt ε) ≤ 1 * 1 :=
        mul_le_mul hfactor1 hfactor2 (by positivity) zero_le_one
      have hpow2 : (2 : ℝ) ^ (20 * d + d * Nat.ceil A) * (2 : ℝ) ^ (d * Nat.ceil A) =
          (2 : ℝ) ^ (20 * d + 2 * (d * Nat.ceil A)) := by
        rw [← pow_add]; congr 1; ring
      have hrew : 8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) * ε *
          (32 * (2 : ℝ) ^ (d * Nat.ceil A) * (9 : ℝ) ^ (k * d)) =
          (256 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + 2 * (d * Nat.ceil A)) * Real.sqrt ε) *
            ((9 : ℝ) ^ (k * d) * Real.sqrt ε) := by
        conv_lhs => rw [hsqrt_prod]
        rw [← hpow2]; ring
      linarith
    -- Apply `dyadic_weight_after_cond`!
    have hε_cond : 4 * dyadicWeightEpsConst * (2 : ℝ) ^ (d * Nat.ceil A) *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) < 1 := by
      have hM_lt : M_prob ≤ 1 / 32 := by
        simp only [M_prob]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d * Nat.ceil A) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (9 : ℝ) ^ (k * d) := one_le_pow₀ (by norm_num)
        nlinarith
      have h20 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * d) := one_le_pow₀ (by norm_num)
      have hsum : 8 * dyadicWeightEpsConst * (2 : ℝ) ^ (20 * d + d * Nat.ceil A) *
          (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤ 2 * M_prob := by linarith
      have hpow : (2 : ℝ) ^ (20 * d + d * Nat.ceil A) =
          (2 : ℝ) ^ (20 * d) * (2 : ℝ) ^ (d * Nat.ceil A) := pow_add _ _ _
      rw [hpow] at hsum
      have hC_pos : 0 < dyadicWeightEpsConst := by linarith [dyadicWeightEpsConst_ge]
      have hnn : 0 ≤ dyadicWeightEpsConst * (2 : ℝ) ^ (d * Nat.ceil A) *
          (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by positivity
      nlinarith
    obtain ⟨a, ha_conc⟩ := dyadic_weight_after_cond hd hA hf hD hdist hnN₀ hε_cond ρ
    let γ : ℝ := (a : ℝ) / (2 : ℝ) ^ d
    have hγ0 : 0 ≤ γ := by simp only [γ]; positivity
    have hγ1 : γ ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)
    -- Pick a maximal family `F` of pairwise disjoint bad `≤ k`-tuples in `Fin n`!
    let IsBad : Finset (Fin n) → Prop := fun I =>
      I.card ≤ k ∧ marginal (outputDist fρ) I ≠ pi (fun _ : I => biasedBit γ hγ0 hγ1)
    let Families : Finset (Finset (Finset (Fin n))) :=
      Finset.univ.filter (fun F => (∀ I ∈ F, IsBad I) ∧
        (F : Set (Finset (Fin n))).Pairwise Disjoint)
    have hEmpty_mem : (∅ : Finset (Finset (Fin n))) ∈ Families := by simp [Families]
    obtain ⟨F, hF_mem, hF_max⟩ := Families.exists_max_image Finset.card ⟨∅, hEmpty_mem⟩
    obtain ⟨hF_bad, hF_disj⟩ := (Finset.mem_filter.mp hF_mem).2
    let T : Finset (Fin n) := F.biUnion id
    have hT_biased : IsKWiseBiased (outputDist fρ) T k γ hγ0 hγ1 := by
      intro I hIdisj hIk
      by_contra hne
      have hIbad : IsBad I := ⟨hIk, hne⟩
      have hI_notin : I ∉ F := by
        intro hmem
        have hsub : I ⊆ T := Finset.subset_biUnion_of_mem id hmem
        have hIempty : I = ∅ :=
          disjoint_self.mp (Finset.disjoint_of_subset_right hsub hIdisj)
        subst hIempty
        apply hne
        ext y
        have huniq : ∀ z : (∅ : Finset (Fin n)) → Bool, z = y :=
          fun z => funext (fun i => False.elim (Finset.notMem_empty i.1 i.2))
        have hsum1 : ∑ z : (∅ : Finset (Fin n)) → Bool, marginal (outputDist fρ) ∅ z = 1 := by
          simpa [tsum_fintype] using _root_.PMF.tsum_coe (marginal (outputDist fρ) ∅)
        have hsum2 : ∑ z : (∅ : Finset (Fin n)) → Bool,
            pi (fun _ : (∅ : Finset (Fin n)) => biasedBit γ hγ0 hγ1) z = 1 := by
          simp
        rw [Finset.sum_eq_single y (fun z _ hz => absurd (huniq z) hz)
          (fun h => absurd (Finset.mem_univ _) h)] at hsum1 hsum2
        rw [hsum1, hsum2]
      have hins_mem : insert I F ∈ Families := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro J hJ
          rcases Finset.mem_insert.mp hJ with rfl | hJF
          · exact hIbad
          · exact hF_bad J hJF
        · rw [Finset.coe_insert]
          refine Set.pairwise_insert.mpr ⟨hF_disj, fun J hJF _ => ?_⟩
          have hJsub : J ⊆ T := Finset.subset_biUnion_of_mem id hJF
          have hIJ : Disjoint I J := Finset.disjoint_of_subset_right hJsub hIdisj
          exact ⟨hIJ, hIJ.symm⟩
      have hle := hF_max (insert I F) hins_mem
      rw [Finset.card_insert_of_notMem hI_notin] at hle
      omega
    -- It suffices to show `F.card ≤ R_max`, which gives `T.card ≤ F.card * k ≤ R_max * k ≤ B_T`!
    suffices hF_le : F.card ≤ R_max by
      refine ⟨a, T, ?_, hT_biased⟩
      have hT_le : T.card ≤ F.card * k := by
        calc
          T.card ≤ ∑ I ∈ F, I.card := Finset.card_biUnion_le
          _ ≤ ∑ _I ∈ F, k := Finset.sum_le_sum (fun I hI => (hF_bad I hI).1)
          _ = F.card * k := by simp
      exact le_trans hT_le (le_trans (Nat.mul_le_mul_right k hF_le) (le_max_right _ _))
    -- Proof by contradiction: assume `R_max < F.card`, pick a subset `F₀ ⊆ F` of size `R_max`!
    by_contra hF_gt
    push Not at hF_gt
    obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := Finset.exists_subset_card_eq hF_gt.le
    let T₀ : Finset (Fin n) := F₀.biUnion id
    have hT₀_card : T₀.card ≤ R_max * k := by
      calc
        T₀.card ≤ ∑ I ∈ F₀, I.card := Finset.card_biUnion_le
        _ ≤ ∑ _I ∈ F₀, k := Finset.sum_le_sum (fun I hI => (hF_bad I (hF₀_sub hI)).1)
        _ = R_max * k := by simp [hF₀_card]
    -- For each `I ∈ F₀`, choose the optimal distinguishing event `W_I ⊆ (I → Bool)` with gap `≥
    -- 2^(-kd)`.
    have hW_exists : ∀ I ∈ F₀, ∃ W : Set (I → Bool),
        ((pi (fun _ : I => biasedBit γ hγ0 hγ1)).toOuterMeasure W).toReal + 1 / (2 : ℝ) ^ (k * d) ≤
        ((marginal (outputDist fρ) I).toOuterMeasure W).toReal := by
      intro I hI
      have hbad := hF_bad I (hF₀_sub hI)
      have hdist_ge := dist_marginal_ge_granularity hfρ I hbad.1 a hbad.2
      obtain ⟨_, W, hW⟩ := tvdist_eq_max_event (marginal (outputDist fρ) I)
        (pi (fun _ : I => biasedBit γ hγ0 hγ1))
      exact ⟨W, by linarith⟩
    choose W hW using hW_exists
    -- Define `P : BitString n → ℝ := ∑ I ∈ F₀, 1_{I.restrict y ∈ W I}` and `P_in(x) = P (fρ x)`.
    let P_I : ∀ I ∈ F₀, BitString n → ℝ := fun I hI y => if I.restrict y ∈ W I hI then 1 else 0
    let P : BitString n → ℝ := fun y => ∑ I ∈ F₀.attach, P_I I.1 I.2 y
    let μ_prod : ℝ := ∑ I ∈ F₀.attach,
      ((pi (fun _ : I.1 => biasedBit γ hγ0 hγ1)).toOuterMeasure (W I.1 I.2)).toReal
    -- `P ∘ fρ ∈ lowDegree ℝ (Fin m) (k * d)`.
    have hP_deg : (fun x => P (fρ x)) ∈ lowDegree ℝ (Fin m) (k * d) := by
      have hP_eq : (fun x : BitString m => P (fρ x)) =
          ∑ I ∈ F₀.attach, fun x : BitString m => P_I I.1 I.2 (fρ x) := by
        ext x; simp [P, Finset.sum_apply]
      rw [hP_eq]
      refine sum_mem_lowDegree F₀.attach (fun I _ => ?_)
      let D_I : Finset (Fin m) := I.1.biUnion (depInputs fρ)
      have hD_le : D_I.card ≤ k * d := by
        calc
          D_I.card ≤ ∑ i ∈ I.1, (depInputs fρ i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ I.1, d := Finset.sum_le_sum (fun i _ => hfρ i)
          _ = I.1.card * d := by simp
          _ ≤ k * d := Nat.mul_le_mul_right d (hF_bad I.1 (hF₀_sub I.2)).1
      refine lowDegree_mono hD_le (mem_lowDegree_of_depends_on D_I (fun x => P_I I.1 I.2 (fρ x)) ?_)
      intro x y hxy
      have hres : I.1.restrict (fρ x) = I.1.restrict (fρ y) := by
        ext i
        exact eq_of_eq_on_depInputs fρ (fun j hj => hxy j (Finset.mem_biUnion.mpr ⟨i.1, i.2, hj⟩))
      simp [P_I, hres]
    -- Mean gap: `𝔼_x [P (fρ x)] ≥ μ_prod + R_max / 2^(k * d)`.
    have hmean_P : μ_prod + (R_max : ℝ) / (2 : ℝ) ^ (k * d) ≤ 𝔼 x : BitString m, P (fρ x) := by
      simp only [P]
      rw [Finset.expect_sum_comm]
      have hterm : ∀ I ∈ F₀.attach,
          ((pi (fun _ : I.1 => biasedBit γ hγ0 hγ1)).toOuterMeasure (W I.1 I.2)).toReal +
            1 / (2 : ℝ) ^ (k * d) ≤
          𝔼 x : BitString m, P_I I.1 I.2 (fρ x) := by
        intro I _
        have hEq : (𝔼 x : BitString m, P_I I.1 I.2 (fρ x)) =
            ((marginal (outputDist fρ) I.1).toOuterMeasure (W I.1 I.2)).toReal := by
          rw [marginal_outputDist, _root_.PMF.toOuterMeasure_map_apply,
            toOuterMeasure_uniformOfFintype_toReal, Finset.expect_eq_sum_div_card,
            Finset.card_univ, Finset.card_filter]
          push_cast
          refine congrArg (· / _) (Finset.sum_congr rfl (fun x _ => by simp [P_I]))
        rw [hEq]
        exact hW I.1 I.2
      calc
        μ_prod + (R_max : ℝ) / (2 : ℝ) ^ (k * d)
            = ∑ I ∈ F₀.attach,
                (((pi (fun _ : I.1 => biasedBit γ hγ0 hγ1)).toOuterMeasure (W I.1 I.2)).toReal +
                  1 / (2 : ℝ) ^ (k * d)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, hF₀_card,
                  nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ I ∈ F₀.attach, 𝔼 x : BitString m, P_I I.1 I.2 (fρ x) := Finset.sum_le_sum hterm
    -- Define the "large & close to γ" event on `BitString n`.
    let Large : Set (BitString n) := {y | μ_prod + (R_max : ℝ) / (2 : ℝ) ^ (k * d) ≤ P y}
    let Close : Set (BitString n) :=
      {y | |(weight y : ℝ) / (n : ℝ) - γ| < ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹}
    -- Lower bound on `Pr_{w ~ D}[w ∈ Large ∩ Close]` via Fact 2.10 + `dyadic_weight_after_cond`!
    have hD_lb : 2 * M_prob ≤ (D.toOuterMeasure (Large ∩ Close)).toReal := by
      have hlow := lowDegree_prob_ge_expect hP_deg
      have hLarge_fρ : 1 / (4 * (9 : ℝ) ^ (k * d)) ≤
          ((outputDist fρ).toOuterMeasure Large).toReal := by
        rw [outputDist_toOuterMeasure]
        refine le_trans hlow (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((uniformOfFintype (BitString m)).toOuterMeasure.mono (fun x hx => le_trans hmean_P hx)))
      have hcomp : Closeᶜ =
          {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤ |(weight y : ℝ) / (n : ℝ) - γ|} := by
        ext y; simp [Close]
      exact prop_independence_lower_bound hε_pos hM_pos rfl f D hdist S ρ hS_le_ceil
        hε_tiny hexp_n_tiny Large Close hLarge_fρ (by rwa [hcomp])
    -- Upper bound on `Pr_{w ~ D}[w ∈ Large ∩ Close]` via slice decomposition +
    -- `dist_marginal_sliceUniform_biasedProduct_le` + Hoeffding!
    have hD_ub : (D.toOuterMeasure (Large ∩ Close)).toReal < 2 * M_prob := by
      have hhoeff_Large : ((biasedProduct n γ hγ0 hγ1).toOuterMeasure Large).toReal ≤
          M_prob / 2 := by
        have hF₀_pos : 1 ≤ F₀.card := by rw [hF₀_card]; simp [R_max]
        have hhoeff := biasedProduct_blocks_hoeffding hγ0 hγ1 F₀ hF₀_pos
          (fun I₁ hI₁ I₂ hI₂ hne => hF_disj (hF₀_sub hI₁) (hF₀_sub hI₂) hne) W
          (δ := 1 / (2 : ℝ) ^ (k * d)) (by positivity)
        have hset_eq : {y : BitString n | μ_prod + (F₀.card : ℝ) * (1 / (2 : ℝ) ^ (k * d)) ≤
            ∑ I ∈ F₀.attach, if I.1.restrict y ∈ W I.1 I.2 then 1 else 0} = Large := by
          ext y
          simp only [Large, P, P_I, hF₀_card, mul_one_div, Set.mem_ofPred_eq]
        dsimp only at hhoeff
        rw [hset_eq, hF₀_card] at hhoeff
        refine le_trans hhoeff ?_
        have hR_ge : (2 : ℝ) ^ (2 * k * d) * Real.log (4 / M_prob) ≤ (R_max : ℝ) := by
          have := Nat.le_ceil ((2 : ℝ) ^ (2 * k * d) * Real.log (4 / M_prob))
          simp only [R_max]; push_cast; linarith
        have hexp_le : -(2 * (R_max : ℝ) * (1 / (2 : ℝ) ^ (k * d)) ^ 2) ≤
            Real.log (M_prob / 2) := by
          have hpow : ((1 / (2 : ℝ) ^ (k * d)) ^ 2) = 1 / (2 : ℝ) ^ (2 * k * d) := by
            rw [one_div_pow, ← pow_mul]; congr 1; ring
          have hlog_neg : Real.log (M_prob / 2) = -Real.log (2 / M_prob) := by
            rw [← Real.log_inv, inv_div]
          have hlog_le : Real.log (2 / M_prob) ≤ Real.log (4 / M_prob) :=
            Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hM_pos.le)
          rw [hpow, hlog_neg]
          have h1 : Real.log (4 / M_prob) ≤ (R_max : ℝ) / (2 : ℝ) ^ (2 * k * d) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          have hrew : -(2 * (R_max : ℝ) * (1 / (2 : ℝ) ^ (2 * k * d))) =
              -(2 * ((R_max : ℝ) / (2 : ℝ) ^ (2 * k * d))) := by ring
          rw [hrew]
          have hlog_pos : 0 ≤ Real.log (4 / M_prob) := by
            refine Real.log_nonneg ?_
            rw [one_le_div hM_pos]
            simp only [M_prob]
            have : (1 : ℝ) / (32 * (2 : ℝ) ^ (d * Nat.ceil A) * (9 : ℝ) ^ (k * d)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (d * Nat.ceil A) := one_le_pow₀ (by norm_num)
              have h2' : (1 : ℝ) ≤ (9 : ℝ) ^ (k * d) := one_le_pow₀ (by norm_num)
              nlinarith
            linarith
          linarith
        calc
          Real.exp (-(2 * (R_max : ℝ) * (1 / (2 : ℝ) ^ (k * d)) ^ 2))
              ≤ Real.exp (Real.log (M_prob / 2)) := Real.exp_le_exp.mpr hexp_le
          _ = M_prob / 2 := Real.exp_log (by positivity)
      let LargeT : Set (T₀ → Bool) :=
        {z | μ_prod + (R_max : ℝ) / (2 : ℝ) ^ (k * d) ≤
          ∑ I ∈ F₀.attach, if (fun i : I.1 => z ⟨i.1, Finset.mem_biUnion.mpr ⟨I.1, I.2, i.2⟩⟩) ∈
            W I.1 I.2 then (1 : ℝ) else 0}
      have hpreL : Large = T₀.restrict ⁻¹' LargeT := by ext y; rfl
      have hM1 : M_prob ≤ 1 := by
        simp only [M_prob]
        rw [div_le_one (by positivity)]
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (d * Nat.ceil A) := one_le_pow₀ (by norm_num)
        have h2' : (1 : ℝ) ≤ (9 : ℝ) ^ (k * d) := one_le_pow₀ (by norm_num)
        nlinarith only [h1', h2']
      have hn_2Rk : 2 * R_max * k + 2 ≤ n :=
        le_trans (le_trans (Nat.le_add_left _ _) (le_max_left _ _)) hn_small
      have hn_big1 : ((8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob) ^ (800 * d) ≤ (n : ℝ) := by
        have h1 : Nat.ceil (((8 * (R_max * k + 1 : ℕ) : ℝ) / M_prob) ^ (800 * d)) ≤ n :=
          le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            (le_max_left _ _)) hn_small
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      exact prop_independence_upper_bound hd hγ0 hγ1 hM_pos hM1 D hD T₀ hT₀_card hn_2Rk hn_big1
        Large LargeT hpreL hhoeff_Large
    exact absurd hD_ub (not_lt.mpr hD_lb)

end

end Papers.arxiv_2511_14127
