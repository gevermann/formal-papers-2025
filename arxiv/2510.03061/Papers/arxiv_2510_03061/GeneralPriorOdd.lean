module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.OddTrace
public import Papers.arxiv_2510_03061.OddTraceMain
public import Papers.arxiv_2510_03061.OddCross
public import Papers.arxiv_2510_03061.Detection
public import Papers.arxiv_2510_03061.GeneralPrior

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# General-Prior Extension for Odd-`r` Tensor PCA Detection

This module proves the odd-`r` general-prior planted Rayleigh bound
(`planted_kikuchiOdd_general_rayleigh`) and `thm_general_prior_odd` (`main.tex:403-404`).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff Matrix

section GeneralPriorDetection

private theorem planted_kikuchiOdd_general_quad {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓr : 2 * r ≤ ℓ) (v w : Fin n → ℝ)
    (hwv : ∀ i, w i * v i = (w i) ^ 2) (hav : ∀ i, (w i) ^ 2 ≤ (v i) ^ 2) :
    let h := r / 2
    (((ℓ + r) * (ℓ + 2 * h).choose h * (ℓ + h).choose h * ℓ.choose h * (ℓ - h).choose h : ℕ) : ℝ) *
        elemSymPoly (fun i ↦ (w i) ^ 2) (ℓ + r) ≤
      plantedTestVec (ℓ := ℓ) w ⬝ᵥ
        (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ plantedTestVec w) := by
  classical
  intro h
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  let a : Fin n → ℝ := fun i ↦ (w i) ^ 2
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ sq_nonneg _
  let mult : ℕ := (ℓ + r) * (ℓ + 2 * h).choose h * (ℓ + h).choose h * ℓ.choose h * (ℓ - h).choose h
  let Triples := (Finset.univ : Finset (SubsetIdx n ℓ × SubsetIdx n ℓ)).filter
    (fun p ↦ (p.1.1 ∆ p.2.1).card = 2 * r - 2) |>.sigma
    fun p ↦ kikuchiOddStepSet (r := r) p.1 p.2
  have hterm_ge : ∀ (I J : SubsetIdx n ℓ) (hIJ : (I.1 ∆ J.1).card = 2 * r - 2)
      (cfg : Fin n × Finset (Fin n) × Finset (Fin n))
      (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J),
      (∏ i ∈ insert cfg.1 (I.1 ∪ J.1), a i) ≤
      plantedTestVec w I *
        (plantedTensor v ⟨kikuchiOddEdge₁ cfg, card_kikuchiOddEdge₁ hr hIJ hcfg⟩ *
         plantedTensor v ⟨kikuchiOddEdge₂ I J cfg, card_kikuchiOddEdge₂ hr hIJ hcfg⟩) *
        plantedTestVec w J := by
    intro I J hIJ cfg hcfg
    simp only [plantedTestVec_apply]
    have hdisj : Disjoint (I.1 \ J.1) (J.1 \ I.1) := disjoint_sdiff_sdiff
    have hcfg' := hcfg
    simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg'
    have hw_not1 : cfg.1 ∉ cfg.2.1 ∪ cfg.2.2 := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hcfg'.1 (Or.inl (Finset.mem_sdiff.mp (hcfg'.2.1.1 h1)).1)
      · exact hcfg'.1 (Or.inr (Finset.mem_sdiff.mp (hcfg'.2.2.1 h2)).1)
    have hw_not2 : cfg.1 ∉ ((I.1 \ J.1) \ cfg.2.1) ∪ ((J.1 \ I.1) \ cfg.2.2) := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hcfg'.1 (Or.inl (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1)
      · exact hcfg'.1 (Or.inr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1)
    have hw_notU : cfg.1 ∉ I.1 ∪ J.1 := fun hm ↦ hcfg'.1 (Finset.mem_union.mp hm)
    have hd1 : Disjoint cfg.2.1 cfg.2.2 := Disjoint.mono hcfg'.2.1.1 hcfg'.2.2.1 hdisj
    have hd2 : Disjoint ((I.1 \ J.1) \ cfg.2.1) ((J.1 \ I.1) \ cfg.2.2) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
    have he1 : (∏ i ∈ kikuchiOddEdge₁ cfg, v i) =
        v cfg.1 * ((∏ i ∈ cfg.2.1, v i) * (∏ i ∈ cfg.2.2, v i)) := by
      rw [kikuchiOddEdge₁_eq_insert, Finset.prod_insert hw_not1, Finset.prod_union hd1]
    have he2 : (∏ i ∈ kikuchiOddEdge₂ I J cfg, v i) =
        v cfg.1 * ((∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i)) := by
      rw [kikuchiOddEdge₂_eq_insert, Finset.prod_insert hw_not2, Finset.prod_union hd2]
    have hI_prod : (∏ i ∈ I.1, w i) =
        (∏ i ∈ cfg.2.1, w i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hcfg'.2.1.1,
        ← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hJ_prod : (∏ i ∈ J.1, w i) =
        (∏ i ∈ cfg.2.2, w i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, w i) * (∏ i ∈ I.1 ∩ J.1, w i) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hcfg'.2.2.1,
        Finset.inter_comm I.1 J.1,
        ← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hU_prod : (∏ i ∈ I.1 ∪ J.1, a i) =
        (∏ i ∈ cfg.2.1, a i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, a i) *
        (∏ i ∈ cfg.2.2, a i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, a i) *
        (∏ i ∈ I.1 ∩ J.1, a i) := by
      have h1 : I.1 ∪ J.1 = (I.1 \ J.1) ∪ (J.1 \ I.1) ∪ (I.1 ∩ J.1) := by
        ext i; simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hd_u : Disjoint ((I.1 \ J.1) ∪ (J.1 \ I.1)) (I.1 ∩ J.1) :=
        Finset.disjoint_union_left.mpr
          ⟨disjoint_sdiff_self_left.mono_right Finset.inter_subset_right, by
            rw [Finset.inter_comm]
            exact disjoint_sdiff_self_left.mono_right Finset.inter_subset_right⟩
      have hA : (∏ i ∈ I.1 \ J.1, a i) = (∏ i ∈ cfg.2.1, a i) *
          (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, a i) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hcfg'.2.1.1]
      have hB : (∏ i ∈ J.1 \ I.1, a i) = (∏ i ∈ cfg.2.2, a i) *
          (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, a i) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hcfg'.2.2.1]
      rw [h1, Finset.prod_union hd_u, Finset.prod_union hdisj, hA, hB]
      ring
    have hp : ∀ S : Finset (Fin n), (∏ i ∈ S, w i) * (∏ i ∈ S, v i) = ∏ i ∈ S, a i := fun S ↦ by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ hwv i
    have hpw : ∀ S : Finset (Fin n), (∏ i ∈ S, w i) * (∏ i ∈ S, w i) = ∏ i ∈ S, a i := fun S ↦ by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by simp [a, sq]
    rw [he1, he2, hI_prod, hJ_prod, Finset.prod_insert hw_notU, hU_prod]
    have hprod_eq :
        (∏ i ∈ cfg.2.1, w i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i) *
        (v cfg.1 * ((∏ i ∈ cfg.2.1, v i) * (∏ i ∈ cfg.2.2, v i)) *
          (v cfg.1 * ((∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i) *
            (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i)))) *
        ((∏ i ∈ cfg.2.2, w i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, w i) * (∏ i ∈ I.1 ∩ J.1, w i)) =
        (v cfg.1) ^ 2 * ((∏ i ∈ cfg.2.1, a i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, a i) *
          (∏ i ∈ cfg.2.2, a i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, a i) *
          (∏ i ∈ I.1 ∩ J.1, a i)) := by
      calc _ = (v cfg.1 * v cfg.1) *
            ((∏ i ∈ cfg.2.1, w i) * (∏ i ∈ cfg.2.1, v i)) *
            ((∏ i ∈ (I.1 \ J.1) \ cfg.2.1, w i) * (∏ i ∈ (I.1 \ J.1) \ cfg.2.1, v i)) *
            ((∏ i ∈ cfg.2.2, w i) * (∏ i ∈ cfg.2.2, v i)) *
            ((∏ i ∈ (J.1 \ I.1) \ cfg.2.2, w i) * (∏ i ∈ (J.1 \ I.1) \ cfg.2.2, v i)) *
            ((∏ i ∈ I.1 ∩ J.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i)) := by ring
        _ = _ := by rw [hp, hp, hp, hp, hpw]; ring
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right (hav cfg.1) (by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_ <;>
        exact Finset.prod_nonneg fun _ _ ↦ ha0 _)
  have hsum_ge : ∑ x ∈ Triples, (∏ i ∈ insert x.2.1 (x.1.1.1 ∪ x.1.2.1), a i) ≤
      plantedTestVec (ℓ := ℓ) w ⬝ᵥ
        (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ plantedTestVec w) := by
    simp only [dotProduct, Matrix.mulVec, kikuchiMatrixOdd_apply]
    dsimp only [Triples]
    rw [Finset.sum_sigma, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    by_cases hIJ : (I.1 ∆ J.1).card = 2 * r - 2
    · rw [ite_eq_left hIJ, dite_eq_left ⟨hr, hIJ⟩, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_attach (s := kikuchiOddStepSet (r := r) I J)]
      refine Finset.sum_le_sum fun cfg _ ↦ ?_
      have := hterm_ge I J hIJ cfg.1 cfg.2
      linarith
    · rw [ite_eq_right hIJ, dite_eq_right (fun hc ↦ hIJ hc.2)]; simp
  refine le_trans ?_ hsum_ge
  let Fib (U : SubsetIdx n (ℓ + r)) :=
    Triples.filter fun x ↦ insert x.2.1 (x.1.1.1 ∪ x.1.2.1) = U.1
  have hpart : ∑ x ∈ Triples, (∏ i ∈ insert x.2.1 (x.1.1.1 ∪ x.1.2.1), a i) =
      ∑ U : SubsetIdx n (ℓ + r), ∑ x ∈ Fib U, (∏ i ∈ insert x.2.1 (x.1.1.1 ∪ x.1.2.1), a i) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.Subset.antisymm ?_ ?_) fun _ _ ↦ rfl
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hcfg⟩
        have hIJ := (Finset.mem_filter.mp hp).2
        have hcfg' := hcfg
        simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg'
        have hsd : (x.1.1.1 \ x.1.2.1).card = 2 * h := by
          have := card_symmDiff_eq_two_mul_card_sdiff (x.1.1.2.trans x.1.2.2.symm); omega
        have hUc : (insert x.2.1 (x.1.1.1 ∪ x.1.2.1)).card = ℓ + r := by
          have hw : x.2.1 ∉ x.1.1.1 ∪ x.1.2.1 := fun hm ↦ hcfg'.1 (Finset.mem_union.mp hm)
          rw [Finset.card_insert_of_notMem hw, ← Finset.sdiff_union_self_eq_union,
            Finset.card_union_of_disjoint disjoint_sdiff_self_left, hsd, x.1.2.2]; omega
        exact Finset.mem_biUnion.mpr ⟨⟨insert x.2.1 (x.1.1.1 ∪ x.1.2.1), hUc⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨U, _, hU⟩
        exact (Finset.mem_filter.mp hU).1
    · intro U₁ _ U₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
      exact hne (Subtype.ext ((Finset.mem_filter.mp hx₁).2.symm.trans
        (Finset.mem_filter.mp hx₂).2))
  refine le_of_eq ?_
  rw [hpart, elemSymPoly_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hconst : ∀ x ∈ Fib U, (∏ i ∈ insert x.2.1 (x.1.1.1 ∪ x.1.2.1), a i) = ∏ i ∈ U.1, a i :=
    fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfib_card : (Fib U).card = mult := by
    let Choice := U.1.sigma fun t ↦
      ((U.1.erase t).powersetCard h).sigma fun S₁ ↦
      (((U.1.erase t) \ S₁).powersetCard h).sigma fun S₂ ↦
      ((((U.1.erase t) \ S₁) \ S₂).powersetCard h).sigma fun T₁ ↦
      (((((U.1.erase t) \ S₁) \ S₂) \ T₁).powersetCard h)
    have hC : Choice.card = mult := by
      simp only [Choice, Finset.card_sigma]
      have h4 : ∀ t ∈ U.1, ∀ S₁ ∈ (U.1.erase t).powersetCard h,
          ∀ S₂ ∈ ((U.1.erase t) \ S₁).powersetCard h,
          ∀ T₁ ∈ (((U.1.erase t) \ S₁) \ S₂).powersetCard h,
          (((((U.1.erase t) \ S₁) \ S₂) \ T₁).powersetCard h).card = (ℓ - h).choose h := by
        intro t ht S₁ hS₁ S₂ hS₂ T₁ hT₁
        have m1 := Finset.mem_powersetCard.mp hS₁
        have m2 := Finset.mem_powersetCard.mp hS₂
        have m3 := Finset.mem_powersetCard.mp hT₁
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset m3.1,
          Finset.card_sdiff_of_subset m2.1, Finset.card_sdiff_of_subset m1.1,
          Finset.card_erase_of_mem ht, U.2, m1.2, m2.2, m3.2]
        congr 1; omega
      have h3 : ∀ t ∈ U.1, ∀ S₁ ∈ (U.1.erase t).powersetCard h,
          ∀ S₂ ∈ ((U.1.erase t) \ S₁).powersetCard h,
          (∑ T₁ ∈ (((U.1.erase t) \ S₁) \ S₂).powersetCard h,
            (((((U.1.erase t) \ S₁) \ S₂) \ T₁).powersetCard h).card) =
          ℓ.choose h * (ℓ - h).choose h := by
        intro t ht S₁ hS₁ S₂ hS₂
        have m1 := Finset.mem_powersetCard.mp hS₁
        have m2 := Finset.mem_powersetCard.mp hS₂
        rw [Finset.sum_congr rfl (h4 t ht S₁ hS₁ S₂ hS₂), Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, Finset.card_sdiff_of_subset m2.1,
          Finset.card_sdiff_of_subset m1.1, Finset.card_erase_of_mem ht, U.2, m1.2, m2.2]
        congr 1; congr 1; omega
      have h2 : ∀ t ∈ U.1, ∀ S₁ ∈ (U.1.erase t).powersetCard h,
          (∑ S₂ ∈ ((U.1.erase t) \ S₁).powersetCard h,
            ∑ T₁ ∈ (((U.1.erase t) \ S₁) \ S₂).powersetCard h,
              (((((U.1.erase t) \ S₁) \ S₂) \ T₁).powersetCard h).card) =
          (ℓ + h).choose h * (ℓ.choose h * (ℓ - h).choose h) := by
        intro t ht S₁ hS₁
        have m1 := Finset.mem_powersetCard.mp hS₁
        rw [Finset.sum_congr rfl (h3 t ht S₁ hS₁), Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, Finset.card_sdiff_of_subset m1.1,
          Finset.card_erase_of_mem ht, U.2, m1.2]
        congr 1; congr 1; omega
      have h1 : ∀ t ∈ U.1,
          (∑ S₁ ∈ (U.1.erase t).powersetCard h,
            ∑ S₂ ∈ ((U.1.erase t) \ S₁).powersetCard h,
            ∑ T₁ ∈ (((U.1.erase t) \ S₁) \ S₂).powersetCard h,
              (((((U.1.erase t) \ S₁) \ S₂) \ T₁).powersetCard h).card) =
          (ℓ + 2 * h).choose h * ((ℓ + h).choose h * (ℓ.choose h * (ℓ - h).choose h)) := by
        intro t ht
        rw [Finset.sum_congr rfl (h2 t ht), Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, Finset.card_erase_of_mem ht, U.2]
        congr 1; congr 1; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, U.2]
      dsimp only [mult]; ring
    rw [← hC]
    refine Finset.card_bij
      (fun x _ ↦ ⟨x.2.1, ⟨x.2.2.1, ⟨(x.1.1.1 \ x.1.2.1) \ x.2.2.1,
        ⟨x.2.2.2, (x.1.2.1 \ x.1.1.1) \ x.2.2.2⟩⟩⟩⟩)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · have hxT := (Finset.mem_filter.mp hx).1
      have hxU := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_sigma.mp hxT with ⟨hp, hcfg⟩
      have hIJ := (Finset.mem_filter.mp hp).2
      have hcfg' := hcfg
      simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg'
      have hsd1 : (x.1.1.1 \ x.1.2.1).card = 2 * h := by
        have := card_symmDiff_eq_two_mul_card_sdiff (x.1.1.2.trans x.1.2.2.symm); omega
      have hsd2 : (x.1.2.1 \ x.1.1.1).card = 2 * h := by
        have := card_symmDiff_eq_two_mul_card_sdiff (x.1.2.2.trans x.1.1.2.symm)
        rw [symmDiff_comm] at this; omega
      have hS2c : ((x.1.1.1 \ x.1.2.1) \ x.2.2.1).card = h := by
        rw [Finset.card_sdiff_of_subset hcfg'.2.1.1, hsd1, hcfg'.2.1.2]; omega
      have hT2c : ((x.1.2.1 \ x.1.1.1) \ x.2.2.2).card = h := by
        rw [Finset.card_sdiff_of_subset hcfg'.2.2.1, hsd2, hcfg'.2.2.2]; omega
      have hsubE : ∀ A ⊆ x.1.1.1 ∪ x.1.2.1, A ⊆ U.1.erase x.2.1 := fun A hA z hz ↦ by
        have hzU : z ∈ U.1 := hxU ▸ Finset.mem_insert_of_mem (hA hz)
        have hzne : z ≠ x.2.1 := fun heq ↦ hcfg'.1 (Finset.mem_union.mp (heq ▸ hA hz))
        exact Finset.mem_erase.mpr ⟨hzne, hzU⟩
      have hsubS1 : x.2.2.1 ⊆ U.1.erase x.2.1 :=
        hsubE _ (hcfg'.2.1.1.trans (Finset.sdiff_subset.trans Finset.subset_union_left))
      have hsubS2 : (x.1.1.1 \ x.1.2.1) \ x.2.2.1 ⊆ (U.1.erase x.2.1) \ x.2.2.1 := fun z hz ↦
        Finset.mem_sdiff.mpr ⟨hsubE _ (Finset.sdiff_subset.trans
          (Finset.sdiff_subset.trans Finset.subset_union_left)) hz, (Finset.mem_sdiff.mp hz).2⟩
      have hsubT1 : x.2.2.2 ⊆ ((U.1.erase x.2.1) \ x.2.2.1) \ ((x.1.1.1 \ x.1.2.1) \ x.2.2.1) :=
        fun z hz ↦ by
          have hzJI := hcfg'.2.2.1 hz
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hsubE _ (Finset.sdiff_subset.trans Finset.subset_union_right) hzJI,
              fun hz1 ↦ (Finset.mem_sdiff.mp hzJI).2 (Finset.mem_sdiff.mp (hcfg'.2.1.1 hz1)).1⟩,
            fun hz2 ↦ (Finset.mem_sdiff.mp hzJI).2
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz2).1).1⟩
      have hsubT2 : (x.1.2.1 \ x.1.1.1) \ x.2.2.2 ⊆
          (((U.1.erase x.2.1) \ x.2.2.1) \ ((x.1.1.1 \ x.1.2.1) \ x.2.2.1)) \ x.2.2.2 :=
        fun z hz ↦ by
          have hzJI := (Finset.mem_sdiff.mp hz).1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hsubE _ (Finset.sdiff_subset.trans Finset.subset_union_right) hzJI,
              fun hz1 ↦ (Finset.mem_sdiff.mp hzJI).2 (Finset.mem_sdiff.mp (hcfg'.2.1.1 hz1)).1⟩,
            fun hz2 ↦ (Finset.mem_sdiff.mp hzJI).2
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz2).1).1⟩,
            (Finset.mem_sdiff.mp hz).2⟩
      refine Finset.mem_sigma.mpr ⟨hxU ▸ Finset.mem_insert_self _ _,
        Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubS1, hcfg'.2.1.2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubS2, hS2c⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubT1, hcfg'.2.2.2⟩,
          Finset.mem_powersetCard.mpr ⟨hsubT2, hT2c⟩⟩⟩⟩⟩
    · have hU₁ := (Finset.mem_filter.mp hx₁).2
      have hU₂ := (Finset.mem_filter.mp hx₂).2
      rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1 with ⟨_, hcfg₁⟩
      rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hx₂).1 with ⟨_, hcfg₂⟩
      simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg₁ hcfg₂
      have ht : x₁.2.1 = x₂.2.1 := congrArg Sigma.fst heq
      have hf1 := congrArg Sigma.snd heq
      have hS1 : x₁.2.2.1 = x₂.2.2.1 := congrArg Sigma.fst hf1
      have hf2 := congrArg Sigma.snd hf1
      have hS2 : (x₁.1.1.1 \ x₁.1.2.1) \ x₁.2.2.1 = (x₂.1.1.1 \ x₂.1.2.1) \ x₂.2.2.1 :=
        congrArg Sigma.fst hf2
      have hf3 := congrArg Sigma.snd hf2
      have hT1 : x₁.2.2.2 = x₂.2.2.2 := congrArg Sigma.fst hf3
      have hT2 : (x₁.1.2.1 \ x₁.1.1.1) \ x₁.2.2.2 = (x₂.1.2.1 \ x₂.1.1.1) \ x₂.2.2.2 :=
        congrArg Sigma.snd hf3
      have hIJ1 : x₁.1.1.1 \ x₁.1.2.1 = x₂.1.1.1 \ x₂.1.2.1 := by
        rw [← Finset.sdiff_union_of_subset hcfg₁.2.1.1,
          ← Finset.sdiff_union_of_subset hcfg₂.2.1.1, hS2, hS1]
      have hJI1 : x₁.1.2.1 \ x₁.1.1.1 = x₂.1.2.1 \ x₂.1.1.1 := by
        rw [← Finset.sdiff_union_of_subset hcfg₁.2.2.1,
          ← Finset.sdiff_union_of_subset hcfg₂.2.2.1, hT2, hT1]
      have hUeq : x₁.1.1.1 ∪ x₁.1.2.1 = x₂.1.1.1 ∪ x₂.1.2.1 := by
        have hw1 : x₁.2.1 ∉ x₁.1.1.1 ∪ x₁.1.2.1 := fun hm ↦ hcfg₁.1 (Finset.mem_union.mp hm)
        have hw2 : x₂.2.1 ∉ x₂.1.1.1 ∪ x₂.1.2.1 := fun hm ↦ hcfg₂.1 (Finset.mem_union.mp hm)
        have h1' := congrArg (fun S ↦ S.erase x₁.2.1) (hU₁.trans hU₂.symm)
        rw [Finset.erase_insert hw1, ht, Finset.erase_insert hw2] at h1'; exact h1'
      have hp1 : x₁.1.1 = x₂.1.1 := by
        apply Subtype.ext; ext z
        have hU : z ∈ x₁.1.1.1 ∪ x₁.1.2.1 ↔ z ∈ x₂.1.1.1 ∪ x₂.1.2.1 := by rw [hUeq]
        have hB : z ∈ x₁.1.2.1 \ x₁.1.1.1 ↔ z ∈ x₂.1.2.1 \ x₂.1.1.1 := by rw [hJI1]
        simp only [Finset.mem_union, Finset.mem_sdiff] at hU hB
        constructor
        · intro hz; by_cases hz2 : z ∈ x₂.1.1.1
          · exact hz2
          · rcases hU.mp (Or.inl hz) with h | h
            · exact h
            · exact ((hB.mpr ⟨h, hz2⟩).2 hz).elim
        · intro hz; by_cases hz1 : z ∈ x₁.1.1.1
          · exact hz1
          · rcases hU.mpr (Or.inl hz) with h | h
            · exact h
            · exact ((hB.mp ⟨h, hz1⟩).2 hz).elim
      have hp2 : x₁.1.2 = x₂.1.2 := by
        apply Subtype.ext; ext z
        have hU : z ∈ x₁.1.1.1 ∪ x₁.1.2.1 ↔ z ∈ x₂.1.1.1 ∪ x₂.1.2.1 := by rw [hUeq]
        have hA : z ∈ x₁.1.1.1 \ x₁.1.2.1 ↔ z ∈ x₂.1.1.1 \ x₂.1.2.1 := by rw [hIJ1]
        simp only [Finset.mem_union, Finset.mem_sdiff] at hU hA
        constructor
        · intro hz; by_cases hz2 : z ∈ x₂.1.2.1
          · exact hz2
          · rcases hU.mp (Or.inr hz) with h | h
            · exact ((hA.mpr ⟨h, hz2⟩).2 hz).elim
            · exact h
        · intro hz; by_cases hz1 : z ∈ x₁.1.2.1
          · exact hz1
          · rcases hU.mpr (Or.inr hz) with h | h
            · exact ((hA.mp ⟨h, hz1⟩).2 hz).elim
            · exact h
      exact Sigma.ext (Prod.ext hp1 hp2) (heq_of_eq (Prod.ext ht (Prod.ext hS1 hT1)))
    · simp only [Choice, Finset.mem_sigma, Finset.mem_powersetCard] at hy
      rcases hy with ⟨ht, ⟨hS1sub, hS1c⟩, ⟨hS2sub, hS2c⟩, ⟨hT1sub, hT1c⟩, ⟨hT2sub, hT2c⟩⟩
      let t := y.1; let S₁ := y.2.1; let S₂ := y.2.2.1; let T₁ := y.2.2.2.1; let T₂ := y.2.2.2.2
      let E := U.1.erase t
      have hS2E : S₂ ⊆ E := hS2sub.trans Finset.sdiff_subset
      have hT1E : T₁ ⊆ E := hT1sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
      have hT2E : T₂ ⊆ E :=
        hT2sub.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      have hdS12 : Disjoint S₁ S₂ :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (Finset.mem_sdiff.mp (hS2sub hz2)).2 hz1
      have hdT12 : Disjoint T₁ T₂ :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (Finset.mem_sdiff.mp (hT2sub hz2)).2 hz1
      have hdST : Disjoint (S₁ ∪ S₂) (T₁ ∪ T₂) := by
        rw [Finset.disjoint_left]; intro z hzS hzT
        rcases Finset.mem_union.mp hzT with h1 | h2
        · rcases Finset.mem_union.mp hzS with hs1 | hs2
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT1sub h1)).1).2 hs1
          · exact (Finset.mem_sdiff.mp (hT1sub h1)).2 hs2
        · rcases Finset.mem_union.mp hzS with hs1 | hs2
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
              (Finset.mem_sdiff.mp (hT2sub h2)).1).1).2 hs1
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT2sub h2)).1).2 hs2
      let Iset := E \ (T₁ ∪ T₂)
      let Jset := E \ (S₁ ∪ S₂)
      have hEc : E.card = ℓ + 2 * h := by rw [Finset.card_erase_of_mem ht, U.2]; omega
      have hIc : Iset.card = ℓ := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hT1E hT2E), hEc,
          Finset.card_union_of_disjoint hdT12, hT1c, hT2c]; omega
      have hJc : Jset.card = ℓ := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hS1sub hS2E), hEc,
          Finset.card_union_of_disjoint hdS12, hS1c, hS2c]; omega
      have hIJ_s : Iset \ Jset = S₁ ∪ S₂ := by
        ext z; simp only [Iset, Jset, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨hzE, _⟩, hnot⟩; by_contra hnotS; exact hnot ⟨hzE, hnotS⟩
        · intro hzS; exact ⟨⟨Finset.union_subset hS1sub hS2E hzS,
            fun hzT ↦ Finset.disjoint_left.mp hdST hzS hzT⟩, fun h ↦ h.2 hzS⟩
      have hJI_s : Jset \ Iset = T₁ ∪ T₂ := by
        ext z; simp only [Iset, Jset, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨hzE, _⟩, hnot⟩; by_contra hnotT; exact hnot ⟨hzE, hnotT⟩
        · intro hzT; exact ⟨⟨Finset.union_subset hT1E hT2E hzT,
            fun hzS ↦ Finset.disjoint_left.mp hdST hzS hzT⟩, fun h ↦ h.2 hzT⟩
      have hIJ_c : (Iset ∆ Jset).card = 2 * r - 2 := by
        rw [card_symmDiff_eq_two_mul_card_sdiff (hIc.trans hJc.symm), hIJ_s,
          Finset.card_union_of_disjoint hdS12, hS1c, hS2c]; omega
      have hUeq : insert t (Iset ∪ Jset) = U.1 := by
        ext z; simp only [Iset, Jset, E, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_erase]; constructor
        · rintro (rfl | ⟨⟨_, hzU⟩, _⟩ | ⟨⟨_, hzU⟩, _⟩) <;> assumption
        · intro hzU; by_cases hzt : z = t
          · left; exact hzt
          · right; by_cases hzT : z ∈ T₁ ∪ T₂
            · right
              exact ⟨⟨hzt, hzU⟩,
                fun hzS ↦ Finset.disjoint_left.mp hdST (Finset.mem_union.mpr hzS) hzT⟩
            · left; exact ⟨⟨hzt, hzU⟩, fun h ↦ hzT (Finset.mem_union.mpr h)⟩
      have hcfg_mem : (t, S₁, T₁) ∈ kikuchiOddStepSet (r := r) ⟨Iset, hIc⟩ ⟨Jset, hJc⟩ := by
        simp only [mem_kikuchiOddStepSet, Finset.mem_union, hIJ_s, hJI_s]
        refine ⟨?_, ⟨Finset.subset_union_left, hS1c⟩, ⟨Finset.subset_union_left, hT1c⟩⟩
        rintro (ht | ht) <;> exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp ht).1).1 rfl
      refine ⟨⟨(⟨Iset, hIc⟩, ⟨Jset, hJc⟩), (t, S₁, T₁)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hIJ_c⟩,
          hcfg_mem⟩, hUeq⟩, ?_⟩
      refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext ?_ (heq_of_eq
        (Sigma.ext rfl (heq_of_eq ?_)))))))
      · rw [hIJ_s]; exact Finset.union_sdiff_cancel_left hdS12
      · rw [hJI_s]; exact Finset.union_sdiff_cancel_left hdT12
  exact_mod_cast hfib_card.symm

/-- **Odd-`r` General-Prior Planted Quadratic Form Lower Bound**:
for odd `r = 2h + 1 ≥ 3`, any `v : Fin n → ℝ`, and `w_i = v_i · 1_{|v_i| ≤ K}` satisfying
`∑ w_i² ≥ n / 4`, with `2 * r ≤ ℓ` and `16 · K² · (ℓ + r) ≤ n`,
`‖M_ℓ(v^{\otimes r})‖_{sp} ≥ c_odd_gen · n^r · ℓ^{r - 1}`. -/
theorem planted_kikuchiOdd_general_rayleigh {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓr : 2 * r ≤ ℓ) {K : ℝ} (hK : 0 < K) (hℓn : 16 * K ^ 2 * ((ℓ + r : ℕ) : ℝ) ≤ (n : ℝ))
    {v : Fin n → ℝ}
    (hS : (n : ℝ) / 4 ≤ ∑ i : Fin n, (if |v i| ≤ K then v i else 0) ^ 2) :
    let h := r / 2
    ((1 : ℝ) / ((16 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) ≤
      matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) := by
  classical
  intro h
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  let w : Fin n → ℝ := fun i ↦ if |v i| ≤ K then v i else 0
  let a : Fin n → ℝ := fun i ↦ (w i) ^ 2
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ sq_nonneg _
  have haM : ∀ i, a i ≤ K ^ 2 := fun i ↦ by
    dsimp only [a, w]; split_ifs with h1
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [zero_pow (by norm_num)]; exact sq_nonneg K
  have hwv : ∀ i, w i * v i = a i := fun i ↦ by dsimp only [a, w]; split_ifs <;> ring
  have hav : ∀ i, a i ≤ (v i) ^ 2 := fun i ↦ by
    dsimp only [a, w]; split_ifs
    · exact le_rfl
    · rw [zero_pow (by norm_num)]; exact sq_nonneg _
  let mult : ℕ := (ℓ + r) * (ℓ + 2 * h).choose h * (ℓ + h).choose h * ℓ.choose h * (ℓ - h).choose h
  have hquad_ge : (mult : ℝ) * elemSymPoly a (ℓ + r) ≤
      plantedTestVec (ℓ := ℓ) w ⬝ᵥ
        (kikuchiMatrixOdd n r ℓ (plantedTensor v) *ᵥ plantedTestVec w) :=
    planted_kikuchiOdd_general_quad hr hr3 hℓr v w hwv hav
  -- Lower bound `e_{ℓ+r}(a) / e_ℓ(a)` and finish!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < ((ℓ + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < ℓ + r by omega)
    nlinarith [sq_pos_of_pos hK]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hS_margin : (n : ℝ) / 8 ≤ (∑ i, a i) - ((ℓ + r : ℕ) : ℝ) * K ^ 2 := by
    have hKℓ : ((ℓ + r : ℕ) : ℝ) * K ^ 2 ≤ (n : ℝ) / 8 := by linarith
    dsimp only [a]; linarith
  have he_ℓ_pos : 0 < elemSymPoly a ℓ := by
    have h0 : elemSymPoly a 0 = 1 := elemSymPoly_zero a
    have hSℓ : (n : ℝ) / 8 ≤ (∑ i, a i) - ((0 + ℓ : ℕ) : ℝ) * K ^ 2 := by
      have : ((0 + ℓ : ℕ) : ℝ) ≤ ((ℓ + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 + ℓ ≤ ℓ + r)
      nlinarith [sq_nonneg K]
    have hge := elemSymPoly_add_ge ha0 haM (sq_nonneg K) (by positivity : (0 : ℝ) ≤ (n : ℝ) / 8)
      0 ℓ hSℓ
    rw [zero_add, h0, mul_one] at hge
    exact lt_of_lt_of_le (by positivity) hge
  have hratio := elemSymPoly_add_ge ha0 haM (sq_nonneg K) (by positivity : (0 : ℝ) ≤ (n : ℝ) / 8)
    ℓ r hS_margin
  have hdot_eq : plantedTestVec (ℓ := ℓ) w ⬝ᵥ plantedTestVec w = elemSymPoly a ℓ := by
    simp only [dotProduct, plantedTestVec_apply, elemSymPoly_eq_sum, a]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by ring
  have hray := rayleigh_div_le_matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v))
    (by rw [hdot_eq]; exact he_ℓ_pos)
  have hray_ge : (mult : ℝ) * (((n : ℝ) / 8) / ((ℓ + r : ℕ) : ℝ)) ^ r ≤
      matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) := by
    refine le_trans ?_ hray
    rw [hdot_eq, le_div_iff₀ he_ℓ_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans hquad_ge
  -- Bound `mult * ((n/8)/(ℓ+r))^r ≥ (1 / ((16 h)^(4h) * 16^r)) * n^r * ℓ^{r-1}`!
  have hchoose_lb : ∀ {m : ℕ}, h ≤ m → ((m : ℝ) / (2 * (h : ℝ))) ^ h ≤ (m.choose h : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h1 : m ≤ 2 * h * (m / h) := by
      have hlt := Nat.lt_mul_div_succ m (show 0 < h by omega)
      have h2 : h * (m / h + 1) ≤ 2 * h * (m / h) := by nlinarith
      omega
    have hdiv : (m : ℝ) / (2 * (h : ℝ)) ≤ ((m / h : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by linarith : m ≤ (m / h) * (2 * h))
    have hch : (m / h) ^ h ≤ m.choose h := by
      have h2 : (m / h) ^ h ≤ ((m / h) * h).choose h := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos h)
        rw [mul_comm (((m / h) * h).choose h) h.factorial,
          ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have hp : (∏ j ∈ Finset.range h, ((m / h) * (h - j))) ≤
            ∏ j ∈ Finset.range h, ((m / h) * h - j) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have hkj : j ≤ (m / h) * j := Nat.le_mul_of_pos_left j hm1
          rw [Nat.mul_sub]; omega
        have hlhs : (∏ j ∈ Finset.range h, ((m / h) * (h - j))) = (m / h) ^ h * h.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          congr 1; rw [← Nat.descFactorial_self h, Nat.descFactorial_eq_prod_range]
        rwa [← hlhs]
      exact h2.trans (Nat.choose_le_choose h (Nat.div_mul_le_self m h))
    exact (pow_le_pow_left₀ (by positivity) hdiv h).trans (by exact_mod_cast hch)
  have hc_base : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) < (h : ℝ) by positivity])) h
  have hc1 : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((ℓ + 2 * h).choose h : ℝ) :=
    hc_base.trans ((hchoose_lb (by omega : h ≤ ℓ)).trans
      (by exact_mod_cast Nat.choose_le_choose h (Nat.le_add_right ℓ (2 * h))))
  have hc2 : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((ℓ + h).choose h : ℝ) :=
    hc_base.trans ((hchoose_lb (by omega : h ≤ ℓ)).trans
      (by exact_mod_cast Nat.choose_le_choose h (Nat.le_add_right ℓ h)))
  have hc3 : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ (ℓ.choose h : ℝ) :=
    hc_base.trans (hchoose_lb (by omega))
  have hc4 : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h ≤ ((ℓ - h).choose h : ℝ) := by
    have hle : (ℓ : ℝ) / (4 * (h : ℝ)) ≤ ((ℓ - h : ℕ) : ℝ) / (2 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hR : (ℓ : ℝ) ≤ 2 * ((ℓ - h : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ - h))
      nlinarith [show (0 : ℝ) < (h : ℝ) by positivity]
    exact (pow_le_pow_left₀ (by positivity) hle h).trans (hchoose_lb (by omega))
  have hℓr_le : ((ℓ + r : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ + r ≤ 2 * ℓ)
  have hdiv_n : (n : ℝ) / (16 * (ℓ : ℝ)) ≤ ((n : ℝ) / 8) / ((ℓ + r : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hℓ_le_lr : (ℓ : ℝ) ≤ ((ℓ + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right ℓ r
  have hmult_lb : (ℓ : ℝ) * ((ℓ : ℝ) / (4 * (h : ℝ))) ^ (4 * h) ≤ (mult : ℝ) := by
    have h12 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
    have h34 := mul_le_mul hc3 hc4 (by positivity) (by positivity)
    have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
    have hpow : ((ℓ : ℝ) / (4 * (h : ℝ))) ^ (4 * h) =
        ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h * ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h *
          (((ℓ : ℝ) / (4 * (h : ℝ))) ^ h * ((ℓ : ℝ) / (4 * (h : ℝ))) ^ h) := by
      rw [show 4 * h = h + h + (h + h) by ring, pow_add, pow_add]
    rw [hpow]
    have h5 := mul_le_mul hℓ_le_lr h1234 (by positivity) (by positivity)
    dsimp only [mult]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith [h5]
  have hfinal : ((1 : ℝ) / ((16 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r -
    1) ≤
      (mult : ℝ) * (((n : ℝ) / 8) / ((ℓ + r : ℕ) : ℝ)) ^ r := by
    have h1 := mul_le_mul hmult_lb (pow_le_pow_left₀ (by positivity) hdiv_n r)
      (by positivity) (by positivity)
    have hlhs : (ℓ : ℝ) * ((ℓ : ℝ) / (4 * (h : ℝ))) ^ (4 * h) * ((n : ℝ) / (16 * (ℓ : ℝ))) ^ r =
        ((1 : ℝ) / ((4 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) := by
      have hr1 : r - 1 = 2 * h := by omega
      rw [hr1, div_pow, div_pow, mul_pow, ← hr_eq, pow_succ, show 4 * h = 2 * h + 2 * h by ring,
        pow_add]
      field_simp [hℓ_pos.ne', show (h : ℝ) ≠ 0 by positivity]
      rw [mul_pow, pow_succ']; ring
    have hstep_c : ((1 : ℝ) / ((16 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) ≤
        ((1 : ℝ) / ((4 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℝ) < (h : ℝ) by positivity]) _)
          (by positivity))
    have h2 : ((1 : ℝ) / ((16 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r -
      1) ≤
        ((1 : ℝ) / ((4 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)) * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) := by
      have := mul_le_mul_of_nonneg_right hstep_c (show 0 ≤
        (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) by positivity)
      linarith
    rw [hlhs] at h1
    exact h2.trans h1
  exact hfinal.trans hray_ge

private theorem general_prior_odd_cross_tail {n r ℓ M₀ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓ1 : 1 ≤ ℓ) (hn1 : 1 ≤ n) (hℓ_16 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ))
    {ε : ℝ} (hM₀ : (1 : ℝ) / (4 : ℝ) ^ M₀ ≤ ε / 4)
    (hnN₅ : Nat.ceil ((8 * (2 * (4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
      8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ)))) + 1) ^ 24) + 1 ≤ n)
    {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ (n : ℝ) ^ (1 / (24 * (r : ℝ)))) :
    (gaussianTensorMeasure n r).real
      {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} ≤ ε / 4 := by
  classical
  have hr_eq : 2 * (r / 2) + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  let K_n : ℝ := (n : ℝ) ^ (1 / (24 * (r : ℝ)))
  have hKn_pos : 0 < K_n := by dsimp only [K_n]; positivity
  let C_poly : ℝ := 2 * (4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
    8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ)))
  let μ_G := gaussianTensorMeasure n r
  let q : ℕ := ℓ * (Nat.log 2 n + 1) + M₀ + 1
  have hq1 : 1 ≤ q := by omega
  let D₁ : ℕ := 2 * n ^ r * ℓ ^ (r - 1)
  let D₂ : ℕ := 2 * r * n ^ (r / 2) * ℓ ^ (r / 2)
  let B₀ : ℝ := K_n ^ r * (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
    (8 * (q : ℝ) ^ 2) * (D₂ : ℝ))
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hlog_bound : ∀ m : ℕ, (m : ℝ) ≤ 48 * (2 : ℝ) ^ ((m : ℝ) / 24) := by
    intro m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h1 := Real.add_one_le_exp ((m : ℝ) / 24 * Real.log 2)
    have h2 : Real.exp ((m : ℝ) / 24 * Real.log 2) = (2 : ℝ) ^ ((m : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ (m : ℝ) / 24 by positivity)
    linarith
  have hlog_n : (Nat.log 2 n : ℝ) ≤ 48 * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 : (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 24) ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
      have hpow' : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
        simpa [Real.rpow_natCast] using hpow
      calc (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 24)
          = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ (1 / 24 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) hpow' (by norm_num)
    linarith [hlog_bound (Nat.log 2 n)]
  have hn_24_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 24 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hq_le : (q : ℝ) ≤ (50 + (M₀ : ℝ)) * (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have h1 : (q : ℝ) = (ℓ : ℝ) * ((Nat.log 2 n : ℝ) + 1) + ((M₀ : ℝ) + 1) := by
      dsimp only [q]; push_cast; ring
    have h2 : (Nat.log 2 n : ℝ) + 1 ≤ 49 * (n : ℝ) ^ (1 / 24 : ℝ) := by linarith
    have h2' := mul_le_mul_of_nonneg_left h2 hℓ_pos.le
    have hℓn1 : (1 : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
      simpa using mul_le_mul hℓ_ge1 hn_24_ge1 (by norm_num) hℓ_pos.le
    have h3 := mul_le_mul_of_nonneg_left hℓn1 (show (0 : ℝ) ≤ (M₀ : ℝ) + 1 by positivity)
    linarith
  have hB_le : 2 * B₀ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
      (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
    have hhalf : ((r / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
      have : (2 * ((r / 2 : ℕ) : ℝ) + 1 : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq
      linarith
    have hKnr : K_n ^ r = (n : ℝ) ^ (1 / 24 : ℝ) := by
      dsimp only [K_n]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; field_simp [show (r : ℝ) ≠ 0 by positivity]
    have hD1D2 : (D₁ : ℝ) * (D₂ : ℝ) =
        4 * (r : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) := by
      have h1 : (D₁ : ℝ) = 2 * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1) := by
        dsimp only [D₁]; push_cast
        rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_natCast (ℓ : ℝ) (r - 1),
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have h2 : (D₂ : ℝ) = 2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) *
          (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) := by
        dsimp only [D₂]; push_cast
        rw [← Real.rpow_natCast (n : ℝ) (r / 2), ← Real.rpow_natCast (ℓ : ℝ) (r / 2), hhalf]
      rw [h1, h2]
      have hn_add : (n : ℝ) ^ (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) =
          (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hℓ_add : (ℓ : ℝ) ^ ((r : ℝ) - 1) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) =
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) := by rw [← Real.rpow_add hℓ_pos]; congr 1; ring
      calc 2 * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1) *
            (2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))
          = 4 * (r : ℝ) * ((n : ℝ) ^ (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) *
              ((ℓ : ℝ) ^ ((r : ℝ) - 1) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2)) := by ring
        _ = _ := by rw [hn_add, hℓ_add]
    have hsqrt_le : Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) ≤
        Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
          (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      have hprod_le : (D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ)) ≤
          (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2 := by
        have hsq_rhs : ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2 =
            (n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_mul hn_pos.le,
            mul_right_comm, ← Real.rpow_add hn_pos]
          congr 1 <;> [congr 1; congr 1] <;> ring
        rw [hsq_rhs, show (D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ)) =
          2 * (q : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ)) by ring, hD1D2]
        have hℓ_c : (ℓ : ℝ) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) =
            (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (ℓ : ℝ)]
          rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; congr 1; ring
        have hℓ_half : (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
          calc (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hℓ_pos.le hℓ_16 (by norm_num)
            _ = (n : ℝ) ^ (1 / 12 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        have hn_c : (n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
            (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        calc 2 * (q : ℝ) * (4 * (r : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2))
            ≤ 2 * ((50 + (M₀ : ℝ)) * (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) *
                (4 * (r : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
                  (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2)) := by gcongr
          _ = (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
                ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                ((ℓ : ℝ) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2)) := by ring
          _ = (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
                ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                ((ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ)) := by rw [hℓ_c]
          _ ≤ (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
                ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                ((ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) * (n : ℝ) ^ (1 / 12 : ℝ)) := by gcongr
          _ = (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
                ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
                  (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) := by ring
          _ ≤ (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
                ((n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hn_c (by positivity)) (by positivity)
      calc Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ)))
          ≤ Real.sqrt ((8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
                (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
                (n : ℝ) ^ (-(1 / 12 : ℝ))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = _ := by ring
    have hquad_le : (8 * (q : ℝ) ^ 2) * (D₂ : ℝ) ≤
        8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ)) *
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
          (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      have hq2 : (q : ℝ) ^ 2 ≤
          (50 + (M₀ : ℝ)) ^ 2 * (ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hq_le 2
        have h2 : ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [mul_pow, mul_pow, h2] at h1; rwa [Real.rpow_two]
      have hD2_eq : (D₂ : ℝ) = 2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) *
          (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) := by
        dsimp only [D₂]; push_cast
        rw [← Real.rpow_natCast (n : ℝ) (r / 2), ← Real.rpow_natCast (ℓ : ℝ) (r / 2), hhalf]
      rw [hD2_eq]
      have hexp_comb : (ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
            ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2)) ≤
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
        have hℓ_le_n : (ℓ : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          calc (ℓ : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) :=
                Real.rpow_le_rpow hℓ_pos.le hℓ_16 (by norm_num)
            _ = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        have hℓ_mono : (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) ≤ (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hℓ_ge1 (by
            have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
            linarith)
        have hn_mono : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
            (n : ℝ) ^ (((r : ℝ) - 1) / 2) ≤
            (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by
            have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
            linarith)
        calc (ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))
            ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by gcongr
          _ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by ring
          _ ≤ ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (n : ℝ) ^ (-(1 / 12 : ℝ))) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by gcongr
          _ = _ := by ring
      calc (8 * (q : ℝ) ^ 2) * (2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) *
            (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))
          ≤ (8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
            ((ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))) := by
            have := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 8 * (2 * (r : ℝ)) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2)) by positivity)
            linarith
        _ ≤ (8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
        _ = _ := by ring
    have h2B : 2 * B₀ ≤ C_poly * (n : ℝ) ^ (-(1 / 24 : ℝ)) *
        ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by
      have hsum : 2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
          (8 * (q : ℝ) ^ 2) * (D₂ : ℝ) ≤
          (C_poly / 2) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ))) := by
        have h1 : 2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) ≤
            4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
                (n : ℝ) ^ (-(1 / 12 : ℝ))) := by
          have hs := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)
          have h24 : 2 * (Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) ≤
            4 * (Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          linarith
        dsimp only [C_poly]; linarith [h1, hquad_le]
      have hcomb_n : (n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ)) =
          (n : ℝ) ^ (-(1 / 24 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      calc 2 * B₀ = 2 * ((n : ℝ) ^ (1 / 24 : ℝ) *
            (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
              (8 * (q : ℝ) ^ 2) * (D₂ : ℝ))) := by dsimp only [B₀]; rw [hKnr]
        _ ≤ 2 * ((n : ℝ) ^ (1 / 24 : ℝ) *
            ((C_poly / 2) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))))) := by gcongr
        _ = C_poly * ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by ring
        _ = _ := by rw [hcomb_n]
    have hCp_nn : 0 ≤ C_poly := by dsimp only [C_poly]; positivity
    have h8Cp_pos : 0 < 8 * C_poly + 1 := by linarith only [hCp_nn]
    have hC_le : C_poly * (n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ 1 / 4 := by
      have hbase : 4 * C_poly ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
        have h1 : (8 * C_poly + 1) ^ 24 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN₅))
        calc 4 * C_poly ≤ 8 * C_poly + 1 := by linarith only [hCp_nn]
          _ = ((8 * C_poly + 1) ^ 24) ^ (1 / 24 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h8Cp_pos.le]; norm_num
          _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) :=
              Real.rpow_le_rpow (pow_nonneg h8Cp_pos.le 24) h1 (by norm_num)
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith only [hbase]
    have hC_mul := mul_le_mul_of_nonneg_right hC_le
      (show 0 ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) by positivity)
    linarith only [h2B, hC_mul]
  have hint_c : Integrable
      (fun G : SymTensor n r ↦ (kikuchiCrossOdd n r ℓ v G ^ (2 * q)).trace) μ_G := by
    have h2q : 2 * q ≠ 0 := by omega
    simp_rw [Matrix.trace_pow_eq_sum_prod _ h2q]
    refine MeasureTheory.integrable_finsetSum _ fun w _ ↦ ?_
    have h1 : ∀ (t : Fin (2 * q)) (G : SymTensor n r),
        kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t)) =
        if hc : Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2 then
          ∑ cfg ∈ (kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))).attach,
            (plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
               G ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) cfg.1,
                 card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩ +
             G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
               plantedTensor v ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) cfg.1,
                 card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩)
        else 0 := fun t G ↦ kikuchiCrossOdd_apply n r ℓ v G (w t) (w (finRotate (2 * q) t))
    by_cases hw : ∀ t, Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2
    · have hprod_sum : ∀ G : SymTensor n r,
          (∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t))) =
          ∑ c : ∀ t : Fin (2 * q),
              {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))} × Bool,
            (∏ t : Fin (2 * q),
              if (c t).2 then
                plantedTensor v ⟨kikuchiOddEdge₁ (c t).1.1,
                  card_kikuchiOddEdge₁ (hw t).1 (hw t).2 (c t).1.2⟩
              else
                plantedTensor v ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) (c t).1.1,
                  card_kikuchiOddEdge₂ (hw t).1 (hw t).2 (c t).1.2⟩) *
            (∏ t : Fin (2 * q),
              G (if (c t).2 then
                  ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) (c t).1.1,
                    card_kikuchiOddEdge₂ (hw t).1 (hw t).2 (c t).1.2⟩
                else
                  ⟨kikuchiOddEdge₁ (c t).1.1,
                    card_kikuchiOddEdge₁ (hw t).1 (hw t).2 (c t).1.2⟩)) := by
        intro G
        have hstep : ∀ t : Fin (2 * q),
            kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t)) =
            ∑ p : {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))} × Bool,
              (if p.2 then
                plantedTensor v ⟨kikuchiOddEdge₁ p.1.1,
                  card_kikuchiOddEdge₁ (hw t).1 (hw t).2 p.1.2⟩
              else
                plantedTensor v ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) p.1.1,
                  card_kikuchiOddEdge₂ (hw t).1 (hw t).2 p.1.2⟩) *
              G (if p.2 then
                  ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) p.1.1,
                    card_kikuchiOddEdge₂ (hw t).1 (hw t).2 p.1.2⟩
                else
                  ⟨kikuchiOddEdge₁ p.1.1,
                    card_kikuchiOddEdge₁ (hw t).1 (hw t).2 p.1.2⟩) := fun t ↦ by
          rw [h1, dite_eq_left (hw t), Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          refine Finset.sum_congr (by ext cfg; simp) fun cfg _ ↦ by ring
        simp_rw [hstep, Fintype.prod_sum, Finset.prod_mul_distrib]
      simp_rw [hprod_sum]
      exact MeasureTheory.integrable_finsetSum _ fun c _ ↦ by
        dsimp only [μ_G]; rw [gaussianTensorMeasure_eq_pi]
        exact (integrable_prod_pi (fun _ m _ ↦ integrable_pow_gaussianReal_std m) _).const_mul _
    · have hzero : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G; push Not at hw; rcases hw with ⟨t, ht⟩
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [h1,
          dite_eq_right (fun hc ↦ ht hc.1 hc.2)])
      rw [hzero]; exact integrable_zero _ _ _
  have htrace := odd_cross_term_trace_moment_bound hr hr3 hℓ1 hn1 hq1 hKn_pos.le hv
  have hmarkov := measureReal_spectralNorm_ge_le_of_trace_bound
    (kikuchiCrossOdd_isHermitian n r ℓ v) hq1 hint_c (show 0 < 2 * B₀ by positivity)
  have htail : (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) ≤ ε / 4 := by
    have hch : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast Nat.choose_le_pow n ℓ
    have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
    have hpow_ℓ : (n : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by
      rw [mul_comm ℓ, pow_mul]; exact pow_le_pow_left₀ hn_pos.le hpow2 ℓ
    have hden : (2 : ℝ) ^ (2 * q) =
        (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) *
          (4 : ℝ) ^ (M₀ + 1) := by
      have h4 : (4 : ℝ) ^ (M₀ + 1) = (2 : ℝ) ^ (2 * (M₀ + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [h4, ← pow_add, ← pow_add]; congr 1; dsimp only [q]; omega
    calc (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q)
        ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) / (2 : ℝ) ^ (2 * q) := by
          gcongr; exact hch.trans hpow_ℓ
      _ = 1 / ((2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (M₀ + 1)) := by
          rw [hden]; field_simp [show (0 : ℝ) < (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) by positivity]
      _ ≤ 1 / (4 : ℝ) ^ M₀ := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
          have h2 : (4 : ℝ) ^ M₀ ≤ (4 : ℝ) ^ (M₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact one_div_le_one_div_of_le (by positivity)
            (calc (4 : ℝ) ^ M₀ = 1 * (4 : ℝ) ^ M₀ := (one_mul _).symm
              _ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (M₀ + 1) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity))
      _ ≤ ε / 4 := hM₀
  calc μ_G.real {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) < matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)}
      ≤ μ_G.real {G | 2 * B₀ ≤ matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} :=
        measureReal_mono (fun G hG ↦ hB_le.trans (le_of_lt hG))
    _ ≤ (∫ G, (kikuchiCrossOdd n r ℓ v G ^ (2 * q)).trace ∂μ_G) / (2 * B₀) ^ (2 * q) := hmarkov
    _ ≤ ((n.choose ℓ : ℝ) * B₀ ^ (2 * q)) / (2 * B₀) ^ (2 * q) := by gcongr
    _ = (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
        rw [show (2 * B₀) ^ (2 * q) = (2 : ℝ) ^ (2 * q) * B₀ ^ (2 * q) from mul_pow _ _ _,
          mul_div_mul_right _ _ (by positivity)]
    _ ≤ ε / 4 := htail

/-- **General-Prior Detection Theorem (`main.tex:403-404`, Odd `r ≥ 3`)**:
for every odd `r ≥ 3` and every probability measure `π` on `ℝ` with `∫ x² ∂π = 1` and
`Integrable (fun x ↦ |x| ^ (25 * r)) π` (covering all bounded, Rademacher, Gaussian, and
sub-Gaussian priors), there exist `δ > 0` and `C_r > 0` (depending ONLY on `r`, independent of
`π`!) such that for every `ε > 0`, for sufficiently large `n` and every `2 * r ≤ ℓ ≤ n^δ`,
the odd-`r` Kikuchi spectral-norm detector achieves null error `≤ ε` and joint planted error
`P_{v ~ π^{\otimes n}, G}[f(G + λ v^{\otimes r}) = false] ≤ ε` whenever
`λ ≥ C_r · n^{-r/4} · ℓ^{1/2 - r/4}`. -/
theorem thm_general_prior_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    ∃ (δ C_det : ℝ), 0 < δ ∧ 0 < C_det ∧
      ∀ (π : Measure ℝ) [IsProbabilityMeasure π],
        Integrable (fun x : ℝ ↦ x ^ 2) π →
        (∫ x : ℝ, x ^ 2 ∂π) = 1 →
        Integrable (fun x : ℝ ↦ |x| ^ (25 * r)) π →
        ∀ (ε : ℝ), 0 < ε →
          ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, 2 * r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
            ∃ (B : ℝ), 0 < B ∧
              (gaussianTensorMeasure n r).real
                {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ≤ ε ∧
              ∀ (lam : ℝ),
                C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤ lam →
                ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
                  {p : (Fin n → ℝ) × SymTensor n r |
                    matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (spikedTensor lam p.1 p.2)) ≤ B} ≤
                  ε := by
  classical
  let h := r / 2
  have hh : 1 ≤ h := by omega
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hmain⟩ := thm_main_odd hr hr3
  let c_odd : ℝ := (1 : ℝ) / ((16 * (h : ℝ)) ^ (4 * h) * (16 : ℝ) ^ r)
  have hc_pos : 0 < c_odd := by positivity
  let C_det : ℝ := max (1 / c_odd) (Real.sqrt (8 * C₁ / c_odd) + 1)
  have hC_det_pos : 0 < C_det := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min δ₁ (1 / 6), C_det, lt_min hδ₁ (by norm_num), hC_det_pos, ?_⟩
  intro π _ hπ_int hπ_one hπ_mom ε hε
  obtain ⟨Knat, hK1, hK_int⟩ := truncated_sq_level_exists hπ_int hπ_one
  let K : ℝ := (Knat : ℝ)
  have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < Knat by omega)
  obtain ⟨N₁, hN₁⟩ := hmain (ε / 4) (by linarith)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, (1 : ℝ) / (4 : ℝ) ^ M₀ ≤ ε / 4 := by
    obtain ⟨M₀, hM₀⟩ :=
      exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith) (by norm_num : (1 / 4 : ℝ) < 1)
    exact ⟨M₀, by simpa [one_div, inv_pow] using hM₀.le⟩
  let M_mom : ℝ := ∫ x : ℝ, |x| ^ (25 * r) ∂π
  have hM_mom_nn : 0 ≤ M_mom := MeasureTheory.integral_nonneg fun x ↦ by positivity
  let C_poly : ℝ := 2 * (4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
    8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ)))
  let N₂ : ℕ := Nat.ceil (64 * K ^ 4 / ε) + 1
  let N₃ : ℕ := Nat.ceil ((32 * K ^ 2) ^ (6 / 5 : ℝ)) + 1
  let N₄ : ℕ := Nat.ceil ((4 * M_mom / ε + 1) ^ 24) + 1
  let N₅ : ℕ := Nat.ceil ((8 * C_poly + 1) ^ 24) + 1
  let N₀ : ℕ := max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 16)
  refine ⟨N₀, fun n hn ℓ hℓr hℓ_le ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hnN₁ : N₁ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have hnN₃ : N₃ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hnN₄ : N₄ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hnN₅ : N₅ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hℓ_δ₁ : (ℓ : ℝ) ≤ (n : ℝ) ^ δ₁ :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_left _ _))
  have hℓ_16 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_right _ _))
  have h16K2ℓn : 16 * K ^ 2 * ((ℓ + r : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hℓr_2 : ((ℓ + r : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ + r ≤ 2 * ℓ)
    have hbase : 32 * K ^ 2 ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
      have h1 : (32 * K ^ 2) ^ (6 / 5 : ℝ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN₃))
      calc 32 * K ^ 2 = ((32 * K ^ 2) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hmul := mul_le_mul hbase hℓ_16 (by positivity) (by positivity)
    rw [← Real.rpow_add hn_pos] at hmul; norm_num at hmul
    nlinarith [sq_nonneg K]
  let B : ℝ := C₁ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB_pos, (hN₁ n hnN₁ ℓ hℓ_δ₁).trans (by linarith), ?_⟩
  intro lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  let μ_v := Measure.pi (fun _ : Fin n ↦ π)
  let μ_G := gaussianTensorMeasure n r
  -- Step 2: Chebyshev bound on `S(v) < n / 4` (error ≤ ε / 4).
  let φ : ℝ → ℝ := fun x ↦ if |x| ≤ K then x else 0
  have hcheb : μ_v.real {v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} ≤ ε / 4 := by
    have h1 : 64 * K ^ 4 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN₂))
    have h2 : 64 * K ^ 4 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h1
    exact (truncated_sq_sum_tail_bound hK_pos hK_int hn1).trans
      ((div_le_iff₀ hn_pos).mpr (by linarith))
  -- Step 3: Markov bound on `∃ i, |v i| > K_n := n^{1/(24*r)}` (error ≤ ε / 4).
  let K_n : ℝ := (n : ℝ) ^ (1 / (24 * (r : ℝ)))
  have hKn_pos : 0 < K_n := by dsimp only [K_n]; positivity
  have hmax_v : μ_v.real {v : Fin n → ℝ | ∃ i : Fin n, K_n < |v i|} ≤ ε / 4 := by
    have hsub : {v : Fin n → ℝ | ∃ i : Fin n, K_n < |v i|} =
        ⋃ i : Fin n, {v : Fin n → ℝ | K_n < |v i|} := by ext v; simp
    rw [hsub]
    have h1 : μ_v.real (⋃ i : Fin n, {v : Fin n → ℝ | K_n < |v i|}) ≤
        ∑ i : Fin n, μ_v.real {v : Fin n → ℝ | K_n < |v i|} :=
      measureReal_iUnion_fintype_le _
    have hcoord : ∀ i : Fin n, μ_v.real {v : Fin n → ℝ | K_n < |v i|} ≤
        M_mom / (n : ℝ) ^ (25 / 24 : ℝ) := by
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ π) i
      have hset : (fun v : Fin n → ℝ ↦ v i) ⁻¹' {x : ℝ | K_n < |x|} =
          {v : Fin n → ℝ | K_n < |v i|} := rfl
      have hmeas_x : MeasurableSet {x : ℝ | K_n < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have heq : μ_v.real {v : Fin n → ℝ | K_n < |v i|} = π.real {x : ℝ | K_n < |x|} := by
        dsimp only [μ_v]
        rw [← hset, measureReal_def, hmp.measure_preimage hmeas_x.nullMeasurableSet,
          ← measureReal_def]
      rw [heq]
      have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun x : ℝ ↦ by positivity) hπ_mom (K_n ^ (25 * r))
      have hKn_pow : K_n ^ (25 * r) = (n : ℝ) ^ (25 / 24 : ℝ) := by
        dsimp only [K_n]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; field_simp [show (r : ℝ) ≠ 0 by positivity]
      rw [hKn_pow] at hmark
      have hsub_x : {x : ℝ | K_n < |x|} ⊆ {x : ℝ | (n : ℝ) ^ (25 / 24 : ℝ) ≤ |x| ^ (25 * r)} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← hKn_pow]; exact pow_le_pow_left₀ hKn_pos.le hx.le _
      exact (measureReal_mono hsub_x).trans
        ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hmark))
    have hsum_le : ∑ i : Fin n, μ_v.real {v : Fin n → ℝ | K_n < |v i|} ≤
        M_mom * (n : ℝ) ^ (-(1 / 24 : ℝ)) := by
      calc ∑ i : Fin n, μ_v.real {v : Fin n → ℝ | K_n < |v i|}
          ≤ ∑ _i : Fin n, M_mom / (n : ℝ) ^ (25 / 24 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * (M_mom / (n : ℝ) ^ (25 / 24 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = M_mom * (n : ℝ) ^ (-(1 / 24 : ℝ)) := by
            rw [mul_div_assoc', mul_comm (n : ℝ) M_mom, mul_div_assoc]
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_sub hn_pos]; norm_num
    have hfinal : M_mom * (n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ ε / 4 := by
      have hbase : 4 * M_mom / ε ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
        have h1 : (4 * M_mom / ε + 1) ^ 24 ≤ (n : ℝ) := by
          have ha : (4 * M_mom / ε + 1) ^ 24 ≤ (Nat.ceil ((4 * M_mom / ε + 1) ^ 24) : ℝ) :=
            Nat.le_ceil _
          have hb : (Nat.ceil ((4 * M_mom / ε + 1) ^ 24) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) hnN₄
          exact ha.trans hb
        calc 4 * M_mom / ε ≤ 4 * M_mom / ε + 1 := by linarith
          _ = ((4 * M_mom / ε + 1) ^ 24) ^ (1 / 24 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ hε).mp hbase; linarith
    exact (h1.trans hsum_le).trans hfinal
  have hcross_v : ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ K_n) →
      μ_G.real {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} ≤ ε / 4 := fun _ hv ↦
    general_prior_odd_cross_tail hr hr3 hℓ1 hn1 hℓ_16 hM₀ hnN₅ hv
  -- Step 5: Combine all 4 events on `μ_v.prod μ_G`!
  let E_cross : Set ((Fin n → ℝ) × SymTensor n r) :=
    {p | (∀ i, |p.1 i| ≤ K_n) ∧
      (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ p.1 p.2)}
  have hE_cross_meas : MeasurableSet E_cross := by
    have h1 : MeasurableSet {p : (Fin n → ℝ) × SymTensor n r | ∀ i, |p.1 i| ≤ K_n} := by
      have : {p : (Fin n → ℝ) × SymTensor n r | ∀ i, |p.1 i| ≤ K_n} =
          ⋂ i : Fin n, {p | |p.1 i| ≤ K_n} := by ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).comp
          measurable_fst)) measurable_const
    have hcont_sum : ∀ {α : Type} (s : Finset α)
        (g : α → ((Fin n → ℝ) × SymTensor n r) → ℝ), (∀ a ∈ s, Continuous (g a)) →
        Continuous (fun p ↦ ∑ a ∈ s, g a p) := fun s g hg ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h := (hg a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        rw [Pi.add_def] at h; simpa only [Finset.sum_insert ha] using h
    have hcont_prod : ∀ {α : Type} (s : Finset α)
        (g : α → ((Fin n → ℝ) × SymTensor n r) → ℝ), (∀ a ∈ s, Continuous (g a)) →
        Continuous (fun p ↦ ∏ a ∈ s, g a p) := fun s g hg ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h := (hg a (Finset.mem_insert_self a s)).mul
          (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        rw [Pi.mul_def] at h; simpa only [Finset.prod_insert ha] using h
    have h2 : Measurable (fun p : (Fin n → ℝ) × SymTensor n r ↦
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ p.1 p.2)) := by
      refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
      simp only [kikuchiCrossOdd_apply]; split_ifs with hc
      · refine hcont_sum (kikuchiOddStepSet (r := r) I J).attach (fun cfg p ↦
            plantedTensor p.1 ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
              p.2 ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩ +
            p.2 ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩ *
              plantedTensor p.1 ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩)
          fun cfg _ ↦ ?_
        have hp1 : Continuous (fun p : (Fin n → ℝ) × SymTensor n r ↦
            plantedTensor p.1 ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩) :=
          hcont_prod (kikuchiOddEdge₁ cfg.1) (fun i p ↦ p.1 i) fun i _ ↦
            (continuous_apply i).comp continuous_fst
        have hp2 : Continuous (fun p : (Fin n → ℝ) × SymTensor n r ↦
            plantedTensor p.1 ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩) :=
          hcont_prod (kikuchiOddEdge₂ I J cfg.1) (fun i p ↦ p.1 i) fun i _ ↦
            (continuous_apply i).comp continuous_fst
        have ha := hp1.mul ((continuous_apply ⟨kikuchiOddEdge₂ I J cfg.1,
          card_kikuchiOddEdge₂ hc.1 hc.2 cfg.2⟩).comp continuous_snd)
        have hb := ((continuous_apply ⟨kikuchiOddEdge₁ cfg.1,
          card_kikuchiOddEdge₁ hc.1 hc.2 cfg.2⟩).comp continuous_snd).mul hp2
        have hab := ha.add hb
        rw [Pi.add_def, Pi.mul_def, Pi.mul_def] at hab
        exact hab
      · exact continuous_const
    exact h1.inter (measurableSet_lt measurable_const h2)
  have hE_cross_prob : (μ_v.prod μ_G).real E_cross ≤ ε / 4 := by
    rw [measureReal_def, Measure.prod_apply hE_cross_meas]
    have hslice : ∀ v : Fin n → ℝ, μ_G (Prod.mk v ⁻¹' E_cross) ≤ ENNReal.ofReal (ε / 4) := by
      intro v
      by_cases hv : ∀ i, |v i| ≤ K_n
      · have hset : Prod.mk v ⁻¹' E_cross =
            {G | (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
              matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} := by
          ext G; simp [E_cross, hv]
        rw [hset]
        have hle := hcross_v v hv
        rw [measureReal_def] at hle
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
          (by rwa [ENNReal.toReal_ofReal (by linarith)])
      · have hemp : Prod.mk v ⁻¹' E_cross = ∅ := by ext G; simp [E_cross, hv]
        rw [hemp, measure_empty]; exact bot_le
    calc (∫⁻ v, μ_G (Prod.mk v ⁻¹' E_cross) ∂μ_v).toReal
        ≤ (∫⁻ _v, ENNReal.ofReal (ε / 4) ∂μ_v).toReal := by
          refine ENNReal.toReal_mono (by simp) (MeasureTheory.lintegral_mono hslice)
      _ = ε / 4 := by simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 4)]
  -- Planted scaling inequalities for odd `r` under `S(v) ≥ n / 4`:
  have hscale_sq :
      (C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 *
        (c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1)) =
      C_det ^ 2 * c_odd * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
    have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r =
        (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow hn_pos.le hℓ_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [h1, mul_pow, mul_pow, ← Real.rpow_natCast (n : ℝ) r,
      ← Real.rpow_natCast (ℓ : ℝ) (r - 1), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have h2 : ((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * (n : ℝ) ^ (r : ℝ) = (n : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    have h3 : ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 * (ℓ : ℝ) ^ ((r : ℝ) - 1) =
        (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_add hℓ_pos]
      congr 1; push_cast; ring
    calc C_det ^ 2 * ((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 *
          (c_odd * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1))
        = C_det ^ 2 * c_odd * (((n : ℝ) ^ (-(r : ℝ) / 4)) ^ 2 * (n : ℝ) ^ (r : ℝ)) *
            (((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) ^ 2 * (ℓ : ℝ) ^ ((r : ℝ) - 1)) := by ring
      _ = _ := by rw [h2, h3]; ring
  have hsub :
      {p : (Fin n → ℝ) × SymTensor n r |
        matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (spikedTensor lam p.1 p.2)) ≤ B} ⊆
      ({v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) ∪
      ({v : Fin n → ℝ | ∃ i : Fin n, K_n < |v i|} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {G : SymTensor n r | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)}) ∪
      E_cross := by
    intro ⟨v, G⟩ hG
    simp only [Set.mem_ofPred_eq] at hG
    by_contra hnot
    simp only [E_cross, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true,
      true_and, not_or, not_lt, not_exists] at hnot
    rcases hnot with ⟨⟨⟨hSv, hKv⟩, hnoise⟩, hcr⟩
    have hcr' : matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
      by_contra hlt; push Not at hlt; exact hcr ⟨hKv, hlt⟩
    have hdeg_ge : c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1) ≤
        matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) :=
      planted_kikuchiOdd_general_rayleigh hr hr3 hℓr hK_pos h16K2ℓn hSv
    have hplanted_8B : 8 * B ≤
        lam ^ 2 * matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)) := by
      have hCsq : 8 * C₁ ≤ C_det ^ 2 * c_odd := by
        have h1 : Real.sqrt (8 * C₁ / c_odd) ≤ C_det := by
          have := le_max_right (1 / c_odd) (Real.sqrt (8 * C₁ / c_odd) + 1)
          dsimp only [C_det]; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (by positivity)] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 hc_pos.le
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at h3
      have hlam2 := pow_le_pow_left₀ (by positivity) hlam 2
      have hmul := mul_le_mul hlam2 hdeg_ge (by positivity) (sq_nonneg lam)
      rw [hscale_sq] at hmul
      have h8 : 8 * B ≤ C_det ^ 2 * c_odd * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r := by
        dsimp only [B]
        have := mul_le_mul_of_nonneg_right hCsq
          (show (0 : ℝ) ≤ (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r by positivity)
        linarith
      exact h8.trans hmul
    have hcross_dom :
        lam * ((1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) ≤
        (1 / 2 : ℝ) * (lam ^ 2 * matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v)))
          := by
      have hC1 : 1 ≤ C_det * c_odd := by
        have h1 : 1 / c_odd ≤ C_det := le_max_left _ _
        have := mul_le_mul_of_nonneg_right h1 hc_pos.le
        rwa [one_div_mul_cancel hc_pos.ne'] at this
      have hexp :
          (C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4)) *
            (c_odd * (n : ℝ) ^ r * (ℓ : ℝ) ^ (r - 1)) =
          C_det * c_odd * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
        rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_natCast (ℓ : ℝ) (r - 1),
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        have hn_c : (n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ (r : ℝ) =
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hℓ_c : (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) - 1) =
            (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
          rw [← Real.rpow_add hℓ_pos]; congr 1; ring
        calc C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
              (c_odd * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1))
            = C_det * c_odd * ((n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ (r : ℝ)) *
                ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) - 1)) := by ring
          _ = _ := by rw [hn_c, hℓ_c]
      have hmul := mul_le_mul hlam hdeg_ge (by positivity) hlam_pos.le
      rw [hexp] at hmul
      have hprod : (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) ≤
          C_det * c_odd * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
        have hP : (0 : ℝ) ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
          positivity
        have := mul_le_mul_of_nonneg_right hC1 hP
        linarith
      have hstep1 : (1 / 2 : ℝ) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) ≤
          (1 / 2 : ℝ) * (lam * matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (plantedTensor v))) := by
        linarith [hprod.trans hmul]
      have hstep2 := mul_le_mul_of_nonneg_left hstep1 hlam_pos.le
      have hP2 : (0 : ℝ) ≤ lam * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by positivity
      calc lam * ((1 / 4 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4))
          = (1 / 4 : ℝ) * (lam * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4))) := by ring
        _ ≤ (1 / 2 : ℝ) * (lam * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4))) := by linarith
        _ = lam * ((1 / 2 : ℝ) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4))) := by ring
        _ ≤ lam * ((1 / 2 : ℝ) * (lam * matrixSpectralNorm
              (kikuchiMatrixOdd n r ℓ (plantedTensor v)))) := hstep2
        _ = (1 / 2 : ℝ) * (lam ^ 2 * matrixSpectralNorm
              (kikuchiMatrixOdd n r ℓ (plantedTensor v))) := by ring
    rw [kikuchiMatrixOdd_spiked] at hG
    have htri1 := matrixSpectralNorm_sub_ge
      (lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v))
      (kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G)
    have hsum_eq :
        lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v) +
          (kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G) =
        kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G +
          lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v) := add_comm _ _
    rw [hsum_eq, matrixSpectralNorm_smul, abs_of_nonneg (sq_nonneg lam)] at htri1
    have htri2 := matrixSpectralNorm_add_le (kikuchiMatrixOdd n r ℓ G)
      (lam • kikuchiCrossOdd n r ℓ v G)
    rw [matrixSpectralNorm_smul, abs_of_nonneg hlam_pos.le] at htri2
    have hcross_le := mul_le_mul_of_nonneg_left hcr' hlam_pos.le
    linarith
  calc (μ_v.prod μ_G).real
        {p | matrixSpectralNorm (kikuchiMatrixOdd n r ℓ (spikedTensor lam p.1 p.2)) ≤ B}
      ≤ (μ_v.prod μ_G).real
          (({v | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) ∪
            ({v | ∃ i, K_n < |v i|} ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)}) ∪
            E_cross) := measureReal_mono hsub
    _ ≤ (μ_v.prod μ_G).real ({v | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) +
        (μ_v.prod μ_G).real ({v | ∃ i, K_n < |v i|} ×ˢ Set.univ) +
        (μ_v.prod μ_G).real (Set.univ ×ˢ {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)}) +
        (μ_v.prod μ_G).real E_cross := by
        linarith [measureReal_union_le (μ := μ_v.prod μ_G)
          (({v : Fin n → ℝ | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) ∪
            ({v : Fin n → ℝ | ∃ i, K_n < |v i|} ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)})) E_cross,
          measureReal_union_le (μ := μ_v.prod μ_G)
            (({v : Fin n → ℝ | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) ∪
              ({v : Fin n → ℝ | ∃ i, K_n < |v i|} ×ˢ Set.univ))
            (Set.univ ×ˢ {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)}),
          measureReal_union_le (μ := μ_v.prod μ_G)
            ({v : Fin n → ℝ | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ)
            ({v : Fin n → ℝ | ∃ i, K_n < |v i|} ×ˢ Set.univ)]
    _ = μ_v.real {v | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} +
        μ_v.real {v | ∃ i, K_n < |v i|} +
        μ_G.real {G | B < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} +
        (μ_v.prod μ_G).real E_cross := by
        simp [measureReal_def, Measure.prod_prod]
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
        linarith [hcheb, hmax_v, hN₁ n hnN₁ ℓ hℓ_δ₁, hE_cross_prob]
    _ = ε := by ring

end GeneralPriorDetection

end Papers.arxiv_2510_03061
