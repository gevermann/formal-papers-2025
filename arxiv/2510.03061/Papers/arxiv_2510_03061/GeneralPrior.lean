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
public import Papers.arxiv_2510_03061.EvenTrace
public import Papers.arxiv_2510_03061.OddTrace
public import Papers.arxiv_2510_03061.OddTraceMain
public import Papers.arxiv_2510_03061.OddCross
public import Papers.arxiv_2510_03061.Detection

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Prior Extension for Tensor PCA Detection

This module formalizes the general-prior detection theorem (`main.tex:403-404`, following
Theorem B.1 of Wein–Alaoui–Moore 2019) for both even `r ≥ 4` and odd `r ≥ 3`:
for an i.i.d. planted signal `v ~ π^{\otimes n}` drawn from a fixed distribution `π` on `ℝ`
normalized so that `∫ x² ∂π = 1`, the Kikuchi spectral-norm detector achieves the same smooth
trade-off `λ ≥ C_{r, π} · n^{-r/4} · ℓ^{1/2 - r/4}` up to a constant factor depending only on `r`.

## Main results

* `elemSymPoly_succ_ge`: elementary symmetric polynomial recurrence lower bound
  `(k + 1) · e_{k+1}(a) ≥ (∑ a_i - k · M) · e_k(a)` for `0 ≤ a_i ≤ M`.
* `planted_kikuchiEven_general_rayleigh`: lower bound on `‖M_ℓ(v^{\otimes r})‖_{sp}` via the
  truncated test vector `w_i = v_i · 1_{|v_i| ≤ K}` whenever `∑ w_i² ≥ n / 4`.
* `planted_kikuchiOdd_general_rayleigh`: analogous odd-`r` lower bound `Θ_r(n^r ℓ^{r-1})`.
* `thm_general_prior_even`: general-prior detection for even `r ≥ 4` and **every** probability
  measure `π` on `ℝ` with `∫ x² ∂π = 1` (zero additional moment assumptions).
* `thm_general_prior_odd`: general-prior detection for odd `r ≥ 3` and every probability
  measure `π` on `ℝ` with `∫ x² ∂π = 1` and finite `(25 * r)`-th moment (covering all bounded,
  Rademacher, Gaussian, and sub-Gaussian priors).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff Matrix

section GeneralPriorDetection

/-- Elementary symmetric polynomial `e_k(a) = ∑_{|I| = k} ∏_{i ∈ I} a_i`. -/
@[expose] def elemSymPoly {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ I : SubsetIdx n k, ∏ i ∈ I.1, a i

/-- Sum formula for `elemSymPoly`. -/
theorem elemSymPoly_eq_sum {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :
    elemSymPoly a k = ∑ I : SubsetIdx n k, ∏ i ∈ I.1, a i := rfl

/-- Zero-th elementary symmetric polynomial `e_0(a) = 1`. -/
theorem elemSymPoly_zero {n : ℕ} (a : Fin n → ℝ) : elemSymPoly a 0 = 1 := by
  dsimp only [elemSymPoly]
  rw [Finset.sum_eq_single (⟨∅, Finset.card_empty⟩ : SubsetIdx n 0)]
  · simp
  · intro I _ hne; exact (hne (Subtype.ext (Finset.card_eq_zero.mp I.2))).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact recurrence `(k + 1) · e_{k+1}(a) = ∑_{|I|=k} (∏_{i ∈ I} a_i) · (∑_{j ∉ I} a_j)`. -/
theorem mul_elemSymPoly_succ {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * elemSymPoly a (k + 1) =
      ∑ I : SubsetIdx n k, (∏ i ∈ I.1, a i) * (∑ j ∈ Finset.univ \ I.1, a j) := by
  classical
  dsimp only [elemSymPoly]
  have h1 : (∑ I : SubsetIdx n k, (∏ i ∈ I.1, a i) * (∑ j ∈ Finset.univ \ I.1, a j)) =
      ∑ x : Σ I : SubsetIdx n k, {j : Fin n // j ∈ Finset.univ \ I.1},
        ∏ i ∈ insert x.2.1 x.1.1, a i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach (s := Finset.univ \ I.1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 ∉ I.1 := (Finset.mem_sdiff.mp j.2).2
    rw [Finset.prod_insert hj, mul_comm]
  have h2 : ((k + 1 : ℕ) : ℝ) * ∑ U : SubsetIdx n (k + 1), ∏ i ∈ U.1, a i =
      ∑ y : Σ U : SubsetIdx n (k + 1), {j : Fin n // j ∈ U.1}, ∏ i ∈ y.1.1, a i := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, U.2, nsmul_eq_mul]
  rw [h2, h1]; symm
  refine Finset.sum_bij
    (fun x _ ↦ ⟨⟨insert x.2.1 x.1.1, by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp x.2.2).2, x.1.2]⟩,
      ⟨x.2.1, Finset.mem_insert_self _ _⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun x₁ _ x₂ _ heq ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ rfl)
  · have hj : x₁.2.1 = x₂.2.1 := by simpa using congrArg (fun z ↦ z.2.1) heq
    have hU : insert x₁.2.1 x₁.1.1 = insert x₂.2.1 x₂.1.1 := by
      simpa using congrArg (fun z ↦ z.1.1) heq
    have hI : x₁.1 = x₂.1 := by
      apply Subtype.ext
      have h1' := congrArg (fun S ↦ S.erase x₁.2.1) hU
      rw [Finset.erase_insert (Finset.mem_sdiff.mp x₁.2.2).2, hj,
        Finset.erase_insert (Finset.mem_sdiff.mp x₂.2.2).2] at h1'
      exact h1'
    rcases x₁ with ⟨I₁, j₁⟩; rcases x₂ with ⟨I₂, j₂⟩
    dsimp only at hI hj; subst hI
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hj))
  · refine ⟨⟨⟨y.1.1.erase y.2.1, by rw [Finset.card_erase_of_mem y.2.2, y.1.2]; omega⟩,
      ⟨y.2.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩⟩,
      Finset.mem_univ _, ?_⟩
    refine Sigma.ext (Subtype.ext (Finset.insert_erase y.2.2)) ?_
    exact (Subtype.heq_iff_coe_eq (fun z ↦ by dsimp only; rw [Finset.insert_erase y.2.2])).mpr rfl

/-- Elementary symmetric polynomial step lower bound for bounded nonnegative `0 ≤ a_i ≤ M`. -/
theorem elemSymPoly_succ_ge {n : ℕ} {a : Fin n → ℝ} {M : ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (haM : ∀ i, a i ≤ M) (k : ℕ) :
    ((∑ i, a i) - (k : ℝ) * M) * elemSymPoly a k ≤
      ((k + 1 : ℕ) : ℝ) * elemSymPoly a (k + 1) := by
  rw [mul_elemSymPoly_succ, elemSymPoly, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ ha0 i)
  have hsplit : (∑ j ∈ Finset.univ \ I.1, a j) + (∑ j ∈ I.1, a j) = ∑ i, a i := by
    rw [Finset.sum_sdiff (Finset.subset_univ _)]
  have hI_le : ∑ j ∈ I.1, a j ≤ (k : ℝ) * M := by
    calc ∑ j ∈ I.1, a j ≤ ∑ _j ∈ I.1, M := Finset.sum_le_sum fun j _ ↦ haM j
      _ = (k : ℝ) * M := by rw [Finset.sum_const, I.2, nsmul_eq_mul]
  linarith

/-- Telescoped lower bound on `e_{k + m}(a) / e_k(a)` when `∑ a_i - (k + m) M ≥ c ≥ 0`. -/
theorem elemSymPoly_add_ge {n : ℕ} {a : Fin n → ℝ} {M c : ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (haM : ∀ i, a i ≤ M) (hM : 0 ≤ M) (hc : 0 ≤ c) (k m : ℕ)
    (hS : c ≤ (∑ i, a i) - ((k + m : ℕ) : ℝ) * M) :
    (c / ((k + m : ℕ) : ℝ)) ^ m * elemSymPoly a k ≤ elemSymPoly a (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hSm : c ≤ (∑ i, a i) - ((k + m : ℕ) : ℝ) * M := by
      have : ((k + m : ℕ) : ℝ) ≤ ((k + (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + m ≤ k + (m + 1))
      nlinarith
    have hstep := elemSymPoly_succ_ge ha0 haM (k + m)
    have hpos : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) := by positivity
    have hnn : 0 ≤ elemSymPoly a (k + m) :=
      Finset.sum_nonneg fun I _ ↦ Finset.prod_nonneg fun i _ ↦ ha0 i
    have h1 : (c / ((k + (m + 1) : ℕ) : ℝ)) * elemSymPoly a (k + m) ≤
        elemSymPoly a (k + (m + 1)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hge : c ≤ (∑ i, a i) - ((k + m : ℕ) : ℝ) * M := hSm
      have h2 := mul_le_mul_of_nonneg_right hge hnn
      have h3 : k + (m + 1) = (k + m) + 1 := by omega
      rw [h3]
      linarith
    have hpow_le : (c / ((k + (m + 1) : ℕ) : ℝ)) ^ m ≤ (c / ((k + m : ℕ) : ℝ)) ^ m := by
      cases m with
      | zero => simp
      | succ m' =>
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hc (by positivity)
            (by exact_mod_cast (by omega : k + (m' + 1) ≤ k + (m' + 1 + 1)))) _
    have hih := ih hSm
    have hkm_nn : 0 ≤ elemSymPoly a k :=
      Finset.sum_nonneg fun I _ ↦ Finset.prod_nonneg fun i _ ↦ ha0 i
    calc (c / ((k + (m + 1) : ℕ) : ℝ)) ^ (m + 1) * elemSymPoly a k
        = (c / ((k + (m + 1) : ℕ) : ℝ)) *
            ((c / ((k + (m + 1) : ℕ) : ℝ)) ^ m * elemSymPoly a k) := by rw [pow_succ']; ring
      _ ≤ (c / ((k + (m + 1) : ℕ) : ℝ)) *
            ((c / ((k + m : ℕ) : ℝ)) ^ m * elemSymPoly a k) := by gcongr
      _ ≤ (c / ((k + (m + 1) : ℕ) : ℝ)) * elemSymPoly a (k + m) := by gcongr
      _ ≤ elemSymPoly a (k + (m + 1)) := h1

private theorem planted_kikuchiEven_general_quad {n r ℓ : ℕ} (hr : Even r)
    (v w : Fin n → ℝ) (hwv : ∀ i, w i * v i = (w i) ^ 2) :
    plantedTestVec (ℓ := ℓ) w ⬝ᵥ
      (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ plantedTestVec w) =
      (((ℓ + r / 2).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) *
        elemSymPoly (fun i ↦ (w i) ^ 2) (ℓ + r / 2) := by
  classical
  let h := r / 2
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  let a : Fin n → ℝ := fun i ↦ (w i) ^ 2
  simp only [dotProduct, Matrix.mulVec, kikuchiMatrixEven_apply]
  have hterm : ∀ (I J : SubsetIdx n ℓ) (hIJ : (I.1 ∆ J.1).card = r),
      plantedTestVec w I * plantedTensor v ⟨I.1 ∆ J.1, hIJ⟩ * plantedTestVec w J =
      ∏ i ∈ I.1 ∪ J.1, a i := by
    intro I J hIJ
    simp only [plantedTestVec_apply]
    have hdisj : Disjoint (I.1 \ J.1) (J.1 \ I.1) := disjoint_sdiff_sdiff
    have hI : (∏ i ∈ I.1, w i) = (∏ i ∈ I.1 \ J.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i) := by
      rw [← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hJ : (∏ i ∈ J.1, w i) = (∏ i ∈ J.1 \ I.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i) := by
      rw [Finset.inter_comm I.1 J.1,
        ← Finset.prod_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hD : (∏ i ∈ I.1 ∆ J.1, v i) = (∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ J.1 \ I.1, v i) := by
      rw [symmDiff_def, Finset.prod_union hdisj]
    have hU : I.1 ∪ J.1 = (I.1 \ J.1) ∪ (J.1 \ I.1) ∪ (I.1 ∩ J.1) := by
      ext i; simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hd1 : Disjoint ((I.1 \ J.1) ∪ (J.1 \ I.1)) (I.1 ∩ J.1) :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_left.mono_right Finset.inter_subset_right, by
          rw [Finset.inter_comm]
          exact disjoint_sdiff_self_left.mono_right Finset.inter_subset_right⟩
    rw [hI, hJ, hD, hU, Finset.prod_union hd1, Finset.prod_union hdisj]
    have hp1 : (∏ i ∈ I.1 \ J.1, w i) * (∏ i ∈ I.1 \ J.1, v i) = ∏ i ∈ I.1 \ J.1, a i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ hwv i
    have hp2 : (∏ i ∈ J.1 \ I.1, w i) * (∏ i ∈ J.1 \ I.1, v i) = ∏ i ∈ J.1 \ I.1, a i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ hwv i
    have hp3 : (∏ i ∈ I.1 ∩ J.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i) = ∏ i ∈ I.1 ∩ J.1, a i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by simp [a, sq]
    calc (∏ i ∈ I.1 \ J.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i) *
          ((∏ i ∈ I.1 \ J.1, v i) * (∏ i ∈ J.1 \ I.1, v i)) *
          ((∏ i ∈ J.1 \ I.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i))
        = ((∏ i ∈ I.1 \ J.1, w i) * (∏ i ∈ I.1 \ J.1, v i)) *
          ((∏ i ∈ J.1 \ I.1, w i) * (∏ i ∈ J.1 \ I.1, v i)) *
          ((∏ i ∈ I.1 ∩ J.1, w i) * (∏ i ∈ I.1 ∩ J.1, w i)) := by ring
      _ = _ := by rw [hp1, hp2, hp3]
  have hsum_pair :
      (∑ I : SubsetIdx n ℓ, plantedTestVec w I * ∑ J : SubsetIdx n ℓ,
        (if h : (I.1 ∆ J.1).card = r then plantedTensor v ⟨I.1 ∆ J.1, h⟩ else 0) *
          plantedTestVec w J) =
      ∑ p ∈ (Finset.univ : Finset (SubsetIdx n ℓ × SubsetIdx n ℓ)).filter
        (fun p ↦ (p.1.1 ∆ p.2.1).card = r), ∏ i ∈ p.1.1 ∪ p.2.1, a i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with hIJ
    · have := hterm I J hIJ; linarith
    · ring
  rw [hsum_pair, elemSymPoly, Finset.mul_sum]
  let Pairs := (Finset.univ : Finset (SubsetIdx n ℓ × SubsetIdx n ℓ)).filter
    fun p ↦ (p.1.1 ∆ p.2.1).card = r
  let Fib (U : SubsetIdx n (ℓ + h)) := Pairs.filter fun p ↦ p.1.1 ∪ p.2.1 = U.1
  have hpart : ∑ p ∈ Pairs, ∏ i ∈ p.1.1 ∪ p.2.1, a i =
      ∑ U : SubsetIdx n (ℓ + h), ∑ p ∈ Fib U, ∏ i ∈ p.1.1 ∪ p.2.1, a i := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.Subset.antisymm ?_ ?_) fun _ _ ↦ rfl
      · intro p hp
        have hIJ : (p.1.1 ∆ p.2.1).card = r := (Finset.mem_filter.mp hp).2
        have hsd : (p.1.1 \ p.2.1).card = h := by
          have := card_symmDiff_eq_two_mul_card_sdiff (p.1.2.trans p.2.2.symm); omega
        have hUc : (p.1.1 ∪ p.2.1).card = ℓ + h := by
          rw [← Finset.sdiff_union_self_eq_union,
            Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            hsd, p.2.2]; omega
        exact Finset.mem_biUnion.mpr ⟨⟨p.1.1 ∪ p.2.1, hUc⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨U, _, hU⟩
        exact (Finset.mem_filter.mp hU).1
    · intro U₁ _ U₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne (Subtype.ext ((Finset.mem_filter.mp hp₁).2.symm.trans
        (Finset.mem_filter.mp hp₂).2))
  rw [hpart]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hconst : ∀ p ∈ Fib U, ∏ i ∈ p.1.1 ∪ p.2.1, a i = ∏ i ∈ U.1, a i := fun p hp ↦ by
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfib_card : (Fib U).card = (ℓ + h).choose h * ℓ.choose h := by
    let Choice := (U.1.powersetCard h).sigma fun A ↦ (U.1 \ A).powersetCard h
    have hC : Choice.card = (ℓ + h).choose h * ℓ.choose h := by
      rw [Finset.card_sigma]
      have hinner : ∀ A ∈ U.1.powersetCard h, ((U.1 \ A).powersetCard h).card = ℓ.choose h := by
        intro A hA; have hm := Finset.mem_powersetCard.mp hA
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hm.1, U.2, hm.2]; simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        U.2]
    rw [← hC]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1.1 \ p.2.1, p.2.1 \ p.1.1⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · have hpP := (Finset.mem_filter.mp hp).1
      have hpU := (Finset.mem_filter.mp hp).2
      have hIJ := (Finset.mem_filter.mp hpP).2
      have hsd1 : (p.1.1 \ p.2.1).card = h := by
        have := card_symmDiff_eq_two_mul_card_sdiff (p.1.2.trans p.2.2.symm); omega
      have hsd2 : (p.2.1 \ p.1.1).card = h := by
        have := card_symmDiff_eq_two_mul_card_sdiff (p.2.2.trans p.1.2.symm)
        rw [symmDiff_comm] at this; omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hsd1⟩,
        Finset.mem_powersetCard.mpr ⟨?_, hsd2⟩⟩
      · rw [← hpU]; exact Finset.sdiff_subset.trans Finset.subset_union_left
      · intro z hz
        have hzU : z ∈ U.1 := hpU ▸ Finset.subset_union_right (Finset.sdiff_subset hz)
        exact Finset.mem_sdiff.mpr ⟨hzU,
          fun hz1 ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hz1).1⟩
    · have hU₁ := (Finset.mem_filter.mp hp₁).2
      have hU₂ := (Finset.mem_filter.mp hp₂).2
      have hA : p₁.1.1 \ p₁.2.1 = p₂.1.1 \ p₂.2.1 := congrArg Sigma.fst heq
      have hB : p₁.2.1 \ p₁.1.1 = p₂.2.1 \ p₂.1.1 := congrArg Sigma.snd heq
      have h1 : p₁.1 = p₂.1 := by
        apply Subtype.ext; ext z
        have hU : z ∈ p₁.1.1 ∪ p₁.2.1 ↔ z ∈ p₂.1.1 ∪ p₂.2.1 := by rw [hU₁, hU₂]
        have hB' : z ∈ p₁.2.1 \ p₁.1.1 ↔ z ∈ p₂.2.1 \ p₂.1.1 := by rw [hB]
        simp only [Finset.mem_union, Finset.mem_sdiff] at hU hB'
        constructor
        · intro hz; by_cases hz2 : z ∈ p₂.1.1
          · exact hz2
          · rcases hU.mp (Or.inl hz) with h | h
            · exact h
            · exact ((hB'.mpr ⟨h, hz2⟩).2 hz).elim
        · intro hz; by_cases hz1 : z ∈ p₁.1.1
          · exact hz1
          · rcases hU.mpr (Or.inl hz) with h | h
            · exact h
            · exact ((hB'.mp ⟨h, hz1⟩).2 hz).elim
      have h2 : p₁.2 = p₂.2 := by
        apply Subtype.ext; ext z
        have hU : z ∈ p₁.1.1 ∪ p₁.2.1 ↔ z ∈ p₂.1.1 ∪ p₂.2.1 := by rw [hU₁, hU₂]
        have hA' : z ∈ p₁.1.1 \ p₁.2.1 ↔ z ∈ p₂.1.1 \ p₂.2.1 := by rw [hA]
        simp only [Finset.mem_union, Finset.mem_sdiff] at hU hA'
        constructor
        · intro hz; by_cases hz2 : z ∈ p₂.2.1
          · exact hz2
          · rcases hU.mp (Or.inr hz) with h | h
            · exact ((hA'.mpr ⟨h, hz2⟩).2 hz).elim
            · exact h
        · intro hz; by_cases hz1 : z ∈ p₁.2.1
          · exact hz1
          · rcases hU.mpr (Or.inr hz) with h | h
            · exact ((hA'.mp ⟨h, hz1⟩).2 hz).elim
            · exact h
      exact Prod.ext h1 h2
    · simp only [Choice, Finset.mem_sigma, Finset.mem_powersetCard] at hy
      rcases hy with ⟨⟨hAsub, hAc⟩, ⟨hBsub, hBc⟩⟩
      have hBsubU : y.2 ⊆ U.1 := hBsub.trans Finset.sdiff_subset
      have hdAB : Disjoint y.1 y.2 := by
        rw [Finset.disjoint_left]; intro z hzA hzB; exact (Finset.mem_sdiff.mp (hBsub hzB)).2 hzA
      let Iset := U.1 \ y.2
      let Jset := U.1 \ y.1
      have hIc : Iset.card = ℓ := by rw [Finset.card_sdiff_of_subset hBsubU, U.2, hBc]; omega
      have hJc : Jset.card = ℓ := by rw [Finset.card_sdiff_of_subset hAsub, U.2, hAc]; omega
      have hIJ_s : Iset \ Jset = y.1 := by
        ext z; simp only [Iset, Jset, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨hzU, _⟩, hnot⟩; by_contra hnotA; exact hnot ⟨hzU, hnotA⟩
        · intro hzA; exact ⟨⟨hAsub hzA, fun hzB ↦ Finset.disjoint_left.mp hdAB hzA hzB⟩,
            fun h ↦ h.2 hzA⟩
      have hJI_s : Jset \ Iset = y.2 := by
        ext z; simp only [Iset, Jset, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨hzU, _⟩, hnot⟩; by_contra hnotB; exact hnot ⟨hzU, hnotB⟩
        · intro hzB; exact ⟨⟨hBsubU hzB, fun hzA ↦ Finset.disjoint_left.mp hdAB hzA hzB⟩,
            fun h ↦ h.2 hzB⟩
      have hUeq : Iset ∪ Jset = U.1 := by
        ext z; simp only [Iset, Jset, Finset.mem_union, Finset.mem_sdiff]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hzU; by_cases hzB : z ∈ y.2
          · right; exact ⟨hzU, fun hzA ↦ Finset.disjoint_left.mp hdAB hzA hzB⟩
          · left; exact ⟨hzU, hzB⟩
      have hIJ_c : (Iset ∆ Jset).card = r := by
        rw [card_symmDiff_eq_two_mul_card_sdiff (hIc.trans hJc.symm), hIJ_s, hAc]; omega
      refine ⟨(⟨Iset, hIc⟩, ⟨Jset, hJc⟩), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hIJ_c⟩, hUeq⟩, Sigma.ext hIJ_s (heq_of_eq hJI_s)⟩
  exact_mod_cast hfib_card

/-- **Even-`r` General-Prior Planted Quadratic Form Lower Bound**:
for even `r = 2h ≥ 4`, any `v : Fin n → ℝ`, and `w_i = v_i · 1_{|v_i| ≤ K}` satisfying
`∑ w_i² ≥ n / 4`, with `r ≤ ℓ` and `16 · K² · ℓ ≤ n`,
`‖M_ℓ(v^{\otimes r})‖_{sp} ≥ (1 / (64 · h²)^h) · (n · ℓ)^{r/2}`. -/
theorem planted_kikuchiEven_general_rayleigh {n r ℓ : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    (hℓr : r ≤ ℓ) {K : ℝ} (hK : 0 < K) (hℓn : 16 * K ^ 2 * (ℓ : ℝ) ≤ (n : ℝ))
    {v : Fin n → ℝ}
    (hS : (n : ℝ) / 4 ≤ ∑ i : Fin n, (if |v i| ≤ K then v i else 0) ^ 2) :
    ((1 : ℝ) / ((64 * ((r / 2 : ℕ) : ℝ) ^ 2) ^ (r / 2))) * ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) ≤
      matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v)) := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  let w : Fin n → ℝ := fun i ↦ if |v i| ≤ K then v i else 0
  let a : Fin n → ℝ := fun i ↦ (w i) ^ 2
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ sq_nonneg _
  have haM : ∀ i, a i ≤ K ^ 2 := fun i ↦ by
    dsimp only [a, w]; split_ifs with h1
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [zero_pow (by norm_num)]; exact sq_nonneg K
  have hwv : ∀ i, w i * v i = a i := fun i ↦ by
    dsimp only [a, w]; split_ifs <;> ring
  have hquad : plantedTestVec (ℓ := ℓ) w ⬝ᵥ
      (kikuchiMatrixEven n r ℓ (plantedTensor v) *ᵥ plantedTestVec w) =
      (((ℓ + h).choose h * ℓ.choose h : ℕ) : ℝ) * elemSymPoly a (ℓ + h) :=
    planted_kikuchiEven_general_quad hr v w hwv
  -- Lower bound `e_{ℓ+h}(a) / e_ℓ(a)` using `elemSymPoly_add_ge` with `c = n / 8`, `M = K^2`!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    nlinarith [sq_pos_of_pos hK]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hS_margin : (n : ℝ) / 8 ≤ (∑ i, a i) - ((ℓ + h : ℕ) : ℝ) * K ^ 2 := by
    have hℓh : ((ℓ + h : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ + h ≤ 2 * ℓ)
    have hKℓ : 2 * (ℓ : ℝ) * K ^ 2 ≤ (n : ℝ) / 8 := by linarith
    have : ((ℓ + h : ℕ) : ℝ) * K ^ 2 ≤ (n : ℝ) / 8 := by nlinarith [sq_nonneg K]
    dsimp only [a]; linarith
  have he_ℓ_pos : 0 < elemSymPoly a ℓ := by
    have h0 : elemSymPoly a 0 = 1 := by
      dsimp only [elemSymPoly]
      rw [Finset.sum_eq_single (⟨∅, Finset.card_empty⟩ : SubsetIdx n 0)]
      · simp
      · intro I _ hne; exact (hne (Subtype.ext (Finset.card_eq_zero.mp I.2))).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hSℓ : (n : ℝ) / 8 ≤ (∑ i, a i) - ((0 + ℓ : ℕ) : ℝ) * K ^ 2 := by
      have : ((0 + ℓ : ℕ) : ℝ) ≤ ((ℓ + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 + ℓ ≤ ℓ + h)
      nlinarith [sq_nonneg K]
    have hge := elemSymPoly_add_ge ha0 haM (sq_nonneg K) (by positivity : (0 : ℝ) ≤ (n : ℝ) / 8)
      0 ℓ hSℓ
    rw [zero_add, h0, mul_one] at hge
    exact lt_of_lt_of_le (by positivity) hge
  have hratio := elemSymPoly_add_ge ha0 haM (sq_nonneg K) (by positivity : (0 : ℝ) ≤ (n : ℝ) / 8)
    ℓ h hS_margin
  have hdot_eq : plantedTestVec (ℓ := ℓ) w ⬝ᵥ plantedTestVec w = elemSymPoly a ℓ := by
    simp only [dotProduct, plantedTestVec_apply, elemSymPoly, a]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by ring
  have hray := rayleigh_div_le_matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v))
    (by rw [hdot_eq]; exact he_ℓ_pos)
  rw [hquad, hdot_eq] at hray
  have hray_ge : (((ℓ + h).choose h * ℓ.choose h : ℕ) : ℝ) *
      (((n : ℝ) / 8) / ((ℓ + h : ℕ) : ℝ)) ^ h ≤
      matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v)) := by
    refine le_trans ?_ hray
    rw [le_div_iff₀ he_ℓ_pos]
    have h1 := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ (((ℓ + h).choose h * ℓ.choose h : ℕ) : ℝ) by positivity)
    linarith
  -- Bound `((ℓ+h).choose h * ℓ.choose h) * ((n/8)/(ℓ+h))^h ≥ (1 / (64 h^2)^h) * (n * ℓ)^h`!
  have hℓ_ch : ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h ≤ (ℓ.choose h : ℝ) := by
    have hm1 : 1 ≤ ℓ / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h1 : ℓ ≤ 2 * h * (ℓ / h) := by
      have hlt := Nat.lt_mul_div_succ ℓ (show 0 < h by omega)
      have h2 : h * (ℓ / h + 1) ≤ 2 * h * (ℓ / h) := by nlinarith
      omega
    have hdiv : (ℓ : ℝ) / (2 * (h : ℝ)) ≤ ((ℓ / h : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by linarith : ℓ ≤ (ℓ / h) * (2 * h))
    have hch : (ℓ / h) ^ h ≤ ℓ.choose h := by
      have h2 : (ℓ / h) ^ h ≤ ((ℓ / h) * h).choose h := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos h)
        rw [mul_comm (((ℓ / h) * h).choose h) h.factorial,
          ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have hp : (∏ j ∈ Finset.range h, ((ℓ / h) * (h - j))) ≤
            ∏ j ∈ Finset.range h, ((ℓ / h) * h - j) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have hkj : j ≤ (ℓ / h) * j := Nat.le_mul_of_pos_left j hm1
          rw [Nat.mul_sub]; omega
        have hlhs : (∏ j ∈ Finset.range h, ((ℓ / h) * (h - j))) = (ℓ / h) ^ h * h.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          congr 1; rw [← Nat.descFactorial_self h, Nat.descFactorial_eq_prod_range]
        rwa [← hlhs]
      exact h2.trans (Nat.choose_le_choose h (Nat.div_mul_le_self ℓ h))
    exact (pow_le_pow_left₀ (by positivity) hdiv h).trans (by exact_mod_cast hch)
  have hℓh_ch : ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h ≤ ((ℓ + h).choose h : ℝ) :=
    hℓ_ch.trans (by exact_mod_cast Nat.choose_le_choose h (Nat.le_add_right ℓ h))
  have hdiv_n : (n : ℝ) / (16 * (ℓ : ℝ)) ≤ ((n : ℝ) / 8) / ((ℓ + h : ℕ) : ℝ) := by
    have hℓh : ((ℓ + h : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ + h ≤ 2 * ℓ)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfinal : ((1 : ℝ) / ((64 * (h : ℝ) ^ 2) ^ h)) * ((n : ℝ) * (ℓ : ℝ)) ^ h ≤
      (((ℓ + h).choose h * ℓ.choose h : ℕ) : ℝ) * (((n : ℝ) / 8) / ((ℓ + h : ℕ) : ℝ)) ^ h := by
    have h1 := mul_le_mul hℓh_ch hℓ_ch (by positivity) (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) hdiv_n h
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hlhs :
        ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h * ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h *
          ((n : ℝ) / (16 * (ℓ : ℝ))) ^ h =
        ((1 : ℝ) / ((64 * (h : ℝ) ^ 2) ^ h)) * ((n : ℝ) * (ℓ : ℝ)) ^ h := by
      rw [one_div, ← inv_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1; field_simp [hℓ_pos.ne', show (h : ℝ) ≠ 0 by positivity]; ring
    rw [hlhs] at h3
    rw [Nat.cast_mul]; exact h3
  exact hfinal.trans hray_ge

/-- **Truncated Second-Moment Level**:
for any measure `π` on `ℝ` with `∫ x² ∂π = 1`, there exists `K : ℕ` with `1 ≤ K`
such that `∫_{|x| ≤ K} x² ∂π ≥ 1/2`. -/
theorem truncated_sq_level_exists {π : Measure ℝ}
    (hπ_int : Integrable (fun x : ℝ ↦ x ^ 2) π) (hπ_one : (∫ x : ℝ, x ^ 2 ∂π) = 1) :
    ∃ K : ℕ, 1 ≤ K ∧ (1 / 2 : ℝ) ≤ ∫ x : ℝ, (if |x| ≤ (K : ℝ) then x ^ 2 else 0) ∂π := by
  let fm (m : ℕ) (x : ℝ) : ℝ := if |x| ≤ (m : ℝ) then x ^ 2 else 0
  have hfm_meas : ∀ m, AEStronglyMeasurable (fm m) π := fun m ↦
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_id.pow_const 2) measurable_const).aestronglyMeasurable
  have hfm_bound : ∀ m, ∀ᵐ x ∂π, ‖fm m x‖ ≤ x ^ 2 :=
    fun m ↦ Filter.Eventually.of_forall fun x ↦ by
    dsimp only [fm]; split_ifs <;> simp [sq_nonneg x]
  have hfm_tend : ∀ᵐ x ∂π, Filter.Tendsto (fun m ↦ fm m x) Filter.atTop (nhds (x ^ 2)) :=
    Filter.Eventually.of_forall fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici (Nat.ceil |x|), Filter.mem_atTop _, fun m hm ↦ ?_⟩
      dsimp only [fm]
      rw [ite_eq_left ((Nat.le_ceil |x|).trans (by exact_mod_cast hm))]
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ x ^ 2) hfm_meas hπ_int hfm_bound hfm_tend
  rw [hπ_one] at htend
  rcases (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)) with ⟨K₀, hK₀⟩
  refine ⟨max K₀ 1, le_max_right _ _, ?_⟩
  have h1 := hK₀ (max K₀ 1) (le_max_left _ _)
  rw [Real.dist_eq] at h1
  linarith [abs_lt.mp h1 |>.1]

/-- **Chebyshev Tail Bound for Truncated Coordinate Squares**:
for any probability measure `π` on `ℝ` and truncation threshold `K > 0` with
`∫_{|x| ≤ K} x² ∂π ≥ 1/2`, the i.i.d. sum `S(v) = ∑_i (v_i · 1_{|v_i| ≤ K})²` satisfies
`P[S(v) < n / 4] ≤ 16 · K⁴ / n` for all `n ≥ 1`. -/
theorem truncated_sq_sum_tail_bound {π : Measure ℝ} [IsProbabilityMeasure π] {K : ℝ} (hK : 0 < K)
    (hK_int : (1 / 2 : ℝ) ≤ ∫ x : ℝ, (if |x| ≤ K then x ^ 2 else 0) ∂π) {n : ℕ} (hn1 : 1 ≤ n) :
    (Measure.pi (fun _ : Fin n ↦ π)).real
      {v : Fin n → ℝ | ∑ i : Fin n, (if |v i| ≤ K then v i else 0) ^ 2 < (n : ℝ) / 4} ≤
    16 * K ^ 4 / (n : ℝ) := by
  classical
  let φ : ℝ → ℝ := fun x ↦ if |x| ≤ K then x else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  have hφ2_eq : ∀ x : ℝ, (φ x) ^ 2 = if |x| ≤ K then x ^ 2 else 0 := fun x ↦ by
    dsimp only [φ]; split_ifs <;> ring
  let μ₂ : ℝ := ∫ x : ℝ, (φ x) ^ 2 ∂π
  have hμ₂_ge : (1 / 2 : ℝ) ≤ μ₂ := by dsimp only [μ₂]; simp_rw [hφ2_eq]; exact hK_int
  have hφ2_le : ∀ x : ℝ, (φ x) ^ 2 ≤ K ^ 2 := fun x ↦ by
    rw [hφ2_eq]; split_ifs with h1
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · positivity
  have hφ2_int : Integrable (fun x : ℝ ↦ (φ x) ^ 2) π :=
    Integrable.of_bound (hφ_meas.pow_const 2).aestronglyMeasurable (K ^ 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hφ2_le x)
  have hμ₂_le : μ₂ ≤ K ^ 2 := by
    calc μ₂ ≤ ∫ _ : ℝ, K ^ 2 ∂π :=
          MeasureTheory.integral_mono hφ2_int (integrable_const _) hφ2_le
      _ = K ^ 2 := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
  let μ_v := Measure.pi (fun _ : Fin n ↦ π)
  let Y : (Fin n → ℝ) → ℝ := fun v ↦ ∑ i : Fin n, ((φ (v i)) ^ 2 - μ₂)
  have hY_meas : Measurable Y := Finset.measurable_sum _ fun i _ ↦
    ((hφ_meas.comp (measurable_pi_apply i)).pow_const 2).sub measurable_const
  have hY_int2 : Integrable (fun v ↦ (Y v) ^ 2) μ_v :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable (((n : ℝ) * K ^ 2) ^ 2)
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |Y v| ≤ (n : ℝ) * K ^ 2 := by
          calc |Y v| ≤ ∑ i : Fin n, |(φ (v i)) ^ 2 - μ₂| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_le]; constructor <;> linarith [sq_nonneg (φ (v i)), hφ2_le (v i), hμ₂_ge,
                  hμ₂_le]
            _ = (n : ℝ) * K ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have hvar_eq : ∫ v, (Y v) ^ 2 ∂μ_v ≤ (n : ℝ) * K ^ 4 := by
    have hexp : ∀ v, (Y v) ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        ((φ (v i)) ^ 2 - μ₂) * ((φ (v j)) ^ 2 - μ₂) := fun v ↦ by
      simp only [Y, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    simp_rw [hexp]
    have hterm_int : ∀ i j : Fin n, Integrable
        (fun v : Fin n → ℝ ↦ ((φ (v i)) ^ 2 - μ₂) * ((φ (v j)) ^ 2 - μ₂)) μ_v := fun i j ↦
      Integrable.of_bound
        ((((hφ_meas.comp (measurable_pi_apply i)).pow_const 2).sub measurable_const).mul
          (((hφ_meas.comp (measurable_pi_apply j)).pow_const 2).sub
            measurable_const)).aestronglyMeasurable
        (K ^ 4) (Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hi : |(φ (v i)) ^ 2 - μ₂| ≤ K ^ 2 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg (φ (v i)), hφ2_le (v i), hμ₂_ge,
              hμ₂_le]
          have hj : |(φ (v j)) ^ 2 - μ₂| ≤ K ^ 2 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg (φ (v j)), hφ2_le (v j), hμ₂_ge,
              hμ₂_le]
          have := mul_le_mul hi hj (abs_nonneg _) (by positivity)
          linarith [show K ^ 2 * K ^ 2 = K ^ 4 by ring])
    rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j)]
    have hrow : ∀ i : Fin n, (∫ v, ∑ j : Fin n,
        ((φ (v i)) ^ 2 - μ₂) * ((φ (v j)) ^ 2 - μ₂) ∂μ_v) ≤ K ^ 4 := by
      intro i
      rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hterm_int i j)]
      have hdiag : ∀ j : Fin n, j ≠ i →
          ∫ v, ((φ (v i)) ^ 2 - μ₂) * ((φ (v j)) ^ 2 - μ₂) ∂μ_v = 0 := by
        intro j hji
        let g : Fin n → ℝ → ℝ := fun k x ↦
          if k = i then (φ x) ^ 2 - μ₂ else if k = j then (φ x) ^ 2 - μ₂ else 1
        have hprod_eq : (fun v : Fin n → ℝ ↦ ((φ (v i)) ^ 2 - μ₂) * ((φ (v j)) ^ 2 - μ₂)) =
            fun v ↦ ∏ k : Fin n, g k (v k) := by
          ext v
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (v k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ g k (v k))
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
          have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, g k (v k)) = 1 :=
            Finset.prod_eq_one fun k hk ↦ by
              have hk2 : k ≠ j := (Finset.mem_erase.mp hk).1
              have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [g, hk1, hk2]
          rw [hrest, mul_one]; simp [g, hji]
        rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod (f := g) (μ := fun _ ↦ π)]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [g, ↓reduceIte]
        rw [MeasureTheory.integral_sub hφ2_int (integrable_const _), MeasureTheory.integral_const,
          probReal_univ, one_smul, sub_self]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hdiag j hji)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      calc ∫ v, ((φ (v i)) ^ 2 - μ₂) * ((φ (v i)) ^ 2 - μ₂) ∂μ_v
          ≤ ∫ _ : Fin n → ℝ, K ^ 4 ∂μ_v :=
            MeasureTheory.integral_mono (hterm_int i i) (integrable_const _) fun v ↦ by
              have hi : |(φ (v i)) ^ 2 - μ₂| ≤ K ^ 2 := by
                rw [abs_le]; constructor <;> linarith [sq_nonneg (φ (v i)), hφ2_le (v i), hμ₂_ge,
                  hμ₂_le]
              have := mul_le_mul hi hi (abs_nonneg _) (by positivity)
              have hsq : ((φ (v i)) ^ 2 - μ₂) * ((φ (v i)) ^ 2 - μ₂) =
                  |(φ (v i)) ^ 2 - μ₂| * |(φ (v i)) ^ 2 - μ₂| := by
                rw [← sq, ← sq, sq_abs]
              linarith [show K ^ 2 * K ^ 2 = K ^ 4 by ring]
        _ = K ^ 4 := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    calc ∑ i : Fin n, ∫ v, ∑ j : Fin n, ((φ (v i)) ^ 2 - μ₂) * ((φ (v j)) ^ 2 - μ₂) ∂μ_v
        ≤ ∑ _i : Fin n, K ^ 4 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (n : ℝ) * K ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun v ↦ sq_nonneg (Y v)) hY_int2 (((n : ℝ) / 4) ^ 2)
  have hsub : {v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} ⊆
      {v | ((n : ℝ) / 4) ^ 2 ≤ (Y v) ^ 2} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    have h1 : (n : ℝ) / 4 ≤ -Y v := by
      dsimp only [Y]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℝ) / 2 ≤ (n : ℝ) * μ₂ := by nlinarith
      linarith
    simpa [neg_sq] using pow_le_pow_left₀ (by positivity) h1 2
  have hpos_den : (0 : ℝ) < ((n : ℝ) / 4) ^ 2 := by positivity
  have hprob_le : μ_v.real {v | ((n : ℝ) / 4) ^ 2 ≤ (Y v) ^ 2} ≤
      ((n : ℝ) * K ^ 4) / ((n : ℝ) / 4) ^ 2 :=
    (le_div_iff₀ hpos_den).mpr (by rw [mul_comm]; exact hmark.trans hvar_eq)
  have hsimp : ((n : ℝ) * K ^ 4) / ((n : ℝ) / 4) ^ 2 = 16 * K ^ 4 / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  exact ((measureReal_mono hsub).trans hprob_le).trans_eq hsimp

/-- **General-Prior Detection Theorem (`main.tex:403-404`, Even `r ≥ 4`)**:
for every even `r ≥ 4` and **every** probability measure `π` on `ℝ` with `Integrable (· ^ 2) π`
and `∫ x² ∂π = 1` (zero additional moment assumptions), there exist `δ > 0` and `C_r > 0`
(depending ONLY on `r`, independent of `π`!) such that for every `ε > 0`, for sufficiently large
`n` and every `r ≤ ℓ ≤ n^δ`, the Kikuchi spectral-norm detector achieves null error `≤ ε` and
joint planted error `P_{v ~ π^{\otimes n}, G}[f(G + λ v^{\otimes r}) = false] ≤ ε` whenever
`λ ≥ C_r · n^{-r/4} · ℓ^{1/2 - r/4}`. -/
theorem thm_general_prior_even {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r) :
    ∃ (δ C_det : ℝ), 0 < δ ∧ 0 < C_det ∧
      ∀ (π : Measure ℝ) [IsProbabilityMeasure π],
        Integrable (fun x : ℝ ↦ x ^ 2) π →
        (∫ x : ℝ, x ^ 2 ∂π) = 1 →
        ∀ (ε : ℝ), 0 < ε →
          ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, r ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
            ∃ (B : ℝ), 0 < B ∧
              (gaussianTensorMeasure n r).real
                {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≤ ε ∧
              ∀ (lam : ℝ),
                C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) ≤ lam →
                ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
                  {p : (Fin n → ℝ) × SymTensor n r |
                    matrixSpectralNorm (kikuchiMatrixEven n r ℓ (spikedTensor lam p.1 p.2)) ≤ B} ≤
                  ε := by
  classical
  let h := r / 2
  have hh_pos : 0 < h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hmain⟩ := thm_main_even hr (by omega)
  let C_det : ℝ := 4 * C₁ * ((64 * (h : ℝ) ^ 2) ^ h)
  refine ⟨min δ₁ (1 / 4), C_det, lt_min hδ₁ (by norm_num), by positivity, ?_⟩
  intro π _ hπ_int hπ_one ε hε
  obtain ⟨Knat, hK1, hK_int⟩ := truncated_sq_level_exists hπ_int hπ_one
  let K : ℝ := (Knat : ℝ)
  have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < Knat by omega)
  obtain ⟨N₁, hN₁⟩ := hmain (ε / 2) (by linarith)
  let N₂ : ℕ := Nat.ceil (32 * K ^ 4 / ε) + 1
  let N₃ : ℕ := Nat.ceil ((16 * K ^ 2) ^ (4 / 3 : ℝ)) + 1
  let N₀ : ℕ := max (max N₁ N₂) (max N₃ 16)
  refine ⟨N₀, fun n hn ℓ hℓr hℓ_le ↦ ?_⟩
  have hn1 : 1 ≤ n := by
    have : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn); omega
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN₃ : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hℓ_δ₁ : (ℓ : ℝ) ≤ (n : ℝ) ^ δ₁ :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_left _ _))
  have hℓ_14 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (min_le_right _ _))
  have h16K2ℓn : 16 * K ^ 2 * (ℓ : ℝ) ≤ (n : ℝ) := by
    have hbase : 16 * K ^ 2 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (16 * K ^ 2) ^ (4 / 3 : ℝ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN₃))
      calc 16 * K ^ 2 = ((16 * K ^ 2) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hmul := mul_le_mul hbase hℓ_14 (by positivity) (by positivity)
    rw [← Real.rpow_add (by exact_mod_cast hn1)] at hmul
    norm_num at hmul; exact hmul
  let B : ℝ := C₁ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)
  have hB_pos : 0 < B := by
    have : 0 < ℓ := by omega
    dsimp only [B]; positivity
  refine ⟨B, hB_pos, (hN₁ n hnN₁ ℓ hℓ_δ₁).trans (by linarith), ?_⟩
  intro lam hlam
  let φ : ℝ → ℝ := fun x ↦ if |x| ≤ K then x else 0
  have hcheb : (Measure.pi (fun _ : Fin n ↦ π)).real
      {v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} ≤ ε / 2 := by
    have h1 : 32 * K ^ 4 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hnN₂))
    have h2 : 32 * K ^ 4 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (truncated_sq_sum_tail_bound hK_pos hK_int hn1).trans
      ((div_le_iff₀ hn_pos).mpr (by linarith))
  -- Step 3: Combine via union bound on `(Measure.pi _).prod (gaussianTensorMeasure n r)`!
  have hplanted_2B : ∀ v : Fin n → ℝ, (n : ℝ) / 4 ≤ ∑ i : Fin n, (φ (v i)) ^ 2 →
      2 * B < lam * matrixSpectralNorm (kikuchiMatrixEven n r ℓ (plantedTensor v)) := by
    intro v hSv
    have hpl := planted_kikuchiEven_general_rayleigh hr hr4 hℓr hK_pos h16K2ℓn hSv
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hhr : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
      rcases hr with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring
    have hprod : C_det * (n : ℝ) ^ (-(r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
        (((1 : ℝ) / ((64 * (h : ℝ) ^ 2) ^ h)) * ((n : ℝ) * (ℓ : ℝ)) ^ h) = 4 * B := by
      dsimp only [C_det, B]
      have h1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h =
          (n : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (h : ℝ) = (r : ℝ) / 2 from hhr, Real.mul_rpow hn_pos.le hℓ_pos.le]
        congr 1 <;> [congr 1; congr 1] <;> ring
      have h2 : ((n : ℝ) * (ℓ : ℝ)) ^ h = (n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2) := by
        rw [← Real.rpow_natCast, show (h : ℝ) = (r : ℝ) / 2 from hhr,
          Real.mul_rpow hn_pos.le hℓ_pos.le]
      rw [h1, h2, Real.sqrt_eq_rpow]
      have hcan : ((64 * (h : ℝ) ^ 2) ^ h) * (1 / ((64 * (h : ℝ) ^ 2) ^ h)) = 1 :=
        mul_one_div_cancel (by positivity)
      have hn_comb : (n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 2) =
        (n : ℝ) ^ ((r : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hℓ_comb : (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 2) =
          (ℓ : ℝ) ^ ((r : ℝ) / 4) * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; congr 1; ring
      calc 4 * C₁ * (64 * (h : ℝ) ^ 2) ^ h * (n : ℝ) ^ (-(r : ℝ) / 4) *
            (ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) *
            (1 / (64 * (h : ℝ) ^ 2) ^ h * ((n : ℝ) ^ ((r : ℝ) / 2) * (ℓ : ℝ) ^ ((r : ℝ) / 2)))
          = 4 * C₁ * ((64 * (h : ℝ) ^ 2) ^ h * (1 / (64 * (h : ℝ) ^ 2) ^ h)) *
            ((n : ℝ) ^ (-(r : ℝ) / 4) * (n : ℝ) ^ ((r : ℝ) / 2)) *
            ((ℓ : ℝ) ^ (1 / 2 - (r : ℝ) / 4) * (ℓ : ℝ) ^ ((r : ℝ) / 2)) := by ring
        _ = _ := by rw [hcan, hn_comb, hℓ_comb]; ring
    have hmul := mul_le_mul hlam hpl (by positivity) (le_trans (by positivity) hlam)
    rw [hprod] at hmul; linarith
  have hsub :
      {p : (Fin n → ℝ) × SymTensor n r |
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ (spikedTensor lam p.1 p.2)) ≤ B} ⊆
      ({v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {G : SymTensor n r | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}) := by
    intro ⟨v, G⟩ hG
    simp only [Set.mem_ofPred_eq] at hG
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
      not_or, not_lt] at hnot
    rw [kikuchiMatrixEven_spiked] at hG
    have hlam_nn : 0 ≤ lam := le_trans (by positivity) hlam
    have hrev := matrixSpectralNorm_sub_ge (lam • kikuchiMatrixEven n r ℓ (plantedTensor v))
      (kikuchiMatrixEven n r ℓ G)
    rw [add_comm, matrixSpectralNorm_smul, abs_of_nonneg hlam_nn] at hrev
    linarith [hplanted_2B v hnot.1]
  have hprod1 : ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
      ({v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) =
      (Measure.pi (fun _ : Fin n ↦ π)).real
        {v : Fin n → ℝ | ∑ i : Fin n, (φ (v i)) ^ 2 < (n : ℝ) / 4} := by
    simp [measureReal_def, Measure.prod_prod]
  have hprod2 : ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
      (Set.univ ×ˢ {G : SymTensor n r | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}) =
      (gaussianTensorMeasure n r).real
        {G : SymTensor n r | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} := by
    simp [measureReal_def, Measure.prod_prod]
  calc ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
        {p | matrixSpectralNorm (kikuchiMatrixEven n r ℓ (spikedTensor lam p.1 p.2)) ≤ B}
      ≤ ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
          (({v | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)})) :=
        measureReal_mono hsub
    _ ≤ ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
          ({v | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} ×ˢ Set.univ) +
        ((Measure.pi (fun _ : Fin n ↦ π)).prod (gaussianTensorMeasure n r)).real
          (Set.univ ×ˢ {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}) :=
        measureReal_union_le _ _
    _ = (Measure.pi (fun _ : Fin n ↦ π)).real {v | ∑ i, (φ (v i)) ^ 2 < (n : ℝ) / 4} +
        (gaussianTensorMeasure n r).real {G | B < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}
          := by
        rw [hprod1, hprod2]
    _ ≤ ε / 2 + ε / 2 := add_le_add hcheb (hN₁ n hnN₁ ℓ hℓ_δ₁)
    _ = ε := by ring

end GeneralPriorDetection

end Papers.arxiv_2510_03061
