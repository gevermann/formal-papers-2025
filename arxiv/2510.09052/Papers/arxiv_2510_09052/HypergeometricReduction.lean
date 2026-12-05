module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, "On the Proof of the Genčev-Rucki
   Conjecture for Multiple Apéry-Like Series", arXiv:2510.09052 (v1),
   https://arxiv.org/abs/2510.09052. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hypergeometric Reduction and Bilateral Partial-Fraction Expansion

This module formalizes the Pochhammer reflection identity, finite partial-fraction decomposition,
and bilateral hypergeometric reduction of ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$ from Section 4 of
Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"*
(`arXiv:2510.09052v1`).

## Main declarations

* `Papers.arxiv_2510_09052.ascPochhammer_two_mul_add_three`,
  `Papers.arxiv_2510_09052.inv_ascPochhammer_mul_ascPochhammer_eq_sum`: Pochhammer reflection and
  finite partial-fraction identities.
* `Papers.arxiv_2510_09052.prop41Term`, `Papers.arxiv_2510_09052.prop41Term_def`,
  `Papers.arxiv_2510_09052.summable_generalizedCoeff_prop41`,
  `Papers.arxiv_2510_09052.proposition_4_1_paired`,
  `Papers.arxiv_2510_09052.summable_prop41Term`,
  `Papers.arxiv_2510_09052.proposition_4_1_bilateral`,
  `Papers.arxiv_2510_09052.proposition_4_1_bilateral_of_lt`: bilateral hypergeometric reduction
  of ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$ (repaired with $a + b < 3$ in symmetric pairs, and
  unconditionally over $\mathbb{Z}$ for $a + b < 5/2$ or $a = 0$ or $b = 0$).

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 4:
- Proposition 4.1:
  `proposition_4_1_paired`, `proposition_4_1_bilateral`, `proposition_4_1_bilateral_of_lt`

## Formalization Notes

* In Section 4, Proposition 4.1, the source preprint
  states the convergence condition $a + b \notin \{3, 4, 5, \ldots\}$ instead of $a + b < 3$.
  For real $a + b > 3$, the series ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$ diverges because its
  $n$-th term grows like $n^{a + b - 3}$; moreover, the bilateral series converges unconditionally
  for $a + b < 5/2$ (or $a = 0$ or $b = 0$) and conditionally in symmetric pairs $\pm k$ for
  $5/2 \le a + b < 3$. Both the paired form (`proposition_4_1_paired`, valid for all $a + b < 3$)
  and the unconditional bilateral form (`proposition_4_1_bilateral`,
  `proposition_4_1_bilateral_of_lt`) are proved here; a compiling divergence witness is recorded
  in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Finset Polynomial
open scoped BigOperators Nat Topology

/-! ### 1. Finite Partial-Fraction Expansion & Pochhammer Reflection -/

private lemma ascPochhammer_two_mul_add_three_ring {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R (2 * n + 3)).eval (x - 1 - n) =
      (-1 : R) ^ n * x * (x ^ 2 - 1) *
        (ascPochhammer R n).eval (2 - x) * (ascPochhammer R n).eval (2 + x) := by
  have h1 : 2 * n + 3 = n + (3 + n) := by omega
  have h2 : (x - 1 - (n : R)) + (n : R) = x - 1 := by ring
  have h3 : (x - 1) + ((3 : ℕ) : R) = 2 + x := by push_cast; ring
  have h4 : (1 : R) - (2 - x) - (n : R) = x - 1 - (n : R) := by ring
  have h3eval : (ascPochhammer R 3).eval (x - 1) = x * (x ^ 2 - 1) := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]
    ring
  rw [h1, Hypergeometric.ascPochhammer_eval_add, h2, Hypergeometric.ascPochhammer_eval_add 3 n,
    h3, h3eval, ← h4, Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
  ring

/-- Pochhammer reflection identity
`(x - 1 - n)_{2n+3} = (-1)^n x (x^2 - 1) (2 - x)_n (2 + x)_n`. -/
theorem ascPochhammer_two_mul_add_three (n : ℕ) (x : ℂ) :
    (ascPochhammer ℂ (2 * n + 3)).eval (x - 1 - n) =
      (-1 : ℂ) ^ n * x * (x ^ 2 - 1) *
        (ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x) :=
  ascPochhammer_two_mul_add_three_ring n x

private lemma ascPochhammer_eval_eq_prod_Icc {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R (2 * n + 3)).eval (x - 1 - n) =
      ∏ k ∈ Finset.Icc (-1 - (n : ℤ)) (n + 1), (x + (k : R)) := by
  have hrange : (ascPochhammer R (2 * n + 3)).eval (x - 1 - n) =
      ∏ i ∈ range (2 * n + 3), (x - 1 - (n : R) + (i : R)) := by
    induction 2 * n + 3 with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]
  rw [hrange]
  refine Finset.prod_bij (fun i _ ↦ (-1 - (n : ℤ)) + (i : ℤ))
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun i₁ _ i₂ _ h ↦ by omega)
    (fun k hk ↦ ⟨Int.natAbs (k + n + 1), Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hk; omega), by
      have := Finset.mem_Icc.mp hk; omega⟩)
    (fun i _ ↦ ?_)
  push_cast
  ring

private lemma prod_erase_Icc_int (n : ℕ) {m : ℤ}
    (hm : m ∈ Finset.Icc (-1 - (n : ℤ)) (n + 1)) :
    (∏ j ∈ (Finset.Icc (-1 - (n : ℤ)) (n + 1)).erase m, ((j : ℂ) - (m : ℂ))) =
      (-1 : ℂ) ^ (Int.natAbs (n + 1 + m)) *
        ((Int.natAbs (n + 1 + m)).factorial : ℂ) *
        ((Int.natAbs (n + 1 - m)).factorial : ℂ) := by
  have hm_bounds := Finset.mem_Icc.mp hm
  have herase : (Finset.Icc (-1 - (n : ℤ)) (n + 1)).erase m =
      Finset.Ico (-1 - (n : ℤ)) m ∪ Finset.Ioc m (n + 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Ico (-1 - (n : ℤ)) m) (Finset.Ioc m (n + 1)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := Finset.mem_Ico.mp hj1
      have := Finset.mem_Ioc.mp hj2
      omega
  rw [herase, Finset.prod_union hdisj]
  have hleft : (∏ j ∈ Finset.Ico (-1 - (n : ℤ)) m, ((j : ℂ) - (m : ℂ))) =
      (-1 : ℂ) ^ (Int.natAbs (n + 1 + m)) * ((Int.natAbs (n + 1 + m)).factorial : ℂ) := by
    have hprod_neg : (-1 : ℂ) ^ (Int.natAbs (n + 1 + m)) *
        ((Int.natAbs (n + 1 + m)).factorial : ℂ) =
        ∏ i ∈ range (Int.natAbs (n + 1 + m)), -(((i + 1 : ℕ) : ℂ)) := by
      induction Int.natAbs (n + 1 + m) with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, ← ih, pow_succ, Nat.factorial_succ]
        push_cast
        ring
    rw [hprod_neg]
    symm
    refine Finset.prod_bij (fun i _ ↦ m - 1 - (i : ℤ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨by
        have := Finset.mem_range.mp hi; omega, by omega⟩)
      (fun i₁ _ i₂ _ h ↦ by omega)
      (fun j hj ↦ ⟨Int.natAbs (m - 1 - j), Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hj; omega), by
        have := Finset.mem_Ico.mp hj; omega⟩)
      (fun i _ ↦ by push_cast; ring)
  have hright : (∏ j ∈ Finset.Ioc m (n + 1), ((j : ℂ) - (m : ℂ))) =
      ((Int.natAbs (n + 1 - m)).factorial : ℂ) := by
    have hprod_pos : ((Int.natAbs (n + 1 - m)).factorial : ℂ) =
        ∏ i ∈ range (Int.natAbs (n + 1 - m)), (((i + 1 : ℕ) : ℂ)) := by
      induction Int.natAbs (n + 1 - m) with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, ← ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hprod_pos]
    symm
    refine Finset.prod_bij (fun i _ ↦ m + 1 + (i : ℤ))
      (fun i hi ↦ Finset.mem_Ioc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hi; omega⟩)
      (fun i₁ _ i₂ _ h ↦ by omega)
      (fun j hj ↦ ⟨Int.natAbs (j - m - 1), Finset.mem_range.mpr (by
        have := Finset.mem_Ioc.mp hj; omega), by
        have := Finset.mem_Ioc.mp hj; omega⟩)
      (fun i _ ↦ by push_cast; ring)
  rw [hleft, hright]

private lemma neg_one_zpow_add_natCast {a : ℤ} {b : ℕ} :
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = (-1 : ℂ) ^ (a + b) := by
  rw [← zpow_natCast (-1 : ℂ) b, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_eval_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- Finite partial-fraction decomposition for `1 / ((2 - x)_n (2 + x)_n)` when
`x ∈ ℂ \ (ℤ \ {0})`. -/
theorem inv_ascPochhammer_mul_ascPochhammer_eq_sum (n : ℕ) {x : ℂ}
    (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    1 / ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)) =
      (x ^ 2 - 1) * ∑ k ∈ (Finset.Icc (-1 - (n : ℤ)) (n + 1)).filter (· ≠ 0),
        ((-1 : ℂ) ^ k * (k : ℂ)) /
          (((Int.natAbs (n + 1 + k)).factorial : ℂ) *
            ((Int.natAbs (n + 1 - k)).factorial : ℂ) * (x + k)) := by
  set S : Finset ℤ := Finset.Icc (-1 - (n : ℤ)) (n + 1)
  set S₀ : Finset ℤ := S.filter (· ≠ 0)
  let c : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ ((n : ℤ) + k) * (k : ℂ) /
    (((Int.natAbs (n + 1 + k)).factorial : ℂ) * ((Int.natAbs (n + 1 - k)).factorial : ℂ))
  let P₁ : ℂ[X] := Polynomial.X
  let P₂ : ℂ[X] := ∑ k ∈ S₀,
    Polynomial.C (c k) * ∏ j ∈ S.erase k, (Polynomial.X + Polynomial.C (j : ℂ))
  have hS_card : S.card = 2 * n + 3 := by
    have h1 : (n + 1 : ℤ) + 1 - (-1 - (n : ℤ)) = ((2 * n + 3 : ℕ) : ℤ) := by omega
    rw [Int.card_Icc, h1, Int.toNat_natCast]
  have h0_mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdeg₁ : P₁.natDegree ≤ 2 * n + 2 := by
    simp [P₁]
  have hdeg₂ : P₂.natDegree ≤ 2 * n + 2 := by
    refine natDegree_sum_le_of_forall_le S₀ _ (fun k hk ↦ ?_)
    have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    have h1 : ∀ j ∈ S.erase k, (Polynomial.X + Polynomial.C (j : ℂ)).natDegree ≤ 1 := fun j _ ↦
      (natDegree_add_le _ _).trans
        (max_le natDegree_X_le ((natDegree_C (j : ℂ)).le.trans (by omega)))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hkS, hS_card]
    omega
  have heval : ∀ z ∈ S.image (fun m : ℤ ↦ -(m : ℂ)), P₁.eval z = P₂.eval z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    dsimp only [P₁, P₂]
    rw [eval_X, poly_eval_sum]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Int.cast_zero, neg_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
      rw [eval_mul, eval_C, poly_eval_prod]
      have h0_prod : (∏ j ∈ S.erase k, (Polynomial.X + Polynomial.C (j : ℂ)).eval 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0.symm, h0_mem⟩) (by simp)
      rw [h0_prod, mul_zero]
    · have hmS₀ : m ∈ S₀ := Finset.mem_filter.mpr ⟨hm, hm0⟩
      rw [Finset.sum_eq_single m]
      · rw [eval_mul, eval_C, poly_eval_prod]
        have hprod_eq : (∏ j ∈ S.erase m, (Polynomial.X + Polynomial.C (j : ℂ)).eval (-(m : ℂ))) =
            ∏ j ∈ S.erase m, ((j : ℂ) - (m : ℂ)) :=
          Finset.prod_congr rfl fun j _ ↦ by
            simp only [eval_add, eval_X, eval_C]
            ring
        rw [hprod_eq, prod_erase_Icc_int n hm]
        have hm_le : (0 : ℤ) ≤ n + 1 + m := by
          have := (Finset.mem_Icc.mp hm).1; omega
        have hfac1 : ((Int.natAbs (n + 1 + m)).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac2 : ((Int.natAbs (n + 1 - m)).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hsign : (-1 : ℂ) ^ ((n : ℤ) + m) * (-1 : ℂ) ^ Int.natAbs (n + 1 + m) = -1 := by
          rw [neg_one_zpow_add_natCast, Int.natAbs_of_nonneg hm_le]
          have hexp : (n : ℤ) + m + (n + 1 + m) = 2 * ((n : ℤ) + m) + 1 := by omega
          rw [hexp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
            show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
        dsimp only [c]
        field_simp [hfac1, hfac2]
        exact hsign.symm
      · intro k hk hkm
        rw [eval_mul, eval_C, poly_eval_prod]
        have hmem : m ∈ S.erase k := Finset.mem_erase.mpr ⟨hkm.symm, hm⟩
        have hm_prod :
            (∏ j ∈ S.erase k, (Polynomial.X + Polynomial.C (j : ℂ)).eval (-(m : ℂ))) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        rw [hm_prod, mul_zero]
      · intro hnot; exact (hnot hmS₀).elim
  have hpoly_eq : P₁ = P₂ := by
    by_contra hne
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    let Z : Finset ℂ := S.image (fun m : ℤ ↦ -(m : ℂ))
    have hZ_sub : Z.val ⊆ (P₁ - P₂).roots := by
      intro z hz
      rw [Finset.mem_val] at hz
      rw [mem_roots hsub_ne, IsRoot, eval_sub, sub_eq_zero]
      exact heval z hz
    have hcard_le : Z.card ≤ (P₁ - P₂).natDegree :=
      Polynomial.card_le_degree_of_subset_roots hZ_sub
    have hdeg_sub : (P₁ - P₂).natDegree ≤ 2 * n + 2 :=
      (natDegree_sub_le P₁ P₂).trans (max_le hdeg₁ hdeg₂)
    have hZ_card : Z.card = 2 * n + 3 := by
      rw [Finset.card_image_of_injective S (fun m₁ m₂ h ↦ by exact_mod_cast neg_inj.mp h),
        hS_card]
    omega
  have hX_pull : P₂ = Polynomial.X * ∑ k ∈ S₀,
      Polynomial.C (c k) * ∏ j ∈ S₀.erase k, (Polynomial.X + Polynomial.C (j : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    have h0k : (0 : ℤ) ∈ S.erase k := Finset.mem_erase.mpr ⟨hk0.symm, h0_mem⟩
    have her : (S.erase k).erase 0 = S₀.erase k := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, S₀]
      tauto
    have hprod_pull : (∏ j ∈ S.erase k, (Polynomial.X + Polynomial.C (j : ℂ))) =
        Polynomial.X * ∏ j ∈ S₀.erase k, (Polynomial.X + Polynomial.C (j : ℂ)) := by
      rw [← Finset.mul_prod_erase (S.erase k) (fun j ↦ Polynomial.X + Polynomial.C (j : ℂ)) h0k,
        Int.cast_zero, map_zero, add_zero, her]
    rw [hprod_pull]
    ring
  have hpoly_one : (1 : ℂ[X]) = ∑ k ∈ S₀,
      Polynomial.C (c k) * ∏ j ∈ S₀.erase k, (Polynomial.X + Polynomial.C (j : ℂ)) := by
    refine mul_left_cancel₀ Polynomial.X_ne_zero ?_
    rw [mul_one, ← hX_pull]
    exact hpoly_eq
  have hprod_S₀ : (∏ j ∈ S₀, (Polynomial.X + Polynomial.C (j : ℂ))) =
      (-1 : ℂ[X]) ^ n * (Polynomial.X ^ 2 - 1) *
        (ascPochhammer ℂ[X] n).eval (2 - Polynomial.X) *
        (ascPochhammer ℂ[X] n).eval (2 + Polynomial.X) := by
    refine mul_left_cancel₀ Polynomial.X_ne_zero ?_
    have her : S.erase 0 = S₀ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, S₀]
      tauto
    have h1 : Polynomial.X * (∏ j ∈ S₀, (Polynomial.X + Polynomial.C (j : ℂ))) =
        ∏ j ∈ S, (Polynomial.X + Polynomial.C (j : ℂ)) := by
      conv_rhs =>
        rw [← Finset.mul_prod_erase S (fun j ↦ Polynomial.X + Polynomial.C (j : ℂ)) h0_mem]
      simp [her]
    have h2 : (∏ j ∈ S, (Polynomial.X + Polynomial.C (j : ℂ))) =
        ∏ j ∈ S, (Polynomial.X + (j : ℂ[X])) :=
      Finset.prod_congr rfl fun j _ ↦ by simp
    rw [h1, h2, ← ascPochhammer_eval_eq_prod_Icc, ascPochhammer_two_mul_add_three_ring]
    ring
  have heval_one := congrArg (Polynomial.eval x) hpoly_one
  have heval_prod := congrArg (Polynomial.eval x) hprod_S₀
  rw [eval_one, poly_eval_sum] at heval_one
  simp_rw [eval_mul, eval_C, poly_eval_prod, eval_add, eval_X, eval_C] at heval_one
  rw [poly_eval_prod] at heval_prod
  simp_rw [eval_add, eval_X, eval_C] at heval_prod
  rw [eval_mul, eval_mul, eval_mul, eval_pow, eval_neg, eval_one, eval_sub, eval_pow, eval_X,
    eval_one] at heval_prod
  have hasc_eval : ∀ (m : ℕ) (p : ℂ[X]),
      ((ascPochhammer ℂ[X] m).eval p).eval x = (ascPochhammer ℂ m).eval (p.eval x) := by
    intro m p
    induction m with
    | zero => simp
    | succ r ih => simp [ascPochhammer_succ_eval, ih]
  have hasc1 : ((ascPochhammer ℂ[X] n).eval (2 - Polynomial.X)).eval x =
      (ascPochhammer ℂ n).eval (2 - x) := by
    rw [hasc_eval, eval_sub, eval_ofNat, eval_X]
  have hasc2 : ((ascPochhammer ℂ[X] n).eval (2 + Polynomial.X)).eval x =
      (ascPochhammer ℂ n).eval (2 + x) := by
    rw [hasc_eval, eval_add, eval_ofNat, eval_X]
  rw [hasc1, hasc2] at heval_prod
  have h2mx_ne : (ascPochhammer ℂ n).eval (2 - x) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hx ((j : ℤ) + 2) (by omega) (by push_cast; linear_combination -hj)
  have h2px_ne : (ascPochhammer ℂ n).eval (2 + x) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hx (-((j : ℤ) + 2)) (by omega) (by push_cast; linear_combination hj)
  have hxk_ne : ∀ k ∈ S₀, x + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    exact fun h0 ↦ hx (-k) (neg_ne_zero.mpr hk0) (by push_cast; linear_combination h0)
  have hterm : ∀ k ∈ S₀,
      c k * (∏ j ∈ S₀.erase k, (x + (j : ℂ))) =
        (ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x) *
          ((x ^ 2 - 1) * (((-1 : ℂ) ^ k * (k : ℂ)) /
            (((Int.natAbs (n + 1 + k)).factorial : ℂ) *
              ((Int.natAbs (n + 1 - k)).factorial : ℂ) * (x + k)))) := by
    intro k hk
    have hmul : (x + (k : ℂ)) * (∏ j ∈ S₀.erase k, (x + (j : ℂ))) =
        (-1 : ℂ) ^ n * (x ^ 2 - 1) * (ascPochhammer ℂ n).eval (2 - x) *
          (ascPochhammer ℂ n).eval (2 + x) := by
      rw [Finset.mul_prod_erase S₀ (fun j ↦ x + (j : ℂ)) hk, heval_prod]
    have hprod_k : (∏ j ∈ S₀.erase k, (x + (j : ℂ))) =
        (-1 : ℂ) ^ n * (x ^ 2 - 1) * (ascPochhammer ℂ n).eval (2 - x) *
          (ascPochhammer ℂ n).eval (2 + x) / (x + (k : ℂ)) :=
      (eq_div_iff (hxk_ne k hk)).mpr (by rw [mul_comm]; exact hmul)
    rw [hprod_k]
    have hfac1 : ((Int.natAbs (n + 1 + k)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((Int.natAbs (n + 1 - k)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℂ) ^ ((n : ℤ) + k) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ k := by
      rw [add_comm (n : ℤ) k, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_assoc,
        ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, mul_one]
    dsimp only [c]
    field_simp [hfac1, hfac2, hxk_ne k hk]
    rw [← hsign]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum] at heval_one
  field_simp [h2mx_ne, h2px_ne]
  rw [mul_assoc, ← heval_one]

/-! ### 2. Bilateral Hypergeometric Reduction (Proposition 4.1) -/

/-- The `k`-th bilateral term in Proposition 4.1 for ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$. -/
noncomputable def prop41Term (x : ℂ) (a b : ℝ) (k : ℤ) : ℂ :=
  ((-1 : ℂ) ^ k / (x + k)) *
    (((Polynomial.eval a (ascPochhammer ℝ (Int.natAbs k - 1)) : ℝ) : ℂ) *
      ((Polynomial.eval b (ascPochhammer ℝ (Int.natAbs k - 1)) : ℝ) : ℂ) *
      (Int.sign k : ℂ) * (Int.natAbs k : ℂ) *
      (Complex.Gamma (3 - a - b : ℂ))) /
    (Complex.Gamma (2 + Int.natAbs k - a : ℂ) * Complex.Gamma (2 + Int.natAbs k - b : ℂ))

/-- Definitional expansion of `prop41Term`. -/
theorem prop41Term_def (x : ℂ) (a b : ℝ) (k : ℤ) :
    prop41Term x a b k =
      ((-1 : ℂ) ^ k / (x + k)) *
        (((Polynomial.eval a (ascPochhammer ℝ (Int.natAbs k - 1)) : ℝ) : ℂ) *
          ((Polynomial.eval b (ascPochhammer ℝ (Int.natAbs k - 1)) : ℝ) : ℂ) *
          (Int.sign k : ℂ) * (Int.natAbs k : ℂ) *
          (Complex.Gamma (3 - a - b : ℂ))) /
        (Complex.Gamma (2 + Int.natAbs k - a : ℂ) * Complex.Gamma (2 + Int.natAbs k - b : ℂ)) := rfl

private lemma ascPochhammer_eval_three (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 : ℂ) = ((n + 2)! : ℂ) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 2)]
    push_cast
    ring

private lemma prod_one_sub_ge_one_sub_sum {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (m : ℕ) : 1 - ∑ i ∈ range m, f i ≤ ∏ i ∈ range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ range k, f i := sum_nonneg fun i _ ↦ hf0 i
    have ht0 : 0 ≤ f k := hf0 k
    have ht1 : 0 ≤ 1 - f k := sub_nonneg.mpr (hf1 k)
    have hmul : (1 - ∑ i ∈ range k, f i) * (1 - f k) ≤
        (∏ i ∈ range k, (1 - f i)) * (1 - f k) := mul_le_mul_of_nonneg_right ih ht1
    nlinarith

private lemma exists_pos_mul_factorial_sq_le_norm_ascPochhammer {x : ℂ}
    (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * ((n + 1)! : ℝ) ^ 2 ≤
        ‖(ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)‖ := by
  let u : ℕ → ℝ := fun j ↦ ‖x‖ ^ 2 / ((j + 2 : ℕ) : ℝ) ^ 2
  have hu_sum : Summable u := by
    have h := ((summable_nat_add_iff 2).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (‖x‖ ^ 2)
    refine h.congr fun j ↦ ?_
    simp [u, div_eq_mul_inv]
  have htend : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, u (j + N)) atTop (𝓝 0) := by
    have hsplit : ∀ N : ℕ, (∑' j : ℕ, u (j + N)) =
        (∑' j : ℕ, u j) - ∑ j ∈ range N, u j := fun N ↦ by
      rw [← hu_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    simp_rw [hsplit]
    have h0 : Tendsto (fun N : ℕ ↦ (∑' j : ℕ, u j) - ∑ j ∈ range N, u j) atTop
        (𝓝 ((∑' j : ℕ, u j) - ∑' j : ℕ, u j)) :=
      tendsto_const_nhds.sub hu_sum.hasSum.tendsto_sum_nat
    rwa [sub_self] at h0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 (1 / 2) (by norm_num))
  have hN₀_le : (∑' j : ℕ, u (j + N₀)) ≤ 1 / 2 := (hN₀ N₀ le_rfl).le
  have hu_tail_le : ∀ j : ℕ, u (j + N₀) ≤ 1 := fun j ↦ by
    have h1 : u (j + N₀) ≤ ∑' m : ℕ, u (m + N₀) :=
      ((summable_nat_add_iff N₀).mpr hu_sum).le_tsum j fun m _ ↦ by positivity
    linarith
  have hfac_ne : ∀ j : ℕ, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2) ≠ 0 := fun j h0 ↦ by
    have hj2 : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : x ^ 2 = ((j + 2 : ℕ) : ℂ) ^ 2 := by
      rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hj2), one_mul] at h0
      exact h0.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hx (j + 2) (by omega) (by rw [h]; push_cast; ring)
    · exact hx (-((j : ℤ) + 2)) (by omega) (by rw [h]; push_cast; ring)
  have hprod_eq : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x) =
        (((n + 1)! : ℂ) ^ 2) *
          ∏ j ∈ range n, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, prod_range_succ,
        Nat.factorial_succ (m + 1)]
      calc
        (ascPochhammer ℂ m).eval (2 - x) * (2 - x + m) *
            ((ascPochhammer ℂ m).eval (2 + x) * (2 + x + m)) =
          ((ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)) *
            ((2 - x + m) * (2 + x + m)) := by ring
        _ = (((m + 1)! : ℂ) ^ 2 * ∏ j ∈ range m, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2)) *
            ((2 - x + m) * (2 + x + m)) := by rw [ih]
        _ = (((m + 1 + 1) * (m + 1)! : ℕ) : ℂ) ^ 2 *
            ((∏ j ∈ range m, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2)) *
              (1 - x ^ 2 / ((m + 2 : ℕ) : ℂ) ^ 2)) := by
          push_cast
          field_simp [hm2]
          ring
  let g : ℕ → ℝ := fun m ↦ ∏ j ∈ range m, ‖1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2‖
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦
    Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hfac_ne j)
  let c₁ : ℝ := (range (N₀ + 1)).inf' nonempty_range_add_one g
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff nonempty_range_add_one).mpr fun m _ ↦ hg_pos m
  refine ⟨min c₁ (g N₀ / 2), lt_min hc₁_pos (half_pos (hg_pos N₀)), fun n ↦ ?_⟩
  rw [hprod_eq n, norm_mul, norm_pow, Complex.norm_natCast, norm_prod,
    mul_comm (((n + 1)! : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  change min c₁ (g N₀ / 2) ≤ g n
  rcases le_or_gt n N₀ with hn | hn
  · exact (min_le_left _ _).trans
      (Finset.inf'_le g (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · refine (min_le_right _ _).trans ?_
    have hsplit : g n = g N₀ *
        ∏ j ∈ range (n - N₀), ‖1 - x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ := by
      dsimp only [g]
      rw [← Finset.prod_range_mul_prod_Ico _ hn.le, Finset.prod_Ico_eq_prod_range]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Nat.add_comm N₀ j, Nat.add_assoc]
    have htail_ge : 1 / 2 ≤ ∏ j ∈ range (n - N₀), ‖1 - x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ := by
      have h1 : ∏ j ∈ range (n - N₀), (1 - u (j + N₀)) ≤
          ∏ j ∈ range (n - N₀), ‖1 - x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ := by
        have h_nonneg : ∀ j : ℕ, 0 ≤ 1 - u (j + N₀) :=
          fun j ↦ sub_nonneg.mpr (hu_tail_le j)
        have h_le : ∀ j : ℕ,
            1 - u (j + N₀) ≤ ‖1 - x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ := fun j ↦ by
          have htri := norm_sub_norm_le (1 : ℂ) (x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2)
          have hu_eq : ‖x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ = u (j + N₀) := by
            rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
          rw [norm_one, hu_eq] at htri
          exact htri
        induction (n - N₀) with
        | zero => simp
        | succ m ih =>
          rw [prod_range_succ, prod_range_succ]
          exact mul_le_mul ih (h_le m) (h_nonneg m)
            (Finset.prod_nonneg fun j _ ↦ norm_nonneg _)
      have h2 : 1 - ∑ j ∈ range (n - N₀), u (j + N₀) ≤
          ∏ j ∈ range (n - N₀), (1 - u (j + N₀)) :=
        prod_one_sub_ge_one_sub_sum (fun j ↦ by positivity) hu_tail_le (n - N₀)
      have h3 : ∑ j ∈ range (n - N₀), u (j + N₀) ≤ 1 / 2 :=
        (((summable_nat_add_iff N₀).mpr hu_sum).sum_le_tsum (range (n - N₀))
          fun j _ ↦ by positivity).trans hN₀_le
      linarith
    rw [hsplit]
    nlinarith [hg_pos N₀]

/-- Summability of the ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$ hypergeometric terms when
`x ∈ ℂ \ (ℤ \ {0})` and `a + b < 3`. -/
theorem summable_generalizedCoeff_prop41 {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {a b : ℝ} (hab : a + b < 3) :
    Summable (Hypergeometric.generalizedCoeff ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_factorial_sq_le_norm_ascPochhammer hx
  have hc3 : ∀ n : ℕ, (3 : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at this
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcab3 : 0 < ((3 : ℂ) - (a : ℂ) - (b : ℂ)).re := by
    simp only [sub_re, ofReal_re]
    norm_num
    linarith
  have hhg := (summable_norm_ordinaryHypergeometricCoefficient
    (a := (a : ℂ)) (b := (b : ℂ)) (c := 3) hc3 hcab3).mul_left c⁻¹
  refine Summable.of_norm (hhg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_three, norm_div, norm_mul,
    norm_inv, Complex.norm_natCast, Complex.norm_ofNat]
  have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_fac : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
  have hden_pos : 0 < ‖(ascPochhammer ℂ n).eval (2 - x)‖ * ‖(ascPochhammer ℂ n).eval (2 + x)‖ := by
    rw [← norm_mul]
    exact lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_ne_zero hn1_fac)) (hc_le n)
  have hfac_rel : (((n + 2)! : ℝ) / 2) * (n ! : ℝ) ≤ ((n + 1)! : ℝ) ^ 2 := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    have h12 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    nlinarith [sq_nonneg (n ! : ℝ)]
  have hlow : c * ((((n + 2)! : ℝ) / 2) * (n ! : ℝ)) ≤
      ‖(ascPochhammer ℂ n).eval (2 - x)‖ * ‖(ascPochhammer ℂ n).eval (2 + x)‖ := by
    rw [← norm_mul]
    exact (mul_le_mul_of_nonneg_left hfac_rel hc_pos.le).trans (hc_le n)
  have hlow_pos : 0 < c * ((((n + 2)! : ℝ) / 2) * (n ! : ℝ)) := by positivity
  calc
    (n ! : ℝ) * ‖(ascPochhammer ℂ n).eval ↑a‖ * ‖(ascPochhammer ℂ n).eval ↑b‖ /
        ((n ! : ℝ) * (‖(ascPochhammer ℂ n).eval (2 - x)‖ * ‖(ascPochhammer ℂ n).eval (2 + x)‖))
      ≤ (n ! : ℝ) * ‖(ascPochhammer ℂ n).eval ↑a‖ * ‖(ascPochhammer ℂ n).eval ↑b‖ /
          ((n ! : ℝ) * (c * ((((n + 2)! : ℝ) / 2) * (n ! : ℝ)))) := by
        gcongr
    _ = c⁻¹ * ((n ! : ℝ)⁻¹ * ‖(ascPochhammer ℂ n).eval ↑a‖ * ‖(ascPochhammer ℂ n).eval ↑b‖ *
          ((((n + 2)! : ℝ) / 2))⁻¹) := by
        field_simp [hc_pos.ne', hn_fac]

private lemma prop41Term_add_neg (x : ℂ) (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    prop41Term x a b k + prop41Term x a b (-k) =
      (-1 : ℂ) ^ k * (((Polynomial.eval a (ascPochhammer ℝ (k - 1)) : ℝ) : ℂ) *
        ((Polynomial.eval b (ascPochhammer ℝ (k - 1)) : ℝ) : ℂ) * (k : ℂ) *
        Complex.Gamma (3 - a - b : ℂ) /
        (Complex.Gamma (2 + k - a : ℂ) * Complex.Gamma (2 + k - b : ℂ))) *
        (1 / (x + k) - 1 / (x - k)) := by
  have hk_pos : (0 : ℤ) < k := by omega
  have hneg_lt : -(k : ℤ) < 0 := by omega
  have habs1 : Int.natAbs (k : ℤ) = k := Int.natAbs_natCast k
  have habs2 : Int.natAbs (-(k : ℤ)) = k := by simp
  have hsgn1 : Int.sign (k : ℤ) = 1 := Int.sign_eq_one_of_pos hk_pos
  have hsgn2 : Int.sign (-(k : ℤ)) = -1 := Int.sign_eq_neg_one_of_neg hneg_lt
  have hzpow1 : (-1 : ℂ) ^ (k : ℤ) = (-1 : ℂ) ^ k := zpow_natCast (-1 : ℂ) k
  have hzpow2 : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  simp only [prop41Term, habs1, habs2, hsgn1, hsgn2, hzpow1, hzpow2]
  push_cast
  ring

private lemma factorial_mul_ascPochhammer_add (j m : ℕ) :
    ((2 * j + 2)! : ℂ) * (ascPochhammer ℂ m).eval ((2 * j + 3 : ℕ) : ℂ) =
      ((m + 2 * j + 2)! : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih,
      show k + 1 + 2 * j + 2 = (k + 2 * j + 2) + 1 by omega, Nat.factorial_succ (k + 2 * j + 2)]
    push_cast
    ring

private lemma complex_ascPochhammer_eval_ofReal (m : ℕ) (r : ℝ) :
    (ascPochhammer ℂ m).eval (r : ℂ) = ((Polynomial.eval r (ascPochhammer ℝ m) : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma hasSum_prop41_col {a b : ℝ} (hab : a + b < 3) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ ((Polynomial.eval a (ascPochhammer ℝ (m + k - 1)) : ℝ) : ℂ) *
        ((Polynomial.eval b (ascPochhammer ℝ (m + k - 1)) : ℝ) : ℂ) /
        (((m + 2 * k : ℕ) ! : ℂ) * (m ! : ℂ)))
      (((Polynomial.eval a (ascPochhammer ℝ (k - 1)) : ℝ) : ℂ) *
        ((Polynomial.eval b (ascPochhammer ℝ (k - 1)) : ℝ) : ℂ) *
        Complex.Gamma (3 - a - b : ℂ) /
        (Complex.Gamma (2 + k - a : ℂ) * Complex.Gamma (2 + k - b : ℂ))) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hc : ∀ n : ℕ, ((2 * j + 3 : ℕ) : ℂ) + n ≠ 0 := fun n h ↦ by
    have h1 : (((2 * j + 3 + n : ℕ) : ℂ)) = 0 := by exact_mod_cast h
    exact Nat.cast_ne_zero.mpr (by omega) h1
  have hcab : 0 < (((2 * j + 3 : ℕ) : ℂ) - ((a + j : ℝ) : ℂ) - ((b + j : ℝ) : ℂ)).re := by
    simp only [sub_re, natCast_re, ofReal_re]
    push_cast
    linarith
  have hgauss := (Complex.hasSum_ordinaryHypergeometricCoefficient
    (a := ((a + j : ℝ) : ℂ)) (b := ((b + j : ℝ) : ℂ)) (c := ((2 * j + 3 : ℕ) : ℂ))
    hc hcab).mul_left
    (((Polynomial.eval a (ascPochhammer ℝ j) : ℝ) : ℂ) *
      ((Polynomial.eval b (ascPochhammer ℝ j) : ℝ) : ℂ) / ((2 * j + 2)! : ℂ))
  have hG : Complex.Gamma ((2 * j + 3 : ℕ) : ℂ) = ((2 * j + 2)! : ℂ) := by
    rw [show ((2 * j + 3 : ℕ) : ℂ) = ((2 * j + 2 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hfac_ne : ((2 * j + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine hgauss.congr_fun (fun m ↦ ?_) |>.trans_eq ?_
  · simp only [ordinaryHypergeometricCoefficient]
    have ha_split : ((Polynomial.eval a (ascPochhammer ℝ j) : ℝ) : ℂ) *
        (ascPochhammer ℂ m).eval ((a + j : ℝ) : ℂ) =
        ((Polynomial.eval a (ascPochhammer ℝ (m + j)) : ℝ) : ℂ) := by
      rw [complex_ascPochhammer_eval_ofReal, ← ofReal_mul,
        ← Hypergeometric.ascPochhammer_eval_add j m a, Nat.add_comm j m]
    have hb_split : ((Polynomial.eval b (ascPochhammer ℝ j) : ℝ) : ℂ) *
        (ascPochhammer ℂ m).eval ((b + j : ℝ) : ℂ) =
        ((Polynomial.eval b (ascPochhammer ℝ (m + j)) : ℝ) : ℂ) := by
      rw [complex_ascPochhammer_eval_ofReal, ← ofReal_mul,
        ← Hypergeometric.ascPochhammer_eval_add j m b, Nat.add_comm j m]
    have hden : ((2 * j + 2)! : ℂ) *
        ((m ! : ℂ) * (ascPochhammer ℂ m).eval ((2 * j + 3 : ℕ) : ℂ)) =
        (((m + 2 * (j + 1) : ℕ)! : ℂ) * (m ! : ℂ)) := by
      rw [show m + 2 * (j + 1) = m + 2 * j + 2 by omega,
        ← factorial_mul_ascPochhammer_add j m]
      ring
    have hsub : m + (j + 1) - 1 = m + j := by omega
    rw [hsub]
    calc
      ((Polynomial.eval a (ascPochhammer ℝ (m + j)) : ℝ) : ℂ) *
          ((Polynomial.eval b (ascPochhammer ℝ (m + j)) : ℝ) : ℂ) /
          (((m + 2 * (j + 1) : ℕ)! : ℂ) * (m ! : ℂ))
        = (((Polynomial.eval a (ascPochhammer ℝ j) : ℝ) : ℂ) *
              (ascPochhammer ℂ m).eval ((a + j : ℝ) : ℂ)) *
            (((Polynomial.eval b (ascPochhammer ℝ j) : ℝ) : ℂ) *
              (ascPochhammer ℂ m).eval ((b + j : ℝ) : ℂ)) /
            (((2 * j + 2)! : ℂ) *
              ((m ! : ℂ) * (ascPochhammer ℂ m).eval ((2 * j + 3 : ℕ) : ℂ))) := by
          rw [ha_split, hb_split, hden]
      _ = ((Polynomial.eval a (ascPochhammer ℝ j) : ℝ) : ℂ) *
            ((Polynomial.eval b (ascPochhammer ℝ j) : ℝ) : ℂ) / ((2 * j + 2)! : ℂ) *
            ((m ! : ℂ)⁻¹ * (ascPochhammer ℂ m).eval ((a + j : ℝ) : ℂ) *
              (ascPochhammer ℂ m).eval ((b + j : ℝ) : ℂ) *
              ((ascPochhammer ℂ m).eval ((2 * j + 3 : ℕ) : ℂ))⁻¹) := by ring
  · rw [hG, Nat.add_sub_cancel]
    have e1 : ((2 * j + 3 : ℕ) : ℂ) - ((a + j : ℝ) : ℂ) - ((b + j : ℝ) : ℂ) =
        (3 - a - b : ℂ) := by push_cast; ring
    have e2 : ((2 * j + 3 : ℕ) : ℂ) - ((a + j : ℝ) : ℂ) =
        (2 + ((j + 1 : ℕ) : ℂ) - a : ℂ) := by push_cast; ring
    have e3 : ((2 * j + 3 : ℕ) : ℂ) - ((b + j : ℝ) : ℂ) =
        (2 + ((j + 1 : ℕ) : ℂ) - b : ℂ) := by push_cast; ring
    rw [e1, e2, e3]
    field_simp [hfac_ne]

private lemma icc_one_succ_right (r : ℕ) :
    Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma norm_sum_neg_one_pow_Icc_le (k : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ j‖ ≤ 1 := by
  have hex : ∀ m : ℕ, (∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ j = 0) ∨
      (∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ j = -1) := fun m ↦ by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more r ih _ =>
      rw [icc_one_succ_right (r + 1), Finset.sum_insert (by simp),
        icc_one_succ_right r, Finset.sum_insert (by simp), ← add_assoc]
      have h0 : (-1 : ℂ) ^ (r + 1 + 1) + (-1 : ℂ) ^ (r + 1) = 0 := by rw [pow_succ']; ring
      rw [h0, zero_add]
      exact ih
  rcases hex k with h | h <;> rw [h] <;> norm_num

private lemma abel_summation_by_parts (A : ℕ → ℂ) (hA0 : A 0 = 0) (b : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (A k - A (k - 1)) * (b k : ℂ) =
      A N * (b N : ℂ) + ∑ k ∈ Finset.Icc 1 (N - 1), A k * ((b k - b (k + 1) : ℝ) : ℂ) := by
  induction N with
  | zero => simp [hA0]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hA0]
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 :=
        ⟨m - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)).symm⟩
      rw [icc_one_succ_right (r + 1), Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      rw [icc_one_succ_right r, Finset.sum_insert (by simp)]
      push_cast
      ring

private lemma telescope_Icc_sub {C : ℝ} (b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    C * b N + ∑ k ∈ Finset.Icc 1 (N - 1), C * (b k - b (k + 1)) = C * b 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    rw [icc_one_succ_right r, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel] at ih
    linarith

private lemma exists_abel_bound_Icc {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N M : ℕ), N ≤ M →
      ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (k : ℂ) * (1 / (x + k) - 1 / (x - k)) /
        (((M + 1 + k : ℕ) ! : ℂ) * ((M + 1 - k : ℕ) ! : ℂ))‖ ≤
        C / (((M + 2 : ℕ) ! : ℝ) * ((M : ℕ) ! : ℝ)) := by
  let w : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (k : ℂ) * (1 / (x + k) - 1 / (x - k))
  let A : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, w j
  have hA0 : A 0 = 0 := by simp [A]
  have hx_sq_ne : ∀ j : ℕ, 1 ≤ j → x ^ 2 - (j : ℂ) ^ 2 ≠ 0 := fun j hj h0 ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
    · exact hx j (by omega) (by push_cast; exact h)
    · exact hx (-(j : ℤ)) (by omega) (by push_cast; exact h)
  have hw_eq : ∀ j : ℕ, 1 ≤ j →
      w j = 2 * (-1 : ℂ) ^ j - 2 * x ^ 2 * ((-1 : ℂ) ^ j / (x ^ 2 - (j : ℂ) ^ 2)) := by
    intro j hj
    have hxp : x + (j : ℂ) ≠ 0 :=
      fun h ↦ hx (-(j : ℤ)) (by omega) (by push_cast; linear_combination h)
    have hxm : x - (j : ℂ) ≠ 0 :=
      fun h ↦ hx j (by omega) (by push_cast; linear_combination h)
    dsimp only [w]
    field_simp [hxp, hxm, hx_sq_ne j hj]
    ring
  have hinv_sum : Summable (fun j : ℕ ↦ 1 / ‖x ^ 2 - (j : ℂ) ^ 2‖) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖x‖ + 1)
    have hK_pos : 0 < K := by
      exact_mod_cast (by linarith [norm_nonneg x] : (0 : ℝ) < K)
    have hp := ((summable_nat_add_iff K).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left 2
    rw [← summable_nat_add_iff K]
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have hjK : 2 * ‖x‖ + 1 < ((j + K : ℕ) : ℝ) :=
      hK.trans_le (by exact_mod_cast Nat.le_add_left K j)
    have hlow : ((j + K : ℕ) : ℝ) ^ 2 / 2 ≤ ‖x ^ 2 - ((j + K : ℕ) : ℂ) ^ 2‖ := by
      have htri := norm_sub_norm_le (((j + K : ℕ) : ℂ) ^ 2) (x ^ 2)
      rw [norm_sub_rev, norm_pow, Complex.norm_natCast, norm_pow] at htri
      nlinarith [norm_nonneg x]
    have hpos : (0 : ℝ) < ((j + K : ℕ) : ℝ) ^ 2 / 2 := by positivity
    calc
      1 / ‖x ^ 2 - ((j + K : ℕ) : ℂ) ^ 2‖
        ≤ 1 / (((j + K : ℕ) : ℝ) ^ 2 / 2) := one_div_le_one_div_of_le hpos hlow
      _ = 2 * (((j + K : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  let C : ℝ := 2 + 2 * ‖x‖ ^ 2 * ∑' j : ℕ, 1 / ‖x ^ 2 - (j : ℂ) ^ 2‖
  have hC0 : 0 ≤ C := by positivity
  have hA_bound : ∀ k : ℕ, ‖A k‖ ≤ C := fun k ↦ by
    have hsplit : A k = 2 * (∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ j) -
        2 * x ^ 2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ j / (x ^ 2 - (j : ℂ) ^ 2) := by
      dsimp only [A]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hw_eq j (Finset.mem_Icc.mp hj).1
    rw [hsplit]
    have h1 : ‖2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ j‖ ≤ 2 := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith [norm_sum_neg_one_pow_Icc_le k]
    have h2 : ‖2 * x ^ 2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ j / (x ^ 2 - (j : ℂ) ^ 2)‖ ≤
        2 * ‖x‖ ^ 2 * ∑' j : ℕ, 1 / ‖x ^ 2 - (j : ℂ) ^ 2‖ := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : ℕ, ‖(-1 : ℂ) ^ j / (x ^ 2 - (j : ℂ) ^ 2)‖ =
          1 / ‖x ^ 2 - (j : ℂ) ^ 2‖ := fun j ↦ by
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
      simp_rw [hterm]
      exact hinv_sum.sum_le_tsum (Finset.Icc 1 k) fun j _ ↦ by positivity
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  refine ⟨C, hC0, fun N M hNM ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let b : ℕ → ℝ := fun k ↦ 1 / (((M + 1 + k : ℕ) ! : ℝ) * ((M + 1 - k : ℕ) ! : ℝ))
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp only [b]; positivity
  have hb_anti : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ b k - b (k + 1) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hsub_eq : M + 1 - k = (M + 1 - (k + 1)) + 1 := by omega
    have hfac_eq : ((M + 1 + (k + 1) : ℕ) ! : ℝ) * ((M + 1 - (k + 1) : ℕ) ! : ℝ) =
        ((M + 1 + k : ℕ) ! : ℝ) * ((M + 1 - (k + 1) : ℕ) ! : ℝ) * (M + 2 + k : ℝ) := by
      rw [show M + 1 + (k + 1) = (M + 1 + k) + 1 by omega, Nat.factorial_succ (M + 1 + k)]
      push_cast
      ring
    have hfac_eq2 : ((M + 1 + k : ℕ) ! : ℝ) * ((M + 1 - k : ℕ) ! : ℝ) =
        ((M + 1 + k : ℕ) ! : ℝ) * ((M + 1 - (k + 1) : ℕ) ! : ℝ) * (M + 1 - k : ℝ) := by
      have hnat : ((M + 1 + k : ℕ) !) * ((M + 1 - k : ℕ) !) =
          ((M + 1 + k : ℕ) !) * ((M + 1 - (k + 1) : ℕ) !) * (M + 1 - k) := by
        rw [hsub_eq, Nat.factorial_succ (M + 1 - (k + 1))]
        ring
      have hreal : ((M + 1 + k : ℕ) ! : ℝ) * ((M + 1 - k : ℕ) ! : ℝ) =
          ((M + 1 + k : ℕ) ! : ℝ) * ((M + 1 - (k + 1) : ℕ) ! : ℝ) * ((M + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hreal, Nat.cast_sub (by omega : k ≤ M + 1)]
      push_cast
      ring
    dsimp only [b]
    rw [sub_nonneg]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hfac_eq, hfac_eq2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hsum_rew : (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (k : ℂ) * (1 / (x + k) - 1 / (x - k)) /
      (((M + 1 + k : ℕ) ! : ℂ) * ((M + 1 - k : ℕ) ! : ℂ))) =
      ∑ k ∈ Finset.Icc 1 N, (A k - A (k - 1)) * (b k : ℂ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdiff : A k - A (k - 1) = w k := by
      dsimp only [A]
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
      rw [Nat.add_sub_cancel, icc_one_succ_right r, Finset.sum_insert (by simp),
        add_sub_cancel_right]
    rw [hdiff]
    dsimp only [w, b]
    push_cast
    ring
  rw [hsum_rew, abel_summation_by_parts A hA0 b N]
  have hbound1 : ‖A N * (b N : ℂ)‖ ≤ C * b N := by
    rw [norm_mul, Complex.norm_of_nonneg (hb_nonneg N)]
    exact mul_le_mul_of_nonneg_right (hA_bound N) (hb_nonneg N)
  have hbound2 : ‖∑ k ∈ Finset.Icc 1 (N - 1), A k * ((b k - b (k + 1) : ℝ) : ℂ)‖ ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), C * (b k - b (k + 1)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, Complex.norm_of_nonneg (hb_anti k hk)]
    exact mul_le_mul_of_nonneg_right (hA_bound k) (hb_anti k hk)
  have htel := telescope_Icc_sub (C := C) b hN1
  have hb1 : C * b 1 = C / (((M + 2 : ℕ) ! : ℝ) * ((M : ℕ) ! : ℝ)) := by
    dsimp only [b]
    rw [show M + 1 + 1 = M + 2 by omega, Nat.add_sub_cancel]
    ring
  have hadd_le : ‖A N * (b N : ℂ) + ∑ k ∈ Finset.Icc 1 (N - 1), A k * ((b k - b (k + 1) : ℝ) : ℂ)‖ ≤
      C * b N + ∑ k ∈ Finset.Icc 1 (N - 1), C * (b k - b (k + 1)) :=
    (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
  rwa [htel, hb1] at hadd_le

private lemma sum_Icc_filter_ne_zero {n : ℕ} (f : ℤ → ℂ) :
    ∑ l ∈ (Finset.Icc (-1 - (n : ℤ)) (n + 1)).filter (· ≠ 0), f l =
      ∑ k ∈ Finset.Icc 1 (n + 1), (f k + f (-k)) := by
  let s₁ : Finset ℤ := (Finset.Icc 1 (n + 1)).image (Nat.cast : ℕ → ℤ)
  let s₂ : Finset ℤ := s₁.image Neg.neg
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨z, hz, hneg⟩
    rcases Finset.mem_image.mp hz with ⟨k₂, hk₂, rfl⟩
    have h1 := (Finset.mem_Icc.mp hk₁).1
    have h2 := (Finset.mem_Icc.mp hk₂).1
    omega
  have hunion : (Finset.Icc (-1 - (n : ℤ)) (n + 1)).filter (· ≠ 0) = s₁ ∪ s₂ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, s₁, s₂]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hl0⟩
      rcases lt_or_gt_of_ne hl0 with hneg | hpos
      · refine Or.inr ⟨-l, ⟨Int.natAbs l, ⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · refine Or.inl ⟨Int.natAbs l, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hlo, hhi⟩, rfl⟩ | ⟨z, ⟨k, ⟨hlo, hhi⟩, rfl⟩, rfl⟩) <;>
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [hunion, Finset.sum_union hdisj]
  have hs₁ : ∑ l ∈ s₁, f l = ∑ k ∈ Finset.Icc 1 (n + 1), f k :=
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)
  have hs₂ : ∑ l ∈ s₂, f l = ∑ k ∈ Finset.Icc 1 (n + 1), f (-k) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  rw [hs₁, hs₂, Finset.sum_add_distrib]

private lemma sum_range_sum_Icc_comm (N : ℕ) (g : ℕ → ℕ → ℂ) :
    (∑ n ∈ range N, ∑ k ∈ Finset.Icc 1 (n + 1), g n k) =
      ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico (k - 1) N, g n k := by
  calc
    (∑ n ∈ range N, ∑ k ∈ Finset.Icc 1 (n + 1), g n k)
      = ∑ p ∈ (range N).sigma (fun n ↦ Finset.Icc 1 (n + 1)), g p.1 p.2 :=
        Finset.sum_sigma' (range N) (fun n ↦ Finset.Icc 1 (n + 1)) g
    _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun k ↦ Finset.Ico (k - 1) N), g p.2 p.1 := by
        refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ by
            rcases Finset.mem_sigma.mp hp with ⟨hn, hk⟩
            have hn' := Finset.mem_range.mp hn
            have hk' := Finset.mem_Icc.mp hk
            refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk'.1, ?_⟩,
              Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega)
          (fun p hp ↦ by
            rcases Finset.mem_sigma.mp hp with ⟨hk, hn⟩
            have hk' := Finset.mem_Icc.mp hk
            have hn' := Finset.mem_Ico.mp hn
            refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega)
          (fun p _ ↦ rfl) (fun p _ ↦ rfl) (fun p _ ↦ rfl)
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico (k - 1) N, g n k :=
        (Finset.sum_sigma' (Finset.Icc 1 N) (fun k ↦ Finset.Ico (k - 1) N) (fun k n ↦ g n k)).symm

/-- **Proposition 4.1 (paired bilateral form)**: for
$x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $a + b < 3$, the symmetric partial
sums of `prop41Term` converge to ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$. -/
theorem proposition_4_1_paired {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {a b : ℝ} (hab : a + b < 3) :
    Filter.Tendsto
      (fun N : ℕ ↦ (x ^ 2 - 1) * ∑ k ∈ Finset.Icc 1 N,
        (prop41Term x a b k + prop41Term x a b (-k)))
      Filter.atTop
      (𝓝 (Hypergeometric.generalized ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1)) := by
  have hsum_hg := summable_generalizedCoeff_prop41 hx hab
  let w : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (k : ℂ) * (1 / (x + k) - 1 / (x - k))
  let h : ℕ → ℕ → ℂ := fun k m ↦
    ((Polynomial.eval a (ascPochhammer ℝ (m + k - 1)) : ℝ) : ℂ) *
      ((Polynomial.eval b (ascPochhammer ℝ (m + k - 1)) : ℝ) : ℂ) /
      (((m + 2 * k : ℕ) ! : ℂ) * (m ! : ℂ))
  let R : ℕ → ℕ → ℂ := fun N k ↦ ∑' m : ℕ, h k (m + (N + 1 - k))
  have hh_sum : ∀ {k : ℕ}, 1 ≤ k → Summable (h k) := fun hk ↦ (hasSum_prop41_col hab hk).summable
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ range N, Hypergeometric.generalizedCoeff ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1 n) =
        (x ^ 2 - 1) * (∑ k ∈ Finset.Icc 1 N, (prop41Term x a b k + prop41Term x a b (-k))) -
          (x ^ 2 - 1) * ∑ k ∈ Finset.Icc 1 N, w k * R N k := by
    intro N
    have hcoeff : ∀ n : ℕ,
        Hypergeometric.generalizedCoeff ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1 n =
          (x ^ 2 - 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
            w k * (((Polynomial.eval a (ascPochhammer ℝ n) : ℝ) : ℂ) *
              ((Polynomial.eval b (ascPochhammer ℝ n) : ℝ) : ℂ) /
              (((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ))) := by
      intro n
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
      have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hdiv : (n ! : ℂ) * ((ascPochhammer ℂ n).eval ↑a * (ascPochhammer ℂ n).eval ↑b) /
          ((n ! : ℂ) * ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x))) =
          ((ascPochhammer ℂ n).eval ↑a * (ascPochhammer ℂ n).eval ↑b) *
            (1 / ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x))) := by
        field_simp [hn_fac]
      rw [mul_assoc (n ! : ℂ), hdiv, inv_ascPochhammer_mul_ascPochhammer_eq_sum n hx,
        sum_Icc_filter_ne_zero, mul_left_comm _ (x ^ 2 - 1)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
      have habs1 : Int.natAbs ((n : ℤ) + 1 + (k : ℤ)) = n + 1 + k := by omega
      have habs2 : Int.natAbs ((n : ℤ) + 1 - (k : ℤ)) = n + 1 - k := by omega
      have habs3 : Int.natAbs ((n : ℤ) + 1 + -(k : ℤ)) = n + 1 - k := by omega
      have habs4 : Int.natAbs ((n : ℤ) + 1 - -(k : ℤ)) = n + 1 + k := by omega
      have hzpow1 : (-1 : ℂ) ^ (k : ℤ) = (-1 : ℂ) ^ k := zpow_natCast (-1 : ℂ) k
      have hzpow2 : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
      simp only [habs1, habs2, habs3, habs4, hzpow1, hzpow2]
      rw [complex_ascPochhammer_eval_ofReal n a, complex_ascPochhammer_eval_ofReal n b]
      have hxp : x + (k : ℂ) ≠ 0 :=
        fun h0 ↦ hx (-(k : ℤ)) (by omega) (by push_cast; linear_combination h0)
      have hxm : x - (k : ℂ) ≠ 0 :=
        fun h0 ↦ hx (k : ℤ) (by omega) (by push_cast; linear_combination h0)
      have hfac1 : ((n + 1 + k : ℕ) ! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : ((n + 1 - k : ℕ) ! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdiff : (1 / (x + (k : ℂ)) - 1 / (x - (k : ℂ))) =
          -2 * (k : ℂ) / ((x + (k : ℂ)) * (x - (k : ℂ))) := by
        rw [div_sub_div 1 1 hxp hxm]
        ring
      have hden1 : (((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ)) * (x + (k : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hfac1 hfac2) hxp
      have hden2 : (((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ)) * (x - (k : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hfac1 hfac2) hxm
      have hden3 : (((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ)) *
          ((x + (k : ℂ)) * (x - (k : ℂ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hfac1 hfac2) (mul_ne_zero hxp hxm)
      have hsum_frac :
          (-1 : ℂ) ^ k * (k : ℂ) /
              ((((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ)) * (x + (k : ℂ))) +
            (-1 : ℂ) ^ k * (-(k : ℂ)) /
              ((((n + 1 - k : ℕ) ! : ℂ) * ((n + 1 + k : ℕ) ! : ℂ)) * (x + -(k : ℂ))) =
            ((-1 : ℂ) ^ k * (k : ℂ) * (-2 * (k : ℂ))) /
              ((((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ)) *
                ((x + (k : ℂ)) * (x - (k : ℂ)))) := by
        have hden2' :
            (((n + 1 - k : ℕ) ! : ℂ) * ((n + 1 + k : ℕ) ! : ℂ)) * (x + -(k : ℂ)) ≠ 0 := by
          rw [mul_comm ((n + 1 - k : ℕ) ! : ℂ), ← sub_eq_add_neg]
          exact hden2
        rw [div_add_div _ _ hden1 hden2', div_eq_div_iff (mul_ne_zero hden1 hden2') hden3]
        ring
      dsimp only [w]
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [hsum_frac, hdiff]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simp_rw [hcoeff, ← Finset.mul_sum, sum_range_sum_Icc_comm]
    have hcol_split : ∀ k ∈ Finset.Icc 1 N,
        (∑ n ∈ Finset.Ico (k - 1) N, w k *
          (((Polynomial.eval a (ascPochhammer ℝ n) : ℝ) : ℂ) *
            ((Polynomial.eval b (ascPochhammer ℝ n) : ℝ) : ℂ) /
            (((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ)))) =
          (prop41Term x a b k + prop41Term x a b (-k)) - w k * R N k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [← Finset.mul_sum]
      have hidx : (∑ n ∈ Finset.Ico (k - 1) N,
          ((Polynomial.eval a (ascPochhammer ℝ n) : ℝ) : ℂ) *
            ((Polynomial.eval b (ascPochhammer ℝ n) : ℝ) : ℂ) /
            (((n + 1 + k : ℕ) ! : ℂ) * ((n + 1 - k : ℕ) ! : ℂ))) =
          ∑ m ∈ range (N + 1 - k), h k m := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hlen : N - (k - 1) = N + 1 - k := by omega
        rw [hlen]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        have h1 : k - 1 + m = m + k - 1 := by omega
        have h2 : k - 1 + m + 1 + k = m + 2 * k := by omega
        have h3 : k - 1 + m + 1 - k = m := by omega
        dsimp only [h]
        rw [h2, h3, h1]
      rw [hidx]
      have htsum := (hh_sum hk1).sum_add_tsum_nat_add (N + 1 - k)
      rw [(hasSum_prop41_col hab hk1).tsum_eq] at htsum
      have hsub : (∑ m ∈ range (N + 1 - k), h k m) =
          (((Polynomial.eval a (ascPochhammer ℝ (k - 1)) : ℝ) : ℂ) *
            ((Polynomial.eval b (ascPochhammer ℝ (k - 1)) : ℝ) : ℂ) *
            Complex.Gamma (3 - a - b : ℂ) /
            (Complex.Gamma (2 + k - a : ℂ) * Complex.Gamma (2 + k - b : ℂ))) - R N k :=
        eq_sub_of_add_eq htsum
      rw [hsub, mul_sub, prop41Term_add_neg x a b hk1]
      dsimp only [w]
      ring
    rw [Finset.sum_congr rfl hcol_split, Finset.sum_sub_distrib, mul_sub]
  let err : ℕ → ℂ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, w k * R N k
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, hC0, hC_bound⟩ := exists_abel_bound_Icc hx
    have hc3 : ∀ n : ℕ, (3 : ℂ) + n ≠ 0 := fun n h0 ↦ by
      have := congrArg Complex.re h0
      simp only [add_re, natCast_re, zero_re] at this
      norm_num at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcab3 : 0 < ((3 : ℂ) - (a : ℂ) - (b : ℂ)).re := by
      simp only [sub_re, ofReal_re]
      norm_num
      linarith
    have hhg_norm := summable_norm_ordinaryHypergeometricCoefficient
      (a := (a : ℂ)) (b := (b : ℂ)) (c := 3) hc3 hcab3
    have htail_lim : Tendsto (fun N : ℕ ↦ (C / 2) * ∑' m : ℕ,
        ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 (m + N)‖)
        atTop (𝓝 0) := by
      let S_tot : ℝ := ∑' m : ℕ, ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 m‖
      have hsplit : ∀ N : ℕ, (C / 2) * (∑' m : ℕ,
          ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 (m + N)‖) =
          (C / 2) * (S_tot - ∑ m ∈ range N,
            ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 m‖) := fun N ↦ by
        congr 1
        exact eq_sub_of_add_eq' (hhg_norm.sum_add_tsum_nat_add N)
      simp_rw [hsplit]
      have h0 : Tendsto (fun N : ℕ ↦ (C / 2) * (S_tot - ∑ m ∈ range N,
          ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 m‖))
          atTop (𝓝 ((C / 2) * (S_tot - S_tot))) :=
        (tendsto_const_nhds.sub hhg_norm.hasSum.tendsto_sum_nat).const_mul (C / 2)
      rwa [sub_self, mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_lim
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hswap : err N = ∑' m : ℕ,
        ((Polynomial.eval a (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ((Polynomial.eval b (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 N, w k /
            (((m + N + 1 + k : ℕ) ! : ℂ) * ((m + N + 1 - k : ℕ) ! : ℂ)) := by
      have hterm_sum : ∀ k ∈ Finset.Icc 1 N,
          Summable (fun m : ℕ ↦ w k * h k (m + (N + 1 - k))) := fun k hk ↦
        ((summable_nat_add_iff (N + 1 - k)).mpr (hh_sum (Finset.mem_Icc.mp hk).1)).mul_left (w k)
      have hR_mul : ∀ k ∈ Finset.Icc 1 N,
          w k * R N k = ∑' m : ℕ, w k * h k (m + (N + 1 - k)) := fun k _ ↦
        (tsum_mul_left).symm
      dsimp only [err]
      rw [Finset.sum_congr rfl hR_mul, ← Summable.tsum_finsetSum hterm_sum]
      refine tsum_congr fun m ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have e1 : m + (N + 1 - k) + k - 1 = m + N := by omega
      have e2 : m + (N + 1 - k) + 2 * k = m + N + 1 + k := by omega
      have e3 : m + (N + 1 - k) = m + N + 1 - k := by omega
      dsimp only [h]
      rw [e1, e2, e3]
      ring
    rw [hswap]
    have hmaj : Summable (fun m : ℕ ↦ (C / 2) *
        ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 (m + N)‖) :=
      ((summable_nat_add_iff N).mpr hhg_norm).mul_left (C / 2)
    have hterm_le : ∀ m : ℕ,
        ‖((Polynomial.eval a (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ((Polynomial.eval b (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 N, w k /
            (((m + N + 1 + k : ℕ) ! : ℂ) * ((m + N + 1 - k : ℕ) ! : ℂ))‖ ≤
          (C / 2) * ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 (m + N)‖ := by
      intro m
      rw [norm_mul]
      have h1 := hC_bound N (m + N) (Nat.le_add_left N m)
      have h2 : ‖((Polynomial.eval a (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ((Polynomial.eval b (ascPochhammer ℝ (m + N)) : ℝ) : ℂ)‖ *
          (C / (((m + N + 2 : ℕ) ! : ℝ) * ((m + N : ℕ) ! : ℝ))) =
          (C / 2) * ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 3 (m + N)‖ := by
        simp only [ordinaryHypergeometricCoefficient, norm_div, norm_mul, norm_inv,
          Complex.norm_natCast, ascPochhammer_eval_three, show ‖(2 : ℂ)‖ = 2 by norm_num]
        rw [← complex_ascPochhammer_eval_ofReal (m + N) a,
          ← complex_ascPochhammer_eval_ofReal (m + N) b]
        have hfac1 : (((m + N + 2 : ℕ) ! : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac2 : (((m + N : ℕ) ! : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac1, hfac2]
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq h2
    have hsum_norm : Summable (fun m : ℕ ↦
        ‖((Polynomial.eval a (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ((Polynomial.eval b (ascPochhammer ℝ (m + N)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 N, w k /
            (((m + N + 1 + k : ℕ) ! : ℂ) * ((m + N + 1 - k : ℕ) ! : ℂ))‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm_le hmaj).trans_eq tsum_mul_left)
  have hlim_sum := hsum_hg.hasSum.tendsto_sum_nat
  have hadd : ∀ N : ℕ, (x ^ 2 - 1) * ∑ k ∈ Finset.Icc 1 N,
      (prop41Term x a b k + prop41Term x a b (-k)) =
      (∑ n ∈ range N, Hypergeometric.generalizedCoeff ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1 n) +
        (x ^ 2 - 1) * err N := fun N ↦ by
    rw [hpartial N]
    dsimp only [err]
    ring
  simp_rw [hadd]
  simpa [Hypergeometric.generalized_def] using hlim_sum.add (herr_tendsto.const_mul (x ^ 2 - 1))

private lemma prop41Term_zero (x : ℂ) (a b : ℝ) : prop41Term x a b 0 = 0 := by
  simp [prop41Term]

private lemma norm_prop41Term_pos_le {x : ℂ} (a b : ℝ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ‖prop41Term x a b ((m + 1 : ℕ) : ℤ)‖ ≤
        2 * ‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))| := by
  refine ⟨2 * ⌈‖x‖⌉₊ + 1, fun m hm ↦ ?_⟩
  have hmR : (2 : ℝ) * (⌈‖x‖⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hnorm : ((m + 1 : ℕ) : ℝ) - ‖x‖ ≤ ‖x + ((m + 1 : ℕ) : ℂ)‖ := by
    simpa only [Complex.norm_natCast, add_comm, sub_eq_add_neg] using
      norm_sub_le_norm_add (((m + 1 : ℕ) : ℂ)) x
  have hden_low : ((m + 1 : ℕ) : ℝ) / 2 ≤ ‖x + ((m + 1 : ℕ) : ℂ)‖ := by
    push_cast at hnorm ⊢
    linarith [Nat.le_ceil ‖x‖, norm_nonneg x]
  have hden_pos : 0 < ‖x + ((m + 1 : ℕ) : ℂ)‖ := by
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hratio : ((m + 1 : ℕ) : ℝ) / ‖x + ((m + 1 : ℕ) : ℂ)‖ ≤ 2 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have habs1 : Int.natAbs ((m + 1 : ℕ) : ℤ) = m + 1 := Int.natAbs_natCast (m + 1)
  have hsgn1 : Int.sign ((m + 1 : ℕ) : ℤ) = 1 :=
    Int.sign_eq_one_of_pos (by exact_mod_cast Nat.succ_pos m)
  have hG1 : Complex.Gamma (2 + ((m + 1 : ℕ) : ℂ) - (a : ℂ)) =
      ((Real.Gamma ((m : ℝ) + 1 + (2 - a)) : ℝ) : ℂ) := by
    rw [show (2 + ((m + 1 : ℕ) : ℂ) - (a : ℂ)) = (((m : ℝ) + 1 + (2 - a) : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal]
  have hG2 : Complex.Gamma (2 + ((m + 1 : ℕ) : ℂ) - (b : ℂ)) =
      ((Real.Gamma ((m : ℝ) + 1 + (2 - b)) : ℝ) : ℂ) := by
    rw [show (2 + ((m + 1 : ℕ) : ℂ) - (b : ℂ)) = (((m : ℝ) + 1 + (2 - b) : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal]
  simp only [prop41Term, habs1, Nat.add_sub_cancel, hsgn1, Int.cast_one, mul_one,
    norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow, one_div,
    Complex.norm_natCast, hG1, hG2, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast, ← abs_mul]
  calc
    ‖x + ((m + 1 : ℕ) : ℂ)‖⁻¹ *
        (|(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ)| *
          ((m + 1 : ℕ) : ℝ) * ‖Complex.Gamma (3 - a - b : ℂ)‖) /
        |Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b))|
      = (((m + 1 : ℕ) : ℝ) / ‖x + ((m + 1 : ℕ) : ℂ)‖) *
          (‖Complex.Gamma (3 - a - b : ℂ)‖ *
            |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
              (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
              (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|) := by
        rw [abs_div]
        ring
    _ ≤ 2 * (‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = 2 * ‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))| := by
        ring

private lemma norm_prop41Term_neg_le {x : ℂ} (a b : ℝ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ‖prop41Term x a b (-((m + 1 : ℕ) : ℤ))‖ ≤
        2 * ‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))| := by
  refine ⟨2 * ⌈‖x‖⌉₊ + 1, fun m hm ↦ ?_⟩
  have hmR : (2 : ℝ) * (⌈‖x‖⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hnorm : ((m + 1 : ℕ) : ℝ) - ‖x‖ ≤ ‖x - ((m + 1 : ℕ) : ℂ)‖ := by
    rw [norm_sub_rev]
    simpa only [Complex.norm_natCast, norm_neg, sub_eq_add_neg] using
      norm_sub_le_norm_add (((m + 1 : ℕ) : ℂ)) (-x)
  have hden_low : ((m + 1 : ℕ) : ℝ) / 2 ≤ ‖x - ((m + 1 : ℕ) : ℂ)‖ := by
    push_cast at hnorm ⊢
    linarith [Nat.le_ceil ‖x‖, norm_nonneg x]
  have hden_pos : 0 < ‖x - ((m + 1 : ℕ) : ℂ)‖ := by
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hratio : ((m + 1 : ℕ) : ℝ) / ‖x - ((m + 1 : ℕ) : ℂ)‖ ≤ 2 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have habs1 : Int.natAbs (-((m + 1 : ℕ) : ℤ)) = m + 1 := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hsgn1 : Int.sign (-((m + 1 : ℕ) : ℤ)) = -1 :=
    Int.sign_eq_neg_one_of_neg (by omega)
  have hG1 : Complex.Gamma (2 + ((m + 1 : ℕ) : ℂ) - (a : ℂ)) =
      ((Real.Gamma ((m : ℝ) + 1 + (2 - a)) : ℝ) : ℂ) := by
    rw [show (2 + ((m + 1 : ℕ) : ℂ) - (a : ℂ)) = (((m : ℝ) + 1 + (2 - a) : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal]
  have hG2 : Complex.Gamma (2 + ((m + 1 : ℕ) : ℂ) - (b : ℂ)) =
      ((Real.Gamma ((m : ℝ) + 1 + (2 - b)) : ℝ) : ℂ) := by
    rw [show (2 + ((m + 1 : ℕ) : ℂ) - (b : ℂ)) = (((m : ℝ) + 1 + (2 - b) : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal]
  simp only [prop41Term, habs1, Nat.add_sub_cancel, hsgn1, Int.cast_neg, Int.cast_one,
    norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow, one_div,
    Complex.norm_natCast, hG1, hG2, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast, ← sub_eq_add_neg, ← abs_mul]
  calc
    ‖x - ((m + 1 : ℕ) : ℂ)‖⁻¹ *
        (|(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ)| *
          1 * ((m + 1 : ℕ) : ℝ) * ‖Complex.Gamma (3 - a - b : ℂ)‖) /
        |Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b))|
      = (((m + 1 : ℕ) : ℝ) / ‖x - ((m + 1 : ℕ) : ℂ)‖) *
          (‖Complex.Gamma (3 - a - b : ℂ)‖ *
            |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
              (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
              (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|) := by
        rw [abs_div]
        ring
    _ ≤ 2 * (‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = 2 * ‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))| := by
        ring

private lemma summable_prop41_gamma_quot {a b : ℝ} (hab : a + b < 5 / 2)
    (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (hb : ∀ m : ℕ, b ≠ -(m : ℝ))
    (ha2 : ∀ m : ℕ, 2 - a ≠ -(m : ℝ)) (hb2 : ∀ m : ℕ, 2 - b ≠ -(m : ℝ)) :
    Summable (fun m : ℕ ↦
      |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
        (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
        (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|) := by
  have hGa := Real.Gamma_ne_zero ha
  have hGb := Real.Gamma_ne_zero hb
  have hGa2 := Real.Gamma_ne_zero ha2
  have hGb2 := Real.Gamma_ne_zero hb2
  have hq1 := (Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
    (Real.isEquivalent_Gamma_natCast_add_one_add (2 - a))
  have hq2 := (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1)).div
    (Real.isEquivalent_Gamma_natCast_add_one_add (2 - b))
  have hq := ((Asymptotics.IsEquivalent.refl
    (u := fun _ : ℕ ↦ 1 / (Real.Gamma a * Real.Gamma b))).mul (hq1.mul hq2))
  have heq : Asymptotics.IsEquivalent atTop
      (fun m : ℕ ↦
        (Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
          (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
          (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b))))
      (fun m : ℕ ↦ (1 / (Real.Gamma a * Real.Gamma b)) * (m : ℝ) ^ (2 * a + 2 * b - 6)) := by
    refine (hq.congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have hG2a : Real.Gamma ((m : ℝ) + 1 + (2 - a)) ≠ 0 :=
        Real.Gamma_ne_zero fun k hk ↦ ha2 (m + 1 + k) (by push_cast; linear_combination hk)
      have hG2b : Real.Gamma ((m : ℝ) + 1 + (2 - b)) ≠ 0 :=
        Real.Gamma_ne_zero fun k hk ↦ hb2 (m + 1 + k) (by push_cast; linear_combination hk)
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [show (m : ℝ) + 1 + (a - 1) = a + m by ring,
        show (m : ℝ) + 1 + (b - 1) = b + m by ring,
        ← Real.Gamma_add_nat_div_Gamma_eq a ha, ← Real.Gamma_add_nat_div_Gamma_eq b hb]
      field_simp [hGa, hGb, hG2a, hG2b]
    · filter_upwards [eventually_ne_atTop 0] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [mul_div_mul_comm _ (m ! : ℝ), div_self hfac, mul_one,
        mul_div_mul_comm _ (m ! : ℝ), div_self hfac, mul_one,
        ← Real.rpow_sub hm_pos, ← Real.rpow_sub hm_pos, ← Real.rpow_add hm_pos]
      congr 2
      ring
  have hp : Summable (fun m : ℕ ↦
      |(1 / (Real.Gamma a * Real.Gamma b)) * (m : ℝ) ^ (2 * a + 2 * b - 6)|) := by
    have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (2 * a + 2 * b - 6)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine (h1.mul_left |1 / (Real.Gamma a * Real.Gamma b)|).congr fun m ↦ ?_
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
  refine (hp.mul_left (3 / 2)).of_norm_bounded_eventually_nat ?_
  filter_upwards [heq.bound (half_pos (zero_lt_one (α := ℝ)))] with m hm
  simp only [Real.norm_eq_abs, abs_abs, Pi.sub_apply] at hm ⊢
  have htri : |((Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
      (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
      (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b))))| ≤
      |((Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
          (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
          (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))) -
        (1 / (Real.Gamma a * Real.Gamma b)) * (m : ℝ) ^ (2 * a + 2 * b - 6)| +
      |(1 / (Real.Gamma a * Real.Gamma b)) * (m : ℝ) ^ (2 * a + 2 * b - 6)| := by
    simpa only [sub_add_cancel] using abs_add_le
      (((Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
          (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
          (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))) -
        (1 / (Real.Gamma a * Real.Gamma b)) * (m : ℝ) ^ (2 * a + 2 * b - 6))
      ((1 / (Real.Gamma a * Real.Gamma b)) * (m : ℝ) ^ (2 * a + 2 * b - 6))
  linarith

/-- Unconditional bilateral summability over `ℤ` of `prop41Term x a b` when either `a = 0`, `b = 0`,
or `a + b < 5 / 2` away from Gamma poles. -/
theorem summable_prop41Term {x : ℂ} {a b : ℝ}
    (h : a = 0 ∨ b = 0 ∨
      (a + b < 5 / 2 ∧ (∀ m : ℕ, a ≠ -(m : ℝ)) ∧ (∀ m : ℕ, b ≠ -(m : ℝ)) ∧
        (∀ m : ℕ, 2 - a ≠ -(m : ℝ)) ∧ (∀ m : ℕ, 2 - b ≠ -(m : ℝ)))) :
    Summable (prop41Term x a b) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hpos_of_lt : ∀ {f : ℕ → ℂ},
      (∃ K : ℕ, ∀ m : ℕ, K ≤ m →
        ‖f m‖ ≤ 2 * ‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|) →
      Summable f := by
    intro f ⟨K, hK⟩
    rcases h with rfl | rfl | ⟨hab, ha, hb, ha2, hb2⟩
    · refine summable_of_ne_finset_zero (s := range (max K 1)) fun m hm ↦ ?_
      have hm1 : 1 ≤ m := by
        have := Finset.mem_range.not.mp hm
        omega
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
      have h0 := hK (r + 1) (by
        have := Finset.mem_range.not.mp hm
        omega)
      rw [Hypergeometric.ascPochhammer_eval_succ_left, zero_mul, zero_mul, zero_div, abs_zero,
        mul_zero] at h0
      exact norm_le_zero_iff.mp h0
    · refine summable_of_ne_finset_zero (s := range (max K 1)) fun m hm ↦ ?_
      have hm1 : 1 ≤ m := by
        have := Finset.mem_range.not.mp hm
        omega
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
      have h0 := hK (r + 1) (by
        have := Finset.mem_range.not.mp hm
        omega)
      rw [Hypergeometric.ascPochhammer_eval_succ_left r (0 : ℝ), zero_mul,
        mul_zero, zero_div, abs_zero, mul_zero] at h0
      exact norm_le_zero_iff.mp h0
    · have hmaj := (summable_prop41_gamma_quot hab ha hb ha2 hb2).mul_left
        (2 * ‖Complex.Gamma (3 - a - b : ℂ)‖)
      refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ ↦
        2 * ‖Complex.Gamma (3 - a - b : ℂ)‖ *
          |(Polynomial.eval a (ascPochhammer ℝ m) : ℝ) *
            (Polynomial.eval b (ascPochhammer ℝ m) : ℝ) /
            (Real.Gamma ((m : ℝ) + 1 + (2 - a)) * Real.Gamma ((m : ℝ) + 1 + (2 - b)))|)
        hmaj ?_
      filter_upwards [eventually_ge_atTop K] with m hm using hK m hm
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    exact hpos_of_lt (norm_prop41Term_pos_le a b)
  · rw [← summable_nat_add_iff 1]
    exact hpos_of_lt (@norm_prop41Term_neg_le x a b)

/-- **Proposition 4.1 (unconditional bilateral `tsum` form)**: whenever `prop41Term x a b` is
summable over `ℤ` (for instance when `a + b < 5 / 2` away from Gamma poles, or `a = 0`, or
`b = 0`), ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$ equals
$(x^2 - 1) \sum_{k \in \mathbb{Z}} \mathrm{prop41Term}(x, a, b, k)$. -/
theorem proposition_4_1_bilateral {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {a b : ℝ} (hab : a + b < 3) (hsum : Summable (prop41Term x a b)) :
    Hypergeometric.generalized ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1 =
      (x ^ 2 - 1) * ∑' k : ℤ, prop41Term x a b k := by
  have hpos : Summable (fun n : ℕ ↦ prop41Term x a b (n : ℤ)) :=
    hsum.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ prop41Term x a b (-(n + 1 : ℤ))) :=
    hsum.comp_injective fun m n h ↦ by omega
  have hpos_shift : Summable (fun n : ℕ ↦ prop41Term x a b ((n + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr hpos
  have h0 : prop41Term x a b ((0 : ℕ) : ℤ) = 0 := prop41Term_zero x a b
  have htsum_eq : ∑' k : ℤ, prop41Term x a b k =
      ∑' n : ℕ, (prop41Term x a b ((n + 1 : ℕ) : ℤ) + prop41Term x a b (-((n + 1 : ℕ) : ℤ))) := by
    rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add, h0, zero_add,
      ← hpos_shift.tsum_add hneg]
    refine tsum_congr fun n ↦ ?_
    rfl
  have hlim_bilat : Filter.Tendsto
      (fun N : ℕ ↦ (x ^ 2 - 1) * ∑ k ∈ Finset.Icc 1 N,
        (prop41Term x a b k + prop41Term x a b (-k)))
      Filter.atTop (𝓝 ((x ^ 2 - 1) * ∑' k : ℤ, prop41Term x a b k)) := by
    rw [htsum_eq]
    have hsum_pair := (hpos_shift.add hneg).hasSum.tendsto_sum_nat.const_mul (x ^ 2 - 1)
    refine hsum_pair.congr fun N ↦ ?_
    congr 1
    symm
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁
        have := Finset.mem_Icc.mp hk₂
        omega)
      (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩,
        Nat.add_sub_cancel n 1⟩)
      (fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    congr 1
    · congr 1; omega
    · congr 1; omega
  exact tendsto_nhds_unique (proposition_4_1_paired hx hab) hlim_bilat

/-- **Proposition 4.1 (unconditional bilateral `tsum` form for $a + b < 5 / 2$)**. -/
theorem proposition_4_1_bilateral_of_lt {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {a b : ℝ} (hab : a + b < 5 / 2)
    (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) (hb : ∀ m : ℕ, b ≠ -(m : ℝ))
    (ha2 : ∀ m : ℕ, 2 - a ≠ -(m : ℝ)) (hb2 : ∀ m : ℕ, 2 - b ≠ -(m : ℝ)) :
    Hypergeometric.generalized ![1, (a : ℂ), (b : ℂ)] ![2 - x, 2 + x] 1 =
      (x ^ 2 - 1) * ∑' k : ℤ, prop41Term x a b k :=
  proposition_4_1_bilateral hx (by linarith)
    (summable_prop41Term (Or.inr (Or.inr ⟨hab, ha, hb, ha2, hb2⟩)))

end Papers.arxiv_2510_09052
